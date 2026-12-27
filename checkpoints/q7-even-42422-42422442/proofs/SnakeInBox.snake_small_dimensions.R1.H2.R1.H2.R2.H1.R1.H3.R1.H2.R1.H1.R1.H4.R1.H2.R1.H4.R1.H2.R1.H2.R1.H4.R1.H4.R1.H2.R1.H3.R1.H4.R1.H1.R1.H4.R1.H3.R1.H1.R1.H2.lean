import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30250 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260711) (lf 8707800055974254477374) (lf 57349)) (node (lf 10994736881380318601250) (lf 112161730003020) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15503794375) (lf 15033401396) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 6567833605142233874452) (lf 16040911047) (lf 16040911047))) (node (node (lf 110512261243017) (lf 3260777) (lf 110512261243017) (lf 110512261243017)) (node (lf 131403384971407) (lf 131951596896368) (lf 131403384971407) (lf 131403384971407)) (node (lf 1695823) (lf 1004393985495842824) (lf 1695823) (lf 1695823)) (node (lf 69826572574799) (lf 7010609514903689986084) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268876933) (lf 10940039220) (lf 10268876933) (lf 10268876933)) (node (lf 64324987297813) (lf 1144030864188883028) (lf 64324987297813) (lf 64324987297813)) (node (lf 974937) (lf 1071984268823871592) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 846770192461004842) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 774711505958748292) (lf 1080963977066709046) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4228341807) (lf 918836590108311610) (lf 4228341807) (lf 4228341807)) (node (lf 1843423) (lf 8781496930589865377800) (lf 1843423) (lf 1843423)) (node (lf 16846315707) (lf 7010609522600271380530) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1204363) (lf 3424567) (lf 9445795929609149972560) (lf 1204363)) (node (lf 11879686315) (lf 95667713179694) (lf 11879686315) (lf 11879686315)) (node (lf 128107132035271) (lf 1144037462869262390) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789404873) (lf 7674692292762348781588) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 7583703087) (lf 112161730052172) (lf 7583703087) (lf 7583703087)) (node (lf 8191291231262545068174) (lf 1004406082002976804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773485263) (lf 8781695104366632828964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84122774184073) (lf 139648916766846) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015642841239) (lf 1144008874627416104) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826967) (lf 6567779555349635563528) (lf 1826967) (lf 1826967)) (node (lf 16577896691) (lf 9445804915917683802154) (lf 16577896691) (lf 16577896691))) (node (node (lf 127005875314855) (lf 1144026466477916236) (lf 127005875314855) (lf 127005875314855)) (node (lf 140200551833775) (lf 1144026467081896012) (lf 140200551833775) (lf 140200551833775)) (node (lf 942187) (lf 9445777875628221857800) (lf 942187) (lf 942187)) (node (lf 115457138711701987074490430) (lf 1044938474622779448) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13221568645) (lf 3293509) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1080963976328511542) (lf 1433647) (lf 1433647)) (node (lf 8560262142083443769480) (lf 8855355999663247949896) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449960491) (lf 6936723459416915230756) (lf 7449960491) (lf 7449960491))) (node (node (lf 113811198697607) (lf 3359103) (lf 113811198697607) (lf 113811198697607)) (node (lf 63225610018867) (lf 100066161770548) (lf 63225610018867) (lf 63225610018867)) (node (lf 132505178595533) (lf 1004417077924724784) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856946257) (lf 9445525690541763067942) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12550627467) (lf 11543740483) (lf 12550627467) (lf 12550627467)) (node (lf 1531963) (lf 8855355982071061905448) (lf 1531963) (lf 1531963)) (node (lf 761931) (lf 8781397851398063046664) (lf 761931) (lf 761931)) (node (lf 2023543) (lf 7010609521500759752752) (lf 2023543) (lf 2023543))) (node (node (lf 57727649128487) (lf 1144046257687216240) (lf 57727649128487) (lf 57727649128487)) (node (lf 499769) (lf 1080959575597154350) (lf 499769) (lf 499769)) (node (lf 1597603) (lf 7674638246268285353998) (lf 1597603) (lf 1597603)) (node (lf 8658083953) (lf 1153055653616320568) (lf 8658083953) (lf 8658083953)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 10134610055) (lf 10134610055)) (node (lf 91277957943850287122137102) (lf 954875281389813836) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124504285802504266) (lf 123158993535052) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13429734148749317144652) (lf 9002803831672416895012) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 663601) (lf 102265521373242) (lf 663601) (lf 663601)) (node (lf 64325255864371) (lf 1144014371514466358) (lf 64325255864371) (lf 64325255864371)) (node (lf 1990867) (lf 1044951124644003900) (lf 1990867) (lf 1990867)) (node (lf 62129454063665) (lf 8560145025396877279270) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 303139) (lf 113260637044788) (lf 303139) (lf 303139)) (node (lf 7010609527555859234970) (lf 95669055356974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1728667) (lf 9445525674049088651272) (lf 1728667) (lf 1728667)) (node (lf 17248887001) (lf 8707800048277673082928) (lf 17248887001) (lf 17248887001))) (node (node (lf 128104447402149) (lf 139648581173374) (lf 128104447402149) (lf 128104447402149)) (node (lf 97926681115941660810297348) (lf 123157516566580) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443613413) (lf 8781587005880947834894) (lf 16443613413) (lf 16443613413)) (node (lf 3408145) (lf 9002947960054632546364) (lf 3408145) (lf 3408145))))) (node (node (node (node (lf 155655) (lf 3195179) (lf 8707908142365311565886) (lf 155655)) (node (lf 102816082665643) (lf 131952939303024) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486430125394151096454) (lf 1008908583326662710) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 9445525680646158417940) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7379454317793297612932) (lf 3195245) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 131404458745999) (lf 819747501761806376) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465358) (lf 950362884595482632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332567834702) (lf 8707709969688055742500) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 954846693886673028) (lf 102265521422394) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772796967) (lf 131951999549552) (lf 31339772796967) (lf 31339772796967)) (node (lf 974871) (lf 6936615357632695353352) (lf 974871) (lf 974871)) (node (lf 141303419314385) (lf 8560136020396645777450) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1026915284114751620) (lf 1144021519950659638) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8523341871) (lf 102266125123642) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474257) (lf 7674701293364533772296) (lf 141302345474257) (lf 141302345474257)) (node (lf 70926889558077) (lf 8781496953679609561138) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 1597587) (lf 3391803) (lf 9003074085033454960744) (lf 1597587)) (node (lf 130304812884139) (lf 109961363914804) (lf 130304812884139) (lf 130304812884139)) (node (lf 128107132035269) (lf 900822188377571386) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145189) (lf 9445579723841686962196) (lf 16175145189) (lf 16175145189))) (node (node (lf 1679499) (lf 3277173) (lf 1679499) (lf 1679499)) (node (lf 925745) (lf 131952939352176) (lf 925745) (lf 925745)) (node (lf 1712209) (lf 1062965521542905892) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 9003074047650059616292) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118757524684948) (lf 11544059956) (lf 118757524684948) (lf 118757524684948)) (node (lf 135802505322663) (lf 783718702461075496) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002143725928598) (lf 7674584199774221926408) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16577880243) (lf 7231925414389403238448) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715398561535624495238) (lf 113262784905294) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1144019321196298414) (lf 113261241401422) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1990885) (lf 6493992582353198022670) (lf 1990885) (lf 1990885)) (node (lf 141304358953199) (lf 1153024867290284088) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074183301) (lf 3457353) (lf 11074183301) (lf 11074183301)) (node (lf 26941189316623) (lf 918836588766134330) (lf 26941189316623) (lf 26941189316623)) (node (lf 7181295691) (lf 1080987069293920328) (lf 7181295691) (lf 7181295691)) (node (lf 15906726059) (lf 8781397866791225835556) (lf 15906726059) (lf 15906726059))) (node (node (lf 927837190347636870) (lf 3473791) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 102816619585683) (lf 15033679924) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 1071972721602969648) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856913457) (lf 855775192826708006) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1548437) (lf 918841538044854318) (lf 1548437) (lf 1548437)) (node (lf 33539064422427) (lf 123156577615912) (lf 33539064422427) (lf 33539064422427)) (node (lf 614427) (lf 7674611221371986198536) (lf 614427) (lf 614427)) (node (lf 2023655) (lf 8707709976285125509168) (lf 2023655) (lf 2023655))) (node (node (lf 31339370061861) (lf 11544019096) (lf 31339370061861) (lf 31339370061861)) (node (lf 466993) (lf 1008916279371300910) (lf 466993) (lf 466993)) (node (lf 7852597349) (lf 846754799298215950) (lf 7852597349) (lf 7852597349)) (node (lf 17248952545) (lf 8707718990081450033212) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 13356032135) (lf 3490133) (lf 13356032135) (lf 13356032135)) (node (lf 131403519221931) (lf 1144026465739718732) (lf 131403519221931) (lf 131403519221931)) (node (lf 130305886871749) (lf 123159127752782) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057873069) (lf 7010564478907416199204) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10134659219) (lf 113262785134670) (lf 10134659219) (lf 10134659219)) (node (lf 29140480991253) (lf 102265185599546) (lf 29140480991253) (lf 29140480991253)) (node (lf 102762974726248130400632900) (lf 1153024867290472508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 111225898279994892218925104) (lf 9445669805729839185958) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1351843) (lf 15033720884) (lf 1351843) (lf 1351843)) (node (lf 9224218816401005428890) (lf 116559775957044) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9224371956932425629850) (lf 9002812823478508863496) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135256306680024) (lf 8781695110963702595632) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 97318121808009) (lf 900812294651969576) (lf 97318121808009) (lf 97318121808009)) (node (lf 117111478853765) (lf 123157785034804) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443547813) (lf 9445777878926756741134) (lf 16443547813) (lf 16443547813)) (node (lf 3178773) (lf 9003056046445689634876) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3457327) (lf 9445795919713545322558) (lf 1138821)) (node (lf 129205167038635) (lf 819750799894036526) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259970569) (lf 7822338321638029361206) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 9002812830075578630164) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 2885804043) (lf 3162479) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 123156577894440) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967755) (lf 1044957718224109576) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192090831) (lf 8560145024297365651492) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10268893319) (lf 113262785183822) (lf 10268893319) (lf 10268893319)) (node (lf 34638307680295) (lf 819749701456150568) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 9002650693891923230728) (lf 1777863) (lf 1777863)) (node (lf 9445818464107210014928) (lf 9445579735936314867754) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88859811120685952419553314) (lf 1144016570873266234) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216672815) (lf 1080973873275338824) (lf 69823216672815) (lf 69823216672815)) (node (lf 1153045214564942040) (lf 9445615746041636225032) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 114852675792889672658288700) (lf 8707718984583891894322) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 9445831971600308535400) (lf 2483101701)) (node (lf 130304007577765) (lf 131951596798004) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 1008922877246472250) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145161) (lf 9002947938064399990804) (lf 16175145161) (lf 16175145161))) (node (node (lf 112161729888388) (lf 3219847) (lf 112161729888388) (lf 112161729888388)) (node (lf 132503030833321) (lf 819750800296689710) (lf 132503030833321) (lf 132503030833321)) (node (lf 5436465225) (lf 1004406082137194534) (lf 5436465225) (lf 5436465225)) (node (lf 9372026984762366017710) (lf 8560054953404329705510) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302683) (lf 116559776604244) (lf 1302683) (lf 1302683)) (node (lf 1107986125593821334) (lf 92367298658344) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777877) (lf 9445471630853560107016) (lf 1777877) (lf 1777877)) (node (lf 68727329415253) (lf 846773490995888176) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 8486322024707295297670) (lf 1144030864524427348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9371806279240076607646) (lf 1144030865128407124) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1990887) (lf 6936723447322287325198) (lf 1990887) (lf 1990887)) (node (lf 9445881521099734106334) (lf 1098992666072973368) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 25841409253391) (lf 102264782946362) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 7822347340931912024140) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250155) (lf 8560054952304818077732) (lf 16846250155) (lf 16846250155))) (node (node (lf 3288457225) (lf 13087522968) (lf 3288457225) (lf 3288457225)) (node (lf 837769598262853778) (lf 837769596852715574) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1008921229322191048) (lf 116011093688376) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 70926084186217) (lf 7010609516003201613862) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 105014032031887) (lf 1080971124630487086) (lf 105014032031887) (lf 105014032031887)) (node (lf 94905178124558541550665770) (lf 819750801236213806) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1810635) (lf 792708304966385672) (lf 1810635) (lf 1810635)) (node (lf 17114783975) (lf 7674701315354766327856) (lf 17114783975) (lf 17114783975))) (node (node (lf 57728185999397) (lf 102265185828922) (lf 57728185999397) (lf 57728185999397)) (node (lf 11806492702015303909424) (lf 927837189072076846) (lf 11806492702015303909424) (lf 11806492702015303909424)) (node (lf 7315693605) (lf 7674692289463813898254) (lf 7315693605) (lf 7315693605)) (node (lf 3227907) (lf 7674728343549600366652) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4899020805) (lf 3440987) (lf 4899020805) (lf 4899020805)) (node (lf 105015240155279) (lf 1144027565251346510) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 123159530405972) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 846766893926121508) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7748434236364146507923) (lf 131954482806896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538930286613) (lf 954875281792467020) (lf 33538930286613) (lf 33538930286613)) (node (lf 134704738771141) (lf 1044957721847988286) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107185) (lf 6567833617236861780010) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1351717) (lf 10939760692) (lf 1351717) (lf 1351717)) (node (lf 8389107771) (lf 837769597792239670) (lf 8389107771) (lf 8389107771)) (node (lf 15101305045) (lf 1044909887320424456) (lf 15101305045) (lf 15101305045)) (node (lf 8523849851) (lf 9445795912016963928112) (lf 8523849851) (lf 8523849851))) (node (node (lf 792726454291169416) (lf 123156577845288) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7822338331541218279556) (lf 954875276826345524) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047274535) (lf 738671706507608084) (lf 7047274535) (lf 7047274535)) (node (lf 3195173) (lf 9445795918614033694780) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138823) (lf 3227955) (lf 8707908152260916215888) (lf 1138823)) (node (lf 8633859947400709554314) (lf 927837190951125038) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 99135754527527676485861384) (lf 1008922876978036790) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282128667113555558440) (lf 936830091722686484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1269899) (lf 3342703) (lf 1269899) (lf 1269899)) (node (lf 3288719401) (lf 95669055635502) (lf 3288719401) (lf 3288719401)) (node (lf 113813078204559) (lf 950356289404665892) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192058031) (lf 8707800041680603316260) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10671546503) (lf 131952335372400) (lf 10671546503) (lf 10671546503)) (node (lf 93696104730989123407855654) (lf 954857690277511208) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023635) (lf 9445399573259522048008) (lf 2023635) (lf 2023635)) (node (lf 9445818464106941382832) (lf 8707800044979138199594) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 100617059377319) (lf 954875282128011340) (lf 100617059377319) (lf 100617059377319)) (node (lf 105015911243935) (lf 954875282731991116) (lf 105015911243935) (lf 105015911243935)) (node (lf 876645) (lf 9002947931467330224136) (lf 876645) (lf 876645)) (node (lf 70927023726655) (lf 9445831941913494585394) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 4630814725) (lf 3178821) (lf 9445831974898843418734) (lf 4630814725)) (node (lf 12684992677) (lf 900819991233364022) (lf 12684992677) (lf 12684992677)) (node (lf 8560262142083443769540) (lf 9372026955618059157562) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8855486620552901755048) (lf 9445831925420820168724) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 131953275027628) (lf 123156980547630) (lf 131953275027628) (lf 131953275027628)) (node (lf 7583965261) (lf 122607358115888) (lf 7583965261) (lf 7583965261)) (node (lf 9372022478413690945710) (lf 6936768496512700645414) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10671579283) (lf 131952939393136) (lf 10671579283) (lf 10671579283)) (node (lf 31339772813353) (lf 1008908582387138600) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272217) (lf 6936723444023752441864) (lf 15101272217) (lf 15101272217)) (node (lf 13724936101521842143284) (lf 1062946276330897456) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 22542605918217) (lf 15033720956) (lf 22542605918217) (lf 22542605918217)) (node (lf 516153) (lf 131952939073648) (lf 516153) (lf 516153)) (node (lf 1925315) (lf 9445498655749859262478) (lf 1925315) (lf 1925315)) (node (lf 9408965512754617893054) (lf 1153049056546455608) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3440975) (lf 9597689991) (lf 9597689991)) (node (lf 61026049810447) (lf 123158725328968) (lf 61026049810447) (lf 61026049810447)) (node (lf 59929625468997) (lf 8855392030659290234956) (lf 59929625468997) (lf 59929625468997)) (node (lf 62129722662989) (lf 6936768495413189017636) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 5436219407) (lf 107214061895726) (lf 5436219407) (lf 5436219407)) (node (lf 8929061901273685835922) (lf 954863187164561462) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1080987069898653896) (lf 1004407183125233724) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 70926084186161) (lf 8707709970787567370278) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 999903581552459918) (lf 100066497314868) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 103916399648923) (lf 927837192293302318) (lf 103916399648923) (lf 103916399648923)) (node (lf 2056415) (lf 7674638242969750470664) (lf 2056415) (lf 2056415)) (node (lf 16577896681) (lf 9445588746434104508464) (lf 16577896681) (lf 16577896681))) (node (node (lf 57727649128457) (lf 116558836990036) (lf 57727649128457) (lf 57727649128457)) (node (lf 1663171) (lf 1144037462332391470) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 9002857862773317533710) (lf 15906709733) (lf 15906709733)) (node (lf 3350935) (lf 9445615774628938547260) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110511187370119) (lf 3309923) (lf 110511187370119) (lf 110511187370119)) (node (lf 96218744414351) (lf 1144030863786229844) (lf 96218744414351) (lf 96218744414351)) (node (lf 14832738501) (lf 1144046261780856944) (lf 14832738501) (lf 14832738501)) (node (lf 1080994218401956012) (lf 1062939679261130788) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 1243039680132456452) (lf 13087473788) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 64325255864341) (lf 113260301877326) (lf 64325255864341) (lf 64325255864341)) (node (lf 8117540287063797563540) (lf 1153037517043269712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419363505) (lf 7674638261661448142890) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88255274414891845003001860) (lf 837769597188259894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12685107373) (lf 954863188104085558) (lf 12685107373) (lf 12685107373)) (node (lf 1810645) (lf 7231970428395444469768) (lf 1810645) (lf 1810645)) (node (lf 8523833403) (lf 855781789896474674) (lf 8523833403) (lf 8523833403))) (node (node (lf 1044931881915957384) (lf 95669055586350) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1630279) (lf 123159127375924) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8560027921910960783380) (lf 16040927463) (lf 16040927463)) (node (lf 3326245) (lf 7674728344649111994430) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90117) (lf 3309863) (lf 8781587032269226901566) (lf 90117)) (node (lf 10994736874783047434250) (lf 113261241630798) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 13490512007) (lf 139653010145332) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 792714902036152340) (lf 16040911015) (lf 16040911015))) (node (node (lf 756688309476966532) (lf 3309929) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 105015105872015) (lf 1144046256949018736) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028331806735) (lf 950356287525617672) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574767) (lf 7231970443788607258660) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14295441557) (lf 13087522868) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025198314593337364) (lf 131956429013104) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 729111) (lf 1071986467847127148) (lf 729111) (lf 729111)) (node (lf 141303419347153) (lf 7010609518202224869418) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1026915284316102818) (lf 1080971125167358006) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8523341883) (lf 927843789363068986) (lf 8523341883) (lf 8523341883)) (node (lf 1827023) (lf 9002857859474782650376) (lf 1827023) (lf 1827023)) (node (lf 16846250171) (lf 7231970451485188653106) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335435) (lf 3178809) (lf 9445804936808404729936) (lf 1335435)) (node (lf 130304007577771) (lf 1144009973065302062) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912455614601) (lf 1080963974449463350) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789404841) (lf 8560136008302017871892) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624270987) (lf 3506545) (lf 13624270987) (lf 13624270987)) (node (lf 401449) (lf 113261241679950) (lf 401449) (lf 401449)) (node (lf 8781650092566125297806) (lf 950363985986175012) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485231) (lf 9003056033251550101540) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 119307280490633) (lf 139651064250494) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322675) (lf 783718697629237288) (lf 135802505322675) (lf 135802505322675)) (node (lf 2023623) (lf 738665109437841416) (lf 2023623) (lf 2023623)) (node (lf 16846332147) (lf 9445831937515448074282) (lf 16846332147) (lf 16846332147))) (node (node (lf 100617059360903) (lf 1144026468625399884) (lf 100617059360903) (lf 100617059360903)) (node (lf 140200551833759) (lf 954876382243618894) (lf 140200551833759) (lf 140200551833759)) (node (lf 106994141370981130044981282) (lf 9003074032256896827400) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358985975) (lf 1062952873400696888) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 1220741) (lf 3342661) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 100065759690806) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262142083443753096) (lf 1008919579651063880) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040960235) (lf 7010510435711887654948) (lf 16040960235) (lf 16040960235))) (node (node (lf 113811198828687) (lf 3383707) (lf 113811198828687) (lf 113811198828687)) (node (lf 92487031319406406334308386) (lf 102265185058868) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 123709085573321) (lf 1044951123838697520) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 801731996895559718) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269909) (lf 13087637628) (lf 1269909) (lf 1269909)) (node (lf 34638710399027) (lf 1008919577503580200) (lf 34638710399027) (lf 34638710399027)) (node (lf 1007709) (lf 9445480638052814864392) (lf 1007709) (lf 1007709)) (node (lf 8523800631) (lf 7231970450385677025328) (lf 8523800631) (lf 8523800631))) (node (node (lf 31338833174537) (lf 1144046259834699888) (lf 31338833174537) (lf 31338833174537)) (node (lf 8657543225) (lf 1008906383766503470) (lf 8657543225) (lf 8657543225)) (node (lf 8929278100447367282850) (lf 8707655914397899292686) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067569) (lf 7231979464182001549372) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510375) (lf 123158993764428) (lf 97318524510375) (lf 97318524510375)) (node (lf 12249124504285802504260) (lf 1144037464345657420) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13429788193594314408012) (lf 9445525689442251440164) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1225023082331226120) (lf 109962102767688) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 33538661834789) (lf 954865386187817018) (lf 33538661834789) (lf 33538661834789)) (node (lf 1728659) (lf 1062965523153518652) (lf 1728659) (lf 1728659)) (node (lf 70926083956785) (lf 8560226090190170095654) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 319523) (lf 113262784528436) (lf 319523) (lf 319523)) (node (lf 9224227824150620029098) (lf 1144009974407479342) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2056395) (lf 6936777487219280986120) (lf 2056395) (lf 2056395)) (node (lf 1153056760913527000) (lf 8781587024572645507120) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 97318121824393) (lf 94569275523112) (lf 97318121824393) (lf 97318121824393)) (node (lf 97926681115943859833552900) (lf 1080963973643681844) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906676933) (lf 9445669792535699652622) (lf 15906676933) (lf 15906676933)) (node (lf 3440913) (lf 9445669817824467091516) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 155659) (lf 3244331) (lf 8781695118660283990078) (lf 155659)) (node (lf 96218878664843) (lf 11543969916) (lf 96218878664843) (lf 96218878664843)) (node (lf 1646665) (lf 8855274924974350483510) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 801722101290909716) (lf 1908841) (lf 1908841))) (node (node (lf 900812294652502150) (lf 3244397) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 7010555477762724118670) (lf 837761900271321128) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100949364644900102929432590) (lf 1004407179635572744) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332567834670) (lf 8781496945983028166692) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1237015) (lf 107214867251258) (lf 1237015) (lf 1237015)) (node (lf 34638441930791) (lf 1144046257351671920) (lf 34638441930791) (lf 34638441930791)) (node (lf 103367511432038938879508502) (lf 7674485120582419595272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 141303419314353) (lf 8707709972986590625834) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1368103) (lf 123157785894970) (lf 1368103) (lf 1368103)) (node (lf 34638576148527) (lf 1144016571477246010) (lf 34638576148527) (lf 34638576148527)) (node (lf 141302345441489) (lf 8560145008904202862600) (lf 141302345441489) (lf 141302345441489)) (node (lf 70926889492541) (lf 9002857882564526833714) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 7158066364012550996100) (lf 3195197) (lf 9445795942803289505896) (lf 7158066364012550996100)) (node (lf 15906218155) (lf 112160387203124) (lf 15906218155) (lf 15906218155)) (node (lf 114912455598217) (lf 7822338323837052616762) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 8781505944386189901844) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1417349) (lf 3252619) (lf 1417349) (lf 1417349)) (node (lf 97318524526761) (lf 11544019068) (lf 97318524526761) (lf 97318524526761)) (node (lf 44535523156041) (lf 1098994318561935396) (lf 44535523156041) (lf 44535523156041)) (node (lf 131407143362735) (lf 9445795905419894161444) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 972861642219094152) (lf 100067102187574) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 855784546461073558) (lf 819747494782468136) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973385289) (lf 8560027915313891016712) (lf 5973385289) (lf 5973385289)) (node (lf 16846315699) (lf 8560090987698906873904) (lf 16846315699) (lf 16846315699))) (node (node (lf 8486322024707362447522) (lf 1144027568137027662) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1144019321196298398) (lf 1144027566593523790) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1876163) (lf 6936714440123032567822) (lf 1876163) (lf 1876163)) (node (lf 141304358887615) (lf 1153025966801928248) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221666949) (lf 3490121) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060967) (lf 927843788020891706) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893214411) (lf 123158725099592) (lf 13893214411) (lf 13893214411)) (node (lf 16846282987) (lf 9445480653445977653284) (lf 16846282987) (lf 16846282987))) (node (node (lf 927837191354310794) (lf 3539327) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 133603213631667) (lf 131951999451188) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178579145) (lf 950363986925699122) (lf 132505178579145) (lf 132505178579145)) (node (lf 70926084202577) (lf 936839987327336486) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1810581) (lf 954870335063883822) (lf 1810581) (lf 1810581)) (node (lf 67624059232299) (lf 1144037461929738280) (lf 67624059232299) (lf 67624059232299)) (node (lf 1007643) (lf 8560054936911655288840) (lf 1007643) (lf 1007643)) (node (lf 2023607) (lf 8781496952580097933360) (lf 2023607) (lf 2023607))) (node (node (lf 26940786647049) (lf 95668116062254) (lf 26940786647049) (lf 26940786647049)) (node (lf 8657510449) (lf 7822338317239982850094) (lf 8657510449) (lf 8657510449)) (node (lf 7047258181) (lf 855761998687174670) (lf 7047258181) (lf 7047258181)) (node (lf 141304291786976) (lf 8781505966376422457404) (lf 141304291786976) (lf 141304291786976)))) (node (node (node (lf 7305658333200028598407) (lf 3359063) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 105015240155303) (lf 123159127982158) (lf 105015240155303) (lf 105015240155303)) (node (lf 13758980293) (lf 1144037464479875150) (lf 13758980293) (lf 13758980293)) (node (lf 130307900154029) (lf 8781451909986754379812) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10403094675) (lf 15033720984) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412517) (lf 1144016570537721914) (lf 64324987412517) (lf 64324987412517)) (node (lf 102762089264516544363790356) (lf 1153037515701092412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132507192107241) (lf 8781695105466144456742) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1368227) (lf 15033983028) (lf 1368227) (lf 1368227)) (node (lf 9224227823600260169882) (lf 15033794612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6241820749) (lf 846751500763332616) (lf 6241820749) (lf 6241820749)) (node (lf 140753999036632) (lf 9003056039848619868208) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 128104984289445) (lf 918826693161484328) (lf 128104984289445) (lf 128104984289445)) (node (lf 125907571875973) (lf 102262903357492) (lf 125907571875973) (lf 125907571875973)) (node (lf 15369543845) (lf 9445795893325266255886) (lf 15369543845) (lf 15369543845)) (node (lf 3195157) (lf 9445777904215524180028) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3522863) (lf 9003083069142965534782) (lf 1204357)) (node (lf 102816082649227) (lf 837765198403551278) (lf 102816082649227) (lf 102816082649227)) (node (lf 57729796874249) (lf 1008918478931460150) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 9445534687845413175316) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 2885902347) (lf 3211631) (lf 2885902347) (lf 2885902347)) (node (lf 8781505959783715618958) (lf 1080956280149770280) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858300559) (lf 950362884998135822) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192090799) (lf 9002866882067200196644) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12282175639) (lf 116561320067156) (lf 12282175639) (lf 12282175639)) (node (lf 30239992635415) (lf 900814494748966952) (lf 30239992635415) (lf 30239992635415)) (node (lf 2023641) (lf 9445372551661757775880) (lf 2023641) (lf 2023641)) (node (lf 9445818464107210014896) (lf 8707718980185845383210) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 88859811084653856798556166) (lf 1144021520219095098) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 105015911309487) (lf 109962706518088) (lf 105015911309487) (lf 105015911309487)) (node (lf 1153045214564942032) (lf 8560226073697495678984) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 114852675792889672121417788) (lf 9002866889763781591090) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 9003083094431732973676) (lf 4630585349)) (node (lf 12685025453) (lf 10201563188) (lf 12685025453) (lf 12685025453)) (node (lf 128107668971721) (lf 1080987068354396218) (lf 128107668971721) (lf 128107668971721)) (node (lf 16175145129) (lf 9445669795834234535956) (lf 16175145129) (lf 16175145129))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 97318457409704) (lf 837765198806204462) (lf 97318457409704) (lf 97318457409704)) (node (lf 7583965263) (lf 950363986120392742) (lf 7583965263) (lf 7583965263)) (node (lf 8855513644349823500462) (lf 9445498668943998795814) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1269907) (lf 116561320181844) (lf 1269907) (lf 1269907)) (node (lf 1107989974220062870) (lf 1144006672784982056) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564368537) (lf 6272640657369000624136) (lf 14564368537) (lf 14564368537)) (node (lf 68727329169461) (lf 855780690384846896) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1384489) (lf 1144030866671910996) (lf 1384489) (lf 1384489)) (node (lf 516157) (lf 131956429127792) (lf 516157) (lf 516157)) (node (lf 1892547) (lf 7674593210272011567118) (lf 1892547) (lf 1892547)) (node (lf 9445881521099733975230) (lf 1153035862406725688) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 2617319431) (lf 2617319431)) (node (lf 61026049810471) (lf 1144016570135068730) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 1008919579919499340) (lf 1679437) (lf 1679437)) (node (lf 15772246187) (lf 9445498667844487168036) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435940873) (lf 11544060056) (lf 5435940873) (lf 5435940873)) (node (lf 1089973376620322978) (lf 900819991636017206) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1080978823360118984) (lf 116011227922488) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129722695761) (lf 7231970444888118886438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 105014031999119) (lf 95668451377198) (lf 105014031999119) (lf 105014031999119)) (node (lf 94905178124558541550665754) (lf 837765199745728558) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056413) (lf 6936768480020026228744) (lf 2056413) (lf 2056413)) (node (lf 17114783927) (lf 8560145030894435418160) (lf 17114783927) (lf 17114783927))) (node (node (lf 57727112224777) (lf 109961767223368) (lf 57727112224777) (lf 57727112224777)) (node (lf 565315) (lf 1008922876441165870) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 8560136005003482988558) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 8560172059089269456956) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4899282953) (lf 3318163) (lf 4899282953) (lf 4899282953)) (node (lf 131404458762415) (lf 123159530635348) (lf 131404458762415) (lf 131404458762415)) (node (lf 14027432133) (lf 1144037464882528340) (lf 14027432133) (lf 14027432133)) (node (lf 130307497500845) (lf 855774093315080228) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 10201563171) (lf 1220629) (lf 1220629)) (node (lf 64325524332597) (lf 123158993813580) (lf 64325524332597) (lf 64325524332597)) (node (lf 119311307415701) (lf 1099000917376532542) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192074449) (lf 792726996664057898) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10773132748219717271556) (lf 13087244340) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 68723570860085) (lf 900819992575541302) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101305037) (lf 1071931485487300616) (lf 15101305037) (lf 15101305037)) (node (lf 8389615675) (lf 9445804919216218685488) (lf 8389615675) (lf 8389615675))) (node (node (lf 1044931881915957412) (lf 1080956279747117096) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8412634141899923931268) (lf 123158993141812) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449927719) (lf 6936714443421567451156) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 9003083068043453907004) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204359) (lf 3277107) (lf 8781695128555888640080) (lf 1204359)) (node (lf 8633913990596238000266) (lf 954858788715397166) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912455614661) (lf 8855392018564662329398) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282160193960348811304) (lf 1098959680723943444) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1400971) (lf 3375473) (lf 1400971) (lf 1400971)) (node (lf 3288719401) (lf 11544018996) (lf 3288719401) (lf 3288719401)) (node (lf 131405532717199) (lf 1004399484933111844) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203907735759) (lf 8781587017975575740452) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 12282224791) (lf 131954482856048) (lf 12282224791) (lf 12282224791)) (node (lf 93696104730989123407855638) (lf 123156846411816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728663) (lf 6125057697579801018376) (lf 1728663) (lf 1728663)) (node (lf 9445818463007429755056) (lf 8781587021274110623786) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 96218610196615) (lf 954875284275494988) (lf 96218610196615) (lf 96218610196615)) (node (lf 140200551866543) (lf 123158993928268) (lf 140200551866543) (lf 140200551866543)) (node (lf 942181) (lf 9445669789237164769288) (lf 942181) (lf 942181)) (node (lf 115457138711704186634747998) (lf 855787287454646328) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1122437) (lf 3195205) (lf 1122437) (lf 1122437)) (node (lf 15906218149) (lf 918834389742878774) (lf 15906218149) (lf 15906218149)) (node (lf 7969930299079227113608) (lf 7600977402648716738632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1925227) (lf 6272640672762163413028) (lf 1925227) (lf 1925227))) (node (node (lf 113811198697611) (lf 3473789) (lf 113811198697611) (lf 113811198697611)) (node (lf 131953275027624) (lf 1080959578684653614) (lf 131953275027624) (lf 131953275027624)) (node (lf 7583965257) (lf 950362887279837232) (lf 7583965257) (lf 7583965257)) (node (lf 1974385) (lf 7010555472807673069606) (lf 1974385) (lf 1974385))) (node (node (lf 10671579275) (lf 131954482970736) (lf 10671579275) (lf 10671579275)) (node (lf 3825655849) (lf 1008916278968647720) (lf 3825655849) (lf 3825655849)) (node (lf 1777865) (lf 7010510420318724866056) (lf 1777865) (lf 1777865)) (node (lf 16443662549) (lf 1071953475719856176) (lf 16443662549) (lf 16443662549))) (node (node (lf 57727112241189) (lf 15033983100) (lf 57727112241189) (lf 57727112241189)) (node (lf 8657559609) (lf 1144046258291196016) (lf 8657559609) (lf 8657559609)) (node (lf 1925283) (lf 6567833601843698991118) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 1071986461069115448) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3457359) (lf 10134560903) (lf 10134560903)) (node (lf 34637770711055) (lf 109961364340808) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827939109294114947140) (lf 954875279510765644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930637) (lf 7010555471708161441828) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 401417) (lf 10939990068) (lf 401417) (lf 401417)) (node (lf 33538930286643) (lf 123157517418550) (lf 33538930286643) (lf 33538930286643)) (node (lf 696403) (lf 950367286131720252) (lf 696403) (lf 696403)) (node (lf 62129722499121) (lf 8781496947082539794470) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 999903581552427150) (lf 107214597963828) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 105015911276715) (lf 954858790057574446) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826971) (lf 8560081958509419560968) (lf 1826971) (lf 1826971)) (node (lf 17249001705) (lf 7674728336952530599984) (lf 17249001705) (lf 17249001705))) (node (node (lf 57728185999369) (lf 15033680024) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 9372026949020989390894) (lf 1613893) (lf 1613893)) (node (lf 16443580645) (lf 9445579720543152078862) (lf 16443580645) (lf 16443580645)) (node (lf 3514795) (lf 8560226102284798001212) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111943) (lf 3178857) (lf 110512261111943) (lf 110512261111943)) (node (lf 131403384971431) (lf 131956428963952) (lf 131403384971431) (lf 131403384971431)) (node (lf 15906480325) (lf 139653010145404) (lf 15906480325) (lf 15906480325)) (node (lf 1067481769849749676) (lf 1071946878650089508) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10268876947) (lf 139648916717694) (lf 10268876947) (lf 10268876947)) (node (lf 33538661720085) (lf 123159530684500) (lf 33538661720085) (lf 33538661720085)) (node (lf 9003002018649834406036) (lf 1153035862406848592) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507191877809) (lf 9445525692740786323498) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10773348927598900822020) (lf 927848737836482614) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12685099180) (lf 123157517533238) (lf 12685099180) (lf 12685099180)) (node (lf 1810637) (lf 7674692286165279014920) (lf 1810637) (lf 1810637)) (node (lf 17114816755) (lf 1071954575231483954) (lf 17114816755) (lf 17114816755))) (node (node (lf 1044931881915941000) (lf 11543969844) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302198343) (lf 113258019799092) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 9002749779680795328532) (lf 16577798375) (lf 16577798375)) (node (lf 3162407) (lf 8560172060188781084734) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3326247) (lf 9002947961154144174142) (lf 155653)) (node (lf 10994736881380117200906) (lf 116559776514132) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15503843527) (lf 131949717749812) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 6936768486617095995412) (lf 16577781927) (lf 16577781927))) (node (node (lf 900803497552822404) (lf 3342697) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 131404458746023) (lf 139648178307196) (lf 131404458746023) (lf 131404458746023)) (node (lf 100949364644900102929465414) (lf 1004399483054063624) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856700463) (lf 7674692301558441803812) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 117108257235077) (lf 100066498166838) (lf 117108257235077) (lf 117108257235077)) (node (lf 1499191) (lf 15033679996) (lf 1499191) (lf 1499191)) (node (lf 974919) (lf 6051171642093026263048) (lf 974919) (lf 974919)) (node (lf 141303419347121) (lf 7231970447087142141994) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 8412490009117514285188) (lf 100066497888310) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228309039) (lf 123157785968698) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 9445579717244617195528) (lf 2089183) (lf 2089183)) (node (lf 1144052310303654074) (lf 7674692309255023198258) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1597579) (lf 3277113) (lf 9445831958406169002064) (lf 1597579)) (node (lf 11611234469) (lf 100065759117364) (lf 11611234469) (lf 11611234469)) (node (lf 128106595147913) (lf 9372026953419035902006) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257865) (lf 8707709960891962720276) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624500363) (lf 3178869) (lf 13624500363) (lf 13624500363)) (node (lf 7583703081) (lf 116559776563284) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125265038) (lf 1004407181514620964) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131407411798191) (lf 9445777891021384646692) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 84122707067016) (lf 123156577935400) (lf 84122707067016) (lf 84122707067016)) (node (lf 135801968418983) (lf 1008901985317273640) (lf 135801968418983) (lf 135801968418983)) (node (lf 1630359) (lf 6936714436824497684488) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 801737494453698608) (lf 16443662515) (lf 16443662515))) (node (node (lf 127005875364007) (lf 954876383787122766) (lf 127005875364007) (lf 127005875364007)) (node (lf 140200551768223) (lf 123159128145998) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892581) (lf 9445795890026731372552) (lf 1892581) (lf 1892581)) (node (lf 141304358985967) (lf 1071960072789655608) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1351813) (lf 3375433) (lf 1351813) (lf 1351813)) (node (lf 26941189349391) (lf 1144014371111813174) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302231115) (lf 8855365006862502707272) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 7674593222366639472676) (lf 16846266603) (lf 16846266603))) (node (node (lf 783713206178758790) (lf 3408255) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 92487031301390908245950482) (lf 112160789856308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178595529) (lf 1044957720908464176) (lf 132505178595529) (lf 132505178595529)) (node (lf 70926084202601) (lf 9445534697741017825318) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12684845205) (lf 837765199141748782) (lf 12684845205) (lf 12684845205)) (node (lf 34638710399019) (lf 1008922876038512680) (lf 34638710399019) (lf 34638710399019)) (node (lf 761883) (lf 6494019600652427411464) (lf 761883) (lf 761883)) (node (lf 2023667) (lf 7674692308155511570480) (lf 2023667) (lf 2023667))) (node (node (lf 57728185999399) (lf 139648916504700) (lf 57728185999399) (lf 57728185999399)) (node (lf 499761) (lf 8855256906177794457646) (lf 499761) (lf 499761)) (node (lf 1876069) (lf 9002803819577788989454) (lf 1876069) (lf 1876069)) (node (lf 17249067249) (lf 7674701321951836094524) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 13355835527) (lf 13355835527)) (node (lf 105015240155307) (lf 1080976070956417100) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724082885) (lf 1008922878588649550) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944845590604) (lf 801730897383931940) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1204243) (lf 112161126023244) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 123157785854010) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 1062972120223285308) (lf 1744981) (lf 1744981)) (node (lf 111225898279995991998988336) (lf 8707800042780114944038) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 352291) (lf 116559171977268) (lf 352291) (lf 352291)) (node (lf 9224227824150620029082) (lf 100067101294644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1663131) (lf 7674647250169005228040) (lf 1663131) (lf 1663131)) (node (lf 140753999134952) (lf 9445669811227397324848) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 128104984289447) (lf 783718704340123688) (lf 128104984289447) (lf 128104984289447)) (node (lf 117111747322053) (lf 100063880069172) (lf 117111747322053) (lf 117111747322053)) (node (lf 15906676901) (lf 8707908115977032499214) (lf 15906676901) (lf 15906676901)) (node (lf 3457297) (lf 8707908141265799938108) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260715) (lf 9445777905315035807806) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 139649520697470) (lf 129204361732267) (lf 129204361732267)) (node (lf 57729796874309) (lf 1008916279908171830) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454243913) (lf 6936777493816350752788) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 900812294652502148) (lf 3309933) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8781505959783715651750) (lf 918826693564137512) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644899552838074382) (lf 950373879711924232) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110620845065368920025317422) (lf 9002857874867945439268) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10268893331) (lf 109964250300488) (lf 10268893331) (lf 10268893331)) (node (lf 31339772698647) (lf 139648580960380) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777875) (lf 8707502788712033533960) (lf 1777875) (lf 1777875)) (node (lf 132506789224625) (lf 8781496949281563050026) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 30239724216359) (lf 123158390063162) (lf 30239724216359) (lf 30239724216359)) (node (lf 69823216705591) (lf 927851485944463432) (lf 69823216705591) (lf 69823216705591)) (node (lf 9445746397716005191888) (lf 9445588724443871952904) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 68727329366077) (lf 9445579740334361378866) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 1089541) (lf 3277117) (lf 9003083092232709718120) (lf 1089541)) (node (lf 103915728511141) (lf 113259898847284) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107668906181) (lf 1008918479199895610) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241481) (lf 9445588731040941719572) (lf 15638241481) (lf 15638241481))) (node (node (lf 1679493) (lf 3449251) (lf 1679493) (lf 1679493)) (node (lf 132503030849709) (lf 139649520746622) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434573) (lf 950356289538883622) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203773255855) (lf 9445831934216913190948) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 118757524684936) (lf 109962706837576) (lf 118757524684936) (lf 118757524684936)) (node (lf 1107989974220161190) (lf 918826688061014056) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101272277) (lf 8781388844198808289288) (lf 15101272277) (lf 15101272277)) (node (lf 9224480056519836713138) (lf 9002812845468741419056) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 8486285992611741450374) (lf 123159530725460) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1144019321196232862) (lf 123159530799188) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876131) (lf 7674584203072756809742) (lf 1876131) (lf 1876131)) (node (lf 140204578824383) (lf 1044949469739221048) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221798021) (lf 3391821) (lf 13221798021) (lf 13221798021)) (node (lf 61026184060943) (lf 123157785804858) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772278987) (lf 1144037464077221960) (lf 15772278987) (lf 15772278987)) (node (lf 16040943819) (lf 6936741473815424745508) (lf 16040943819) (lf 16040943819))) (node (node (lf 927837191354310790) (lf 10939760707) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 133602945163411) (lf 10604216372) (lf 133602945163411) (lf 133602945163411)) (node (lf 132506252353741) (lf 1004407182454145074) (lf 132506252353741) (lf 132506252353741)) (node (lf 70926084202545) (lf 1044926379994841126) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 1810621) (lf 123156980588590) (lf 1810621) (lf 1810621)) (node (lf 34638576115755) (lf 9372026945722454507560) (lf 34638576115755) (lf 34638576115755)) (node (lf 104576584825608356753915930) (lf 9445498652451324379144) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114783987) (lf 9002857881465015205936) (lf 17114783987) (lf 17114783987))) (node (node (lf 57727649128485) (lf 10604445748) (lf 57727649128485) (lf 57727649128485)) (node (lf 1056825) (lf 1008918478394589230) (lf 1056825) (lf 1056825)) (node (lf 7047258149) (lf 7010609502809062080526) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 9002866895261339729980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3424599) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 1080977170468044878) (lf 97318524477583) (lf 97318524477583)) (node (lf 15906480331) (lf 1144027563506499662) (lf 15906480331) (lf 15906480331)) (node (lf 132507057823949) (lf 9002812838871671652388) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12013707411) (lf 15033983128) (lf 12013707411) (lf 12013707411)) (node (lf 64324987412501) (lf 123158725378120) (lf 64324987412501) (lf 64324987412501)) (node (lf 102762974726248130400632852) (lf 1153024867290570812) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303419363565) (lf 9445777892120896274470) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1400995) (lf 131952334995508) (lf 1400995) (lf 1400995)) (node (lf 1548349) (lf 11543740468) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 855758700152291336) (lf 8389369941) (lf 8389369941)) (node (lf 140753864818904) (lf 9445777897618454413360) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 128104447385737) (lf 927833892416241704) (lf 128104447385737) (lf 128104447385737)) (node (lf 125908377247941) (lf 123158724673588) (lf 125908377247941) (lf 125908377247941)) (node (lf 9003074085041038983332) (lf 6493992585651732906004) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277077) (lf 8781713131959281877052) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1335429) (lf 3162419) (lf 9445804926912800079934) (lf 1335429)) (node (lf 129205167055019) (lf 900815593186852910) (lf 129205167055019) (lf 129205167055019)) (node (lf 99135164195684672269221896) (lf 8855355989767643299894) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13282160193960349040680) (lf 846758097833099284) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3244399) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 92369580949544) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 1004406080526581774) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203907735783) (lf 9445588739837034741796) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671546515) (lf 15033720990) (lf 10671546515) (lf 10671546515)) (node (lf 34638307581975) (lf 918828893258481704) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777815) (lf 6493920521460625080328) (lf 1777815) (lf 1777815)) (node (lf 8892402629997261095088) (lf 9445588743135569625130) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 88859811120682653817520134) (lf 123158725419080) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105015911309471) (lf 1144024268058640456) (lf 105015911309471) (lf 105015911309471)) (node (lf 1153045214564909264) (lf 8707800026287440527368) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 114852675792886373586534460) (lf 9445588747533616136242) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 9445804952201567518828) (lf 2483200005)) (node (lf 130304812916909) (lf 139648178307124) (lf 130304812916909) (lf 130304812916909)) (node (lf 128107132035209) (lf 123157785575482) (lf 128107132035209) (lf 128107132035209)) (node (lf 132506789159081) (lf 9003056024455457079316) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5301985295) (lf 3391869) (lf 5301985295) (lf 5301985295)) (node (lf 1080961229026328744) (lf 900815593589506094) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62127843418185) (lf 1004407181648838694) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762365821102) (lf 6567833615037838524454) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1269899) (lf 15033794723) (lf 1269899) (lf 1269899)) (node (lf 9076653868811560468630) (lf 1008906383363850280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101272265) (lf 6494001586253917896712) (lf 15101272265) (lf 15101272265)) (node (lf 13724936101522781798452) (lf 936845484885475376) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 26940786663461) (lf 131956429054064) (lf 26940786663461) (lf 26940786663461)) (node (lf 8657559613) (lf 15033794684) (lf 8657559613) (lf 8657559613)) (node (lf 1892515) (lf 6936741461720796839950) (lf 1892515) (lf 1892515)) (node (lf 9445881521099197104318) (lf 1062977062656868408) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (node (lf 34637770743823) (lf 918844285347528776) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928551710789) (lf 8855365009061525962828) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 6567833613938326896676) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 401423) (lf 13087637656) (lf 401423) (lf 401423)) (node (lf 1089971177395601554) (lf 918834390145531958) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1080987069898670284) (lf 122608297689144) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129722695729) (lf 7674692302657953431590) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 999886538786652302) (lf 107214061666350) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 105016045559987) (lf 900815594529030190) (lf 105016045559987) (lf 105016045559987)) (node (lf 1810587) (lf 7010555456314998652936) (lf 1810587) (lf 1810587)) (node (lf 16577781943) (lf 8707718983484380266544) (lf 16577781943) (lf 16577781943))) (node (node (lf 31339370061833) (lf 112160790478924) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 1080987067549089838) (lf 1614019) (lf 1614019)) (node (lf 7852564517) (lf 8707709957593427836942) (lf 7852564517) (lf 7852564517)) (node (lf 3285391) (lf 8707746011679214305340) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205152082650513412) (lf 3514795) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221903) (lf 1080980469002928212) (lf 131403519221903) (lf 131403519221903)) (node (lf 14832771277) (lf 9372026969911710318676) (lf 14832771277) (lf 14832771277)) (node (lf 1080994218402152652) (lf 936838887815708708) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1243022085866012676) (lf 10939990140) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 31339638464533) (lf 1144026466142371916) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704470204565) (lf 1153044112905076798) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192074417) (lf 6936768498711723900970) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10773348927599102173218) (lf 139648916504628) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 8389107765) (lf 918834391085056054) (lf 8389107765) (lf 8389107765)) (node (lf 1843421) (lf 1152996279987929096) (lf 1843421) (lf 1843421)) (node (lf 8523833459) (lf 9445831940813982957616) (lf 8523833459) (lf 8523833459))) (node (node (lf 8560081976655523119240) (lf 92369178296360) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8412670170696942895236) (lf 112158508154932) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7986798631) (lf 7010501419716539875348) (lf 7986798631) (lf 7986798631)) (node (lf 3260709) (lf 9445804925813288452156) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335431) (lf 3375413) (lf 9445777915210640457808) (lf 1335431)) (node (lf 8633913991695749628042) (lf 123156980498478) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128106595147973) (lf 1080987068085960758) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960214593576) (lf 1153002877057695764) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 1663115) (lf 3408241) (lf 1663115) (lf 1663115)) (node (lf 401455) (lf 100067102146614) (lf 401455) (lf 401455)) (node (lf 131405532684431) (lf 122606552809508) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 9002947946860493013028) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12282159239) (lf 10940039292) (lf 12282159239) (lf 12282159239)) (node (lf 93696104730989123407757334) (lf 1080958479844114472) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827015) (lf 6272631650169745866760) (lf 1827015) (lf 1827015)) (node (lf 1990771) (lf 9445669807928862441514) (lf 1990771) (lf 1990771))) (node (node (lf 127005338443943) (lf 123158993854540) (lf 127005338443943) (lf 127005338443943)) (node (lf 140200551866527) (lf 1080976072298594380) (lf 140200551866527) (lf 140200551866527)) (node (lf 876647) (lf 8707908112678497615880) (lf 876647) (lf 876647)) (node (lf 115457138711704186634616894) (lf 882808885621522488) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10000343173) (lf 3227973) (lf 10000343173) (lf 10000343173)) (node (lf 15906349229) (lf 927841588997636150) (lf 15906349229) (lf 15906349229)) (node (lf 8560226109437932765320) (lf 7822338331533634011208) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449976939) (lf 6494001601647080685604) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911367) (lf 3506557) (lf 96217938911367) (lf 96217938911367)) (node (lf 131953275011240) (lf 95668115832878) (lf 131953275011240) (lf 131953275011240)) (node (lf 114912858317001) (lf 1004406082808283184) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946281) (lf 7674638259462424887334) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550660251) (lf 11543740451) (lf 12550660251) (lf 12550660251)) (node (lf 3825639465) (lf 7822338313941447966760) (lf 3825639465) (lf 3825639465)) (node (lf 14564270233) (lf 7674593206973476683784) (lf 14564270233) (lf 14564270233)) (node (lf 16443547861) (lf 1098975073886732336) (lf 16443547861) (lf 16443547861))) (node (node (lf 31339370061863) (lf 139653010448510) (lf 31339370061863) (lf 31339370061863)) (node (lf 516145) (lf 139649520484476) (lf 516145) (lf 516145)) (node (lf 1990851) (lf 792711603501269006) (lf 1990851) (lf 1990851)) (node (lf 70927023841393) (lf 1099008059235991608) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 11208302727) (lf 3490127) (lf 11208302727) (lf 11208302727)) (node (lf 61027123585063) (lf 1144024266716463176) (lf 61027123585063) (lf 61027123585063)) (node (lf 12249052440094493458500) (lf 9371900864724097204300) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 68726792429645) (lf 7674638258362913259556) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 663561) (lf 100066498117686) (lf 663561) (lf 663561)) (node (lf 31339638579237) (lf 1080963976731164726) (lf 31339638579237) (lf 31339638579237)) (node (lf 1745107) (lf 950373883201585212) (lf 1745107) (lf 1745107)) (node (lf 70926084153425) (lf 9002857875967457067046) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 8191210140077751713934) (lf 109962102112308) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105015911211163) (lf 123156980662318) (lf 105015911211163) (lf 105015911211163)) (node (lf 1728715) (lf 8707655911099364409352) (lf 1728715) (lf 1728715)) (node (lf 17248985321) (lf 9002893910262034235440) (lf 17248985321) (lf 17248985321))) (node (node (lf 97318121824421) (lf 131951999778928) (lf 97318121824421) (lf 97318121824421)) (node (lf 46734412161093) (lf 1144009971320455214) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241477) (lf 8560226076996030562318) (lf 15638241477) (lf 15638241477)) (node (lf 3293449) (lf 8707800054874742849596) (lf 3293449) (lf 3293449)))) (node (node (node (lf 92919001325701) (lf 3211625) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015105904783) (lf 15033630844) (lf 105015105904783) (lf 105015105904783)) (node (lf 15906611405) (lf 1144046255204171888) (lf 15906611405) (lf 15906611405)) (node (lf 1080994217999302828) (lf 1098968476816965668) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117108257235091) (lf 139651064201342) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325524299813) (lf 1080980469405581396) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002017000365523092) (lf 1153044114113036368) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419347177) (lf 8707664936990316838954) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 95119098552453) (lf 123157517459510) (lf 95119098552453) (lf 95119098552453)) (node (lf 1564735) (lf 100067101868086) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 8560136001704948105224) (lf 778319) (lf 778319)) (node (lf 17114816747) (lf 1098976173398360114) (lf 17114816747) (lf 17114816747))) (node (node (lf 1400875) (lf 100067102097462) (lf 1400875) (lf 1400875)) (node (lf 6912860231) (lf 123159530078260) (lf 6912860231) (lf 6912860231)) (node (lf 15638257863) (lf 9445471637450629873684) (lf 15638257863) (lf 15638257863)) (node (lf 3211559) (lf 8781532989073698357310) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90119) (lf 3162411) (lf 9445669818923978719294) (lf 90119)) (node (lf 90068884532267569981440010) (lf 15033794712) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893165191) (lf 139646433460276) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 7674638249566820237332) (lf 15503777959) (lf 15503777959))) (node (node (lf 900812293645844612) (lf 3178861) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 131403384938639) (lf 94569275572264) (lf 131403384938639) (lf 131403384938639)) (node (lf 100948774286038799349235726) (lf 122604673761288) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 8560136017098110894116) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 14295408773) (lf 107214598815798) (lf 14295408773) (lf 14295408773)) (node (lf 34638441930803) (lf 139653010407550) (lf 34638441930803) (lf 34638441930803)) (node (lf 581655) (lf 6567680476157833232392) (lf 581655) (lf 581655)) (node (lf 132507057660081) (lf 7674692304856976687146) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1026913085091496068) (lf 1144014371850010678) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8523341879) (lf 1080966176693944378) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 7231979435594699227144) (lf 1826975) (lf 1826975)) (node (lf 70926889558125) (lf 8707709977384637136946) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1335443) (lf 3359035) (lf 8781713156148537688168) (lf 1335443)) (node (lf 130303739125925) (lf 102264782405684) (lf 130303739125925) (lf 130303739125925)) (node (lf 119311039013061) (lf 1008916280176607290) (lf 119311039013061) (lf 119311039013061)) (node (lf 15638257833) (lf 9002857866071852417044) (lf 15638257833) (lf 15638257833))) (node (node (lf 1417355) (lf 3195253) (lf 1417355) (lf 1417355)) (node (lf 7583703081) (lf 15033794718) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092016033906830) (lf 1044957720103157796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 8781713118765142343716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 972861642219094152) (lf 123158389915688) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 8855220874082240544808) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 7010501413119470108680) (lf 2023575) (lf 2023575)) (node (lf 16846348531) (lf 6936777509209513541680) (lf 16846348531) (lf 16846348531))) (node (node (lf 127005338427527) (lf 123159128334414) (lf 127005338427527) (lf 127005338427527)) (node (lf 860289795624386718) (lf 1080977171810222158) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1925349) (lf 9445831918823750402056) (lf 1925349) (lf 1925349)) (node (lf 141304358985919) (lf 1098981670956531768) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1613957) (lf 3424585) (lf 1613957) (lf 1613957)) (node (lf 61026184060971) (lf 900822190256619578) (lf 61026184060971) (lf 61026184060971)) (node (lf 5167996939) (lf 1008922878185996360) (lf 5167996939) (lf 5167996939)) (node (lf 15906726091) (lf 8560036937906308562980) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394254614662) (lf 3441023) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 92487031319405306755432466) (lf 113260301500468) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 132506252353743) (lf 1062965522348212272) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856913489) (lf 846767993437749286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1548443) (lf 900827139535339566) (lf 1548443) (lf 1548443)) (node (lf 33539064487979) (lf 1080987067146436648) (lf 33539064487979) (lf 33539064487979)) (node (lf 1007691) (lf 6936741458422261956616) (lf 1007691) (lf 1007691)) (node (lf 2089207) (lf 8560136023695180660784) (lf 2089207) (lf 2089207))) (node (node (lf 57727112241161) (lf 92369581178920) (lf 57727112241161) (lf 57727112241161)) (node (lf 1056829) (lf 1008908582789791790) (lf 1056829) (lf 1056829)) (node (lf 7315726437) (lf 9445525677347623534606) (lf 7315726437) (lf 7315726437)) (node (lf 17249067233) (lf 8560145037491505184828) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 11208417415) (lf 3473749) (lf 11208417415) (lf 11208417415)) (node (lf 97318524510351) (lf 112160387596364) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432139) (lf 1080987069696573518) (lf 14027432139) (lf 14027432139)) (node (lf 132507057873101) (lf 6936777502612443775012) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 3422724115) (lf 112163273506892) (lf 3422724115) (lf 3422724115)) (node (lf 64325524299827) (lf 1080966175754420282) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327135043605) (lf 1071972722408276028) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225898279995991730552880) (lf 8781587019075087368230) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 417827) (lf 15032811555) (lf 417827) (lf 417827)) (node (lf 9224227824150619963546) (lf 102266124582964) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2056347) (lf 8560090965708674318344) (lf 2056347) (lf 2056347)) (node (lf 140753999134936) (lf 8707908134668730171440) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 128104447402121) (lf 819747501359153192) (lf 128104447402121) (lf 128104447402121)) (node (lf 125908377215173) (lf 954865381221548084) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443547845) (lf 8781695092272004923406) (lf 16443547845) (lf 16443547845)) (node (lf 3490065) (lf 8781695117560772362300) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 1106053) (lf 3326251) (lf 8781713133058793504830) (lf 1106053)) (node (lf 102815948431499) (lf 95667712589870) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535120437257) (lf 8855337975369133785142) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129454227529) (lf 7010564470111323176980) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1138699) (lf 3342701) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 927833892818894888) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300615) (lf 1004417075240370184) (lf 114912858300615) (lf 114912858300615)) (node (lf 140203907735787) (lf 9445579732637779984420) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10671562903) (lf 112163273556044) (lf 10671562903) (lf 10671562903)) (node (lf 65424767508519) (lf 94569274703912) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827033) (lf 8781289765007005958152) (lf 1827033) (lf 1827033)) (node (lf 141303419117745) (lf 9002857878166480322602) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 88858040197222780681601030) (lf 102265521143866) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705583) (lf 123158725492808) (lf 69823216705583) (lf 69823216705583)) (node (lf 1013431976714764496) (lf 7674728314962298044424) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 114852675792889672658419772) (lf 7674701316454277955634) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 9445804950002544263272) (lf 1409359877)) (node (lf 11879686309) (lf 15033630772) (lf 11879686309) (lf 11879686309)) (node (lf 119310502109321) (lf 1008919578711539770) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241449) (lf 9445615752638705991700) (lf 15638241449) (lf 15638241449))) (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (node (lf 132503030849705) (lf 95668115243054) (lf 132503030849705) (lf 132503030849705)) (node (lf 5436465229) (lf 1004399485067329574) (lf 5436465229) (lf 5436465229)) (node (lf 9372026984762366017742) (lf 6936741474914936373286) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 118757524668552) (lf 109964250415176) (lf 118757524668552) (lf 118757524668552)) (node (lf 1107989974220161174) (lf 123156577026088) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14564368585) (lf 9002749773083725561864) (lf 14564368585) (lf 14564368585)) (node (lf 2007157) (lf 9445534703238575964208) (lf 2007157) (lf 2007157))) (node (node (lf 8486322021408760414342) (lf 123159530987604) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1144019320927797406) (lf 1080980470345105492) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1925351) (lf 8781388847497343172622) (lf 1925351) (lf 1925351)) (node (lf 140204310388927) (lf 1071971067906097208) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1105927) (lf 3440973) (lf 1105927) (lf 1105927)) (node (lf 34637770743847) (lf 1080966175351767098) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 1080973870054113352) (lf 13893197963) (lf 13893197963)) (node (lf 16040943787) (lf 7231889378995314442276) (lf 16040943787) (lf 16040943787))) (node (node (lf 122889) (lf 10940039320) (lf 122889) (lf 122889)) (node (lf 133603213598867) (lf 139648580960308) (lf 133603213598867) (lf 133603213598867)) (node (lf 132506252353737) (lf 1153037515030003762) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856716849) (lf 1071947978161717286) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 120958896783508) (lf 123158389964846) (lf 120958896783508) (lf 120958896783508)) (node (lf 94902964506261946789871642) (lf 95669054767150) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1810643) (lf 6567833598545164107784) (lf 1810643) (lf 1810643)) (node (lf 16577880247) (lf 9445579739234849751088) (lf 16577880247) (lf 16577880247))) (node (node (lf 31338833158153) (lf 100066162573366) (lf 31338833158153) (lf 31338833158153)) (node (lf 1056817) (lf 1008919577906233390) (lf 1056817) (lf 1056817)) (node (lf 7315693637) (lf 7231970431693979353102) (lf 7315693637) (lf 7315693637)) (node (lf 3219847) (lf 9445588753031174275132) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4899020807) (lf 3359067) (lf 4899020807) (lf 4899020807)) (node (lf 131403519221927) (lf 113259899224142) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 1080987070099226708) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823917) (lf 9445534696641506197540) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12013723795) (lf 131952335323248) (lf 12013723795) (lf 12013723795)) (node (lf 33538930286629) (lf 1144024267119116360) (lf 33538930286629) (lf 33538930286629)) (node (lf 102762974726246480931749908) (lf 1153044112770859068) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 9445795906519405789222) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1466531) (lf 131954482479156) (lf 1466531) (lf 1466531)) (node (lf 4094124085) (lf 139649520484404) (lf 4094124085) (lf 4094124085)) (node (lf 8389369933) (lf 936823494652919816) (lf 8389369933) (lf 8389369933)) (node (lf 2056315) (lf 8781713125362212110384) (lf 2056315) (lf 2056315))) (node (node (lf 128104984289417) (lf 954855490180513832) (lf 128104984289417) (lf 128104984289417)) (node (lf 8412670172896167502018) (lf 109959484866612) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449944167) (lf 6567779561946705330196) (lf 7449944167) (lf 7449944167)) (node (lf 3178789) (lf 9003074060844199149628) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1597573) (lf 3195187) (lf 9445669822222513602628) (lf 1597573)) (node (lf 6862972516324592599178) (lf 918829991696367662) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 99135754527527676485877768) (lf 8855364996966898057270) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 108807456308923179341512744) (lf 855765297222058004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1171595) (lf 3285391) (lf 1171595) (lf 1171595)) (node (lf 1450033) (lf 1144006674933071912) (lf 1450033) (lf 1450033)) (node (lf 131405666967695) (lf 1004393987374891044) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 8560226089090658467876) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 12282159251) (lf 15033983134) (lf 12282159251) (lf 12282159251)) (node (lf 93694038668630720082395158) (lf 927836092513239080) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728711) (lf 7674512142180183867400) (lf 1728711) (lf 1728711)) (node (lf 9445818464107209818288) (lf 8560226092389193351210) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 88859811120685952352403462) (lf 1144024269602144328) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 140200551866551) (lf 927853684967718988) (lf 140200551866551) (lf 140200551866551)) (node (lf 843877) (lf 8781587002582412951560) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 9445669812326908952626) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 9445831973799331790956) (lf 4630683653)) (node (lf 15906250925) (lf 837769596450062390) (lf 15906250925) (lf 15906250925)) (node (lf 128107668906121) (lf 1144037463137697850) (lf 128107668906121) (lf 128107668906121)) (node (lf 15638012073) (lf 9445777882225291624468) (lf 15638012073) (lf 15638012073))) (node (node (lf 96217938911371) (lf 3416479) (lf 96217938911371) (lf 96217938911371)) (node (lf 1080961229026328744) (lf 954858789118050350) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 5436448841) (lf 116010288349232) (lf 5436448841) (lf 5436448841)) (node (lf 9372026984762097385646) (lf 792724797640802342) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1532059) (lf 15033983148) (lf 1532059) (lf 1532059)) (node (lf 3825655861) (lf 8855256902879259574312) (lf 3825655861) (lf 3825655861)) (node (lf 1843417) (lf 747672308692598792) (lf 1843417) (lf 1843417)) (node (lf 13724904574675183108148) (lf 1044931877552980016) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 31338833174565) (lf 131956429316208) (lf 31338833174565) (lf 31338833174565)) (node (lf 4228325425) (lf 139653010522238) (lf 4228325425) (lf 4228325425)) (node (lf 1990891) (lf 7674611224670521081870) (lf 1990891) (lf 1990891)) (node (lf 9445881518900173848766) (lf 1071984262045827128) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 4765048839) (lf 4765048839)) (node (lf 61027123585067) (lf 927851484602286152) (lf 61027123585067) (lf 61027123585067)) (node (lf 59928820162629) (lf 1008922878454431820) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 792723698129174564) (lf 1941613) (lf 1941613))) (node (node (lf 663567) (lf 95668451606574) (lf 663567) (lf 663567)) (node (lf 1089973376418857106) (lf 927841589400289334) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1080987069898670280) (lf 127558314950712) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 70926084186193) (lf 8560136018197622521894) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 999903581552459926) (lf 1144021519413788718) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 138001528627387) (lf 918829993038544942) (lf 138001528627387) (lf 138001528627387)) (node (lf 1827019) (lf 7231916385199915925512) (lf 1827019) (lf 1827019)) (node (lf 17249001717) (lf 8781505959779352690736) (lf 17249001717) (lf 17249001717))) (node (node (lf 57728186064937) (lf 113260302106702) (lf 57728186064937) (lf 57728186064937)) (node (lf 1630403) (lf 123156980269102) (lf 1630403) (lf 1630403)) (node (lf 6778560549) (lf 8781496933888400261134) (lf 6778560549) (lf 6778560549)) (node (lf 3293443) (lf 8781532987974186729532) (lf 3293443) (lf 3293443)))) (node (node (node (lf 92919001325703) (lf 3162467) (lf 92919001325703) (lf 92919001325703)) (node (lf 105015105904807) (lf 116558434107476) (lf 105015105904807) (lf 105015105904807)) (node (lf 15906513101) (lf 131956428734576) (lf 15906513101) (lf 15906513101)) (node (lf 1080994218402152620) (lf 1044925280483213348) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10182981059645083369476) (lf 10201563203) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 64325255864357) (lf 123159128031310) (lf 64325255864357) (lf 64325255864357)) (node (lf 9003002018649834406084) (lf 1153035862406750288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363537) (lf 7231916403891613597738) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10773348921001831055364) (lf 139651063988276) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1423205656064114740) (lf 927841590339813430) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 14832804045) (lf 7010609499510527197192) (lf 14832804045) (lf 14832804045)) (node (lf 8523833451) (lf 846774590507515954) (lf 8523833451) (lf 8523833451))) (node (node (lf 1044928033423917192) (lf 1144006674530418728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8412670172895966150788) (lf 1144026463994478644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6912794663) (lf 7674584206371291693076) (lf 6912794663) (lf 6912794663)) (node (lf 3309861) (lf 9445831947411052724284) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 8781713142954398154832) (lf 1597575)) (node (lf 97318390292645) (lf 1080959578282000430) (lf 97318390292645) (lf 97318390292645)) (node (lf 110514274869385) (lf 123157517140022) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145191) (lf 7231970434992514236436) (lf 16175145191) (lf 16175145191))) (node (node (lf 10403045515) (lf 3457393) (lf 10403045515) (lf 10403045515)) (node (lf 7583703087) (lf 109962706796616) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092566125297862) (lf 950362886474530852) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507191861423) (lf 9445669804630327558180) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 6715326495144419672198) (lf 13087522940) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 94569275293736) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023647) (lf 6493992579054663139336) (lf 2023647) (lf 2023647)) (node (lf 7852679219) (lf 9445777894319919530026) (lf 7852679219) (lf 7852679219))) (node (node (lf 100616656707719) (lf 123158994116684) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015642808479) (lf 112161729773644) (lf 105015642808479) (lf 105015642808479)) (node (lf 942183) (lf 8781695088973470040072) (lf 942183) (lf 942183)) (node (lf 115457138711704186097745982) (lf 936852081955274808) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11074084997) (lf 3260741) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488486564) (lf 123157517369398) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560262138234951729288) (lf 1008918480139419720) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7315742763) (lf 747687701855387684) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955783) (lf 3539325) (lf 113810124955783) (lf 113810124955783)) (node (lf 32439284441139) (lf 1144009973467955246) (lf 32439284441139) (lf 32439284441139)) (node (lf 123709085573325) (lf 950373882396278832) (lf 123709085573325) (lf 123709085573325)) (node (lf 70926084202605) (lf 8560081975002093977638) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 12550627475) (lf 11544060028) (lf 12550627475) (lf 12550627475)) (node (lf 1405154423445291048) (lf 1008918477991936040) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1777817) (lf 8560036922513145774088) (lf 1777817) (lf 1777817)) (node (lf 134706416615636) (lf 1153018270220484656) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 26940786663433) (lf 139653010710654) (lf 26940786663433) (lf 26940786663433)) (node (lf 8657559601) (lf 123156979679278) (lf 8657559601) (lf 8657559601)) (node (lf 1990819) (lf 6936768483318561112078) (lf 1990819) (lf 1990819)) (node (lf 8658083965) (lf 1153051255569743928) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 13355786375) (lf 3539279) (lf 13355786375) (lf 13355786375)) (node (lf 61026049777679) (lf 927853683625541708) (lf 61026049777679) (lf 61026049777679)) (node (lf 12249124497688531386436) (lf 1080987069562355788) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13429788193594314408036) (lf 8560081973902582349860) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5436219401) (lf 107214598766646) (lf 5436219401) (lf 5436219401)) (node (lf 31339638579221) (lf 100066162343990) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728707) (lf 1004417078730031164) (lf 1728707) (lf 1728707)) (node (lf 70926084153393) (lf 9445579733737291612198) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 1335331) (lf 112161125400628) (lf 1335331) (lf 1335331)) (node (lf 138001528610987) (lf 1080959579624177710) (lf 138001528610987) (lf 138001528610987)) (node (lf 2056403) (lf 9002803816279254106120) (lf 2056403) (lf 2056403)) (node (lf 16443580633) (lf 8560226095687728234544) (lf 16443580633) (lf 16443580633))) (node (node (lf 92919941079177) (lf 10604445820) (lf 92919941079177) (lf 92919941079177)) (node (lf 97926681079912863791333380) (lf 918834384642424884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638241445) (lf 8707800029585975410702) (lf 15638241445) (lf 15638241445)) (node (lf 3375377) (lf 8781587031169715273788) (lf 3375377) (lf 3375377)))) (node (node (node (lf 110511187370117) (lf 3228009) (lf 110511187370117) (lf 110511187370117)) (node (lf 131404458746027) (lf 139653010358398) (lf 131404458746027) (lf 131404458746027)) (node (lf 8707854109071898132676) (lf 1004392885984198664) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1153011673150717988) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 13087637662) (lf 14295408787) (lf 14295408787)) (node (lf 64325524299797) (lf 116558836760660) (lf 64325524299797) (lf 64325524299797)) (node (lf 729159) (lf 1062977069569114216) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 9445534699940041080874) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 125905692598437) (lf 123158390030390) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228341815) (lf 1144014372453990454) (lf 4228341815) (lf 4228341815)) (node (lf 1040479) (lf 8707709954294892953608) (lf 1040479) (lf 1040479)) (node (lf 17114816699) (lf 1153019369732112434) (lf 17114816699) (lf 17114816699))) (node (node (lf 10994520702000933650442) (lf 109962706747464) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893181639) (lf 131956428636212) (lf 13893181639) (lf 13893181639)) (node (lf 15638257831) (lf 9445498659048394145812) (lf 15638257831) (lf 15638257831)) (node (lf 3227943) (lf 8560226103384309628990) (lf 3227943) (lf 3227943)))))))
set_option maxRecDepth 524288 in
private def p30250 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fba87ac46d08fa15a2879c1bb1a7943c62358568a1df01540cb50ed8442086a870c6bd21c142be35e90aea1d7100c01550e98f2e0ea2873c16f0b5e16dc0d8801b05b140fe320903ea1bf05bc12090df21cb006401081b10b620b6286fc24102de43940d8801b00c60b6468585b7048a437a872c2410b5e180c10e8d97048e35226c7c7fd0faa07fa1fbc0091a5200d4834402d8bc20024694802d007200d46c78d1707aa13d41fb50e382c2175417e8174a1c318f432f50df843a352286ec22b0435436e35d8674a1b306dc6b750d78a5e14a286acd59039235ba869c5db0c71434603481aea19f181c294506d809641b23b6c09701891d963b285130ed921fe455887ea19b050409f802aa1970edc6ac50c982ca1fec4038193000e080a004cd6f00120f246ac50c79b2e0a2468550c590161f4c06650bb8c82365a85cc241217201546c490bb0325430e2f28676a183193c0b480a10502089410c50bf82a6031285ec163048206440c9831100aa362413e8d0aa17717cc13f8d96a17309040b1830b0322063c2f980551b2e0a0468550b78ca215a285ac8ab111542ce1ea83f788f60fda858c3d30ba6139c1f14815915e2052857c63d0bde42ba0c3c169030d42be32f90ad8b46221c4578876830f177c0c350ab8bca42a60b48186a14f0f541fb50a580d214a2851c5f90c7106060b4804504720602850c063035942762f4818382d2060a447c0ed21191f663ec888ea13722bc3fd509782d201342f58186a12b05a42f48045030d1f363e687faa0d3052468b47d38fa61ffa620c3d700ca12743008408915318fc10048a79b120edc6b748a58cea220632286470ad120fe3e9887f0c291f363e680e790f61852004c169045e35bc84b8d1700120be407348258ffa1f564588808801300240ee87388f9f07740b482630f9e06142d285a721291f3e0078011035a16bc10c4739845e05a4022818081cf36642f480e6831305a4008818889cb17a407b42b582d20622004c0091b3217a411780f782d2039e0228188801334f411781690012039c6c981eb2139039e11780e71aca0c146b7830b1b120ad46bd81630be2071407b878d0f1236546cd85e50e0a19dc31d86430c92365c6a48253067e342c04880cd0ffa1f3c4048202867f09c415c42b582d2310207bc22f1ade172484b8d17038a17c415a861908160cfc39c88a90faa20fc3978c8d09ca03dc3f5c3d5009a17ac1f944e5a12e345c22984e51b1e0f4c01b83e289cb425c64683d5009a17ac1fa85770a6213ea19fc4e509ce363c1ea804d0bd60fd215ac22f0b92425c68b816910fa1f3c453873909ce1faa004cd3d212e345c00481b303d6364c2e485f1056a13942738d8f07aa01342f583f50816186444087d5104a0cfa15ac22f02d20ad43f5cd8f009a41a215ac3db05690cfe19f8d6e856b08bc3979097191a03de84d8b688013425c68b822f1ade40e46c783d30ba600dc27390a11b2617c40e288a50e7200243fd87cd107221ec1f1861508a61aec32d86791b2900266b781c50be2058c68b81910886090400482b50d76185443e87cf0fd603da452c1c50be2058c45288a70f9a1f3c3fd887d0322185412086bb05694286117909f82d242762ef8182a13715e427e4823914a1cde457880681cf058c84b8d17045e35bc073871f06120b1440a87cd114a208c81c8d8f0ba6139c39b48239ade0c240b1871f212e345c07382c5102a1f3441181b3067d425e11781690092425c6ca85e5031142663fe88b1102d425e024822f1ade05a40c485e91b3242641799096a13336640a48d7b0f1a2db284bc1491af542560d680190431424e29790918af213ea847c8ab1079423639282d6a117099410b508982d2060281cc169009a17ac0c25033911640a645587f298ab1984622c807115e221a620c35505a20b4c00985a9031119f62b8852d0b1d19e633c85a70cf903360b2805504a2064a065c0cb0032033261dcc55187631042578c44987712e42598c3a878735ec6cd83c31add388e8148e22a05b05bc099813705ad315625d84b709623152814d03320521afc8184e23a06640b26fcce231bf20bfc7434e2385fa0c04711503780a617c40c95033a0661b4435e9038a06740cc3629036a10f02942b450858142192410e484991422122841cd3d1ab2090c6a450818e1e0aea83fc2a9053a287a83ec58109ba14b4294507b838206d469550798b0214dc3e48590a0ef04c40aa50598b06416283ad0670d5d41ce1b490718f061e042e1506fa09a057409d802a888717c40ca443d8886144421e506d87aa13d42f383f6a0d705a4834c5eb0311419e326864b0ad1419622685690c96129a831c53d025541864e580b513ad417e09981350055218e29e812c8c3b22dc431461b8c3a165c30d505d889e129a82dc16902d607da42ec5850a521e8c2b447db8fb6217282cc3ff0949415e1ff85810986128282ac77f0f69414e225847ea0a31dfc39582d68d6f193c10e46b58d6e16bc35a43638a7e04b2097c217043204dc32886530ad10496097851502490d861b1856706c1413e2f786410d19413608a813902b9412e09e8156a0930cdc1bf82bf0635411e2918513010210fa822c6c70d823f92821c13102ad41066cb8d950d86356204cc099013a15a281fc16504ae0d14100503d81da0b5281dc16102ed) (ReplayFast.packedGroup 6 0x1eec3e487c7163a2c7c59086810ee21e7a162c64f0d610b0e3bf82358ea61eca114c5c90c29081e0b5860721a1065e3a490ce832316ec2d7805d035900160028d591a2e229a016c8150fdd001668b8d8904820d546b280091a5205840168d9905d6175438f8191069a3524133826304d2342c69e8d9700aa0c442f981970ff61ff445788b10fde205c162800521b205e20c8c3551aca00b46cc871f001234a41758d171b1209040b081911a9208a469e826d07ee342c0488207101622ac40c8307058508a60c88d4906aa35940168d990e3e002469482eb1a2e3624120816106220b0c40d8897100220341148d0b04ea365c32085f3208108a60488055220a081a0c8c3551aca00b46cc871f001234a41758d171b1209040b0826704c609a46858d3d1b2e0c4402a85f3058642640cb402d801234a40c8802d0b9a364c3ae8d6f046a366a0c8cd171b1209041aa8d65001234a40b0859d07ee34f418881911b2e09a413a8d491a160d3402a80911b1e065a0c8c3551aca345c6c486410c7a35246ca819106820d0c1148d7a832309040048d2902c20fdc69e859d06aa359468b8d89062219046a482671a1601540cb87fd1162205c2d0819087ef098c13790bb1a9100b668b8d8906aa359401683f7060f0c1c6b743f79a2e362412083551aca0024694816107ee365c134826f04ea352469e8d0b069a01540488207101622ac3ff90d9031d0fde2cf8d171b1209041aa8d65001234a40b085f31a7a098c1368d491a160d340488207101622ac40c819196460b0a016c02d1b2a0fdc0c88d9687ef345c6c4824106aa35940048d2902c209a413782751a9234f468584430622015440587d3032d06460168d951a2e362412083551aca0024694819111621fc440484431a92098c69e8d6f06aa35940048d2905ba06dc1fb444382c20d3445442359a2e0eec6c44191805a365468b8d890482224c0c88d9b0f321afc3454191a21a21f40168d950d7a002469490690c2900b668b8d8904820d546b280091a52058401685e1191a364c4038d7b046a110c6a4834d032234f41368d0b0122081c40588ab0fe6323c834c1d11add323e1aa8d65001234a40b08c8e8323345c6c483551aca32346c9802d100e35ec12080091a52058418881bb03221fec45787ef191f41a40bc44439a2e362412083551aca0024694816104ce098c13486491a1634f46cb867700aa0c440dd86bb0e0a110c6cd87ff0f3222ac44a868a991b00b46468d7b100f0d546b280091a520b8c68b8d89068609040b0817b0fde22bc3fd88070402441c6a48d3d04ce0c448778d0a991b08d438085e10cee191433c8c8d191e051c87a5041832e001c1034d179a2e0024694904104d6436469e50419a2e002486a8d289a2f0d546b280091a5205848208d3d04ee0a141418d491b2e342c890880b11561fcc68b5041a082420c6bd504186aa35940048d2905c64102841c3551aca0024694904120d30ba48345041a08235240048d2907ee44043f78d0b115e0a248648d96a0830d546b2827f1b2e17cc85e87fb115e1fbc1aa8d65001234a468bc3f716470b746b7422984520dea1aac0091a5205846b791131ab207241aa8d17222e1fbc45787fb21be34f459190cb1b1241046a4827d2172342a820d0cb1b122c8c86f8d3d06aa345c88b87ef115e35bc0048d29222635640e490c92202431a591cd6f001234a48898d590392437c0f8904121060d5468b8b22a083445468590df1a7a0d5468b91170fde22bc44887fb1ade002469491131ab207240b78161219602848428d89043a1adc820863b1b2e092c2f981910d160c148745115a1be34f41aa8d17222e1fbc45787fb1ade002469491131ab207240b781610492440402a8d49032617cc6cb809b0d6d437e1aa8d17222e1fc4458887d0fde22bc40391131ab205bc0048d2902c2323c8658d89063e437c89190e721ca44ac10e8d0b1a92024489082031b2e16642ce863f0c0636540d881ab222a01a40fd86b30bb212842258674a247432c6c483551a2e445c3f788af100e0024694816104ee0a1414191231a9144ae031912903f606a286ec64901364372865cd6f2226432a884c30b0be64422894c5ff2251445e6b780091a52444c6ac81c907ed44566b780091a52444c6ac81c90d761bac30a8d92a227445c1aa911306f635ea845c09b211543960b790e486ab44ac1aa9114a20f090413191071a91438e29d852887ef0024694816121c605cc1fb8d7aa25736241dc8d6ea253018c0d8512782260d8a68bcd6f001234a417a82f71a2e223c6cc512582de0c7c2ff81e504d606aa447c16f111d432632090c8a247365c68591218c8209640488202a23f09b42ff81e52141438e0048d2902c2438a880c05504a2058488f81930b2e16740ba91012231447e0b087fb0ffa22bc45887ef101205d42cc9118a1c705d487181730ba236640168d94a23b0184294482d912e20b288dc0ed05a305bc1685119812209441015117846644566bd9113878235ba864c2530be64322888c57109f5443e29d86370ed144363ae8d92a2170c94294510982c206dc12e8190a1f7028487d5107801234a40b0903f03fe365c04882751a1544162ce8196a207026c05851018e6e1fba87fc16f0e4a0b5287ec16f0e560b52420c873108143ee1338218a1f3176433a50f7a136)) (q (ReplayFast.packedGroup 6 0x35be3a5876891870ffc21c48b7807a010427c48b1823a22be02f852887db0fb427b48ad8bc2178c3b18523087122ae2b8858c822f045c01547f38e761fca454c58720dd04be0b6812e8fff1f143ff48a18b06419244cc04520d5225e17f91389123131483441778bae05da444c5871add22162e390e090f30884845487782da43b243ac16322311e760df907a858f071c81b416582ca22a20c7c163031d059e0b382c68327058c0c9420382ca080a0ffc16503fd08160b282048403059410043df87a60f7a1f0c3d307c10f8e1e983e282eb05840ba417b82c205ea243c57d090d13b626d84ec89d3136c27444ef89b613ba2bfc57f0f391e7e2bf879e8f3715fc3cd448d8afa1232245c57d091512162be8484891315f4244417982c205e20b9c16102e51f9e43a87e6909721d4425400d9156003241dc8b1107520ae458882a8fe322c43f8487391622222428c8a110a11f9645087e48a1722b4285484d916e21323e8c8c30fa1209e4618826905f20bc44c4871905e2212421c82f10851f7643987dc8fdb225c3f645a3915e168a437c8af1121168e43b85a290db21e42d1454d90e215323e8c86f0a99142e436850a801b1f44006419582c606528a9c1312253043c0ab47a18afe1e82858c53f22550d5626e8354806f00dc858512182d644a287dc165224142860b690faa11b05ac85050778b0e41da82ec16f211941562c29054a0a3160c82e4d2982de414235bc16d0d6d0fbe1ea83ee87eb0f541fa40f189c603c20c2c169030906be0b581ae836305ac0d8421782da085a2c9c5810b25163e2c0858e8b1b16042c641ad82d606b20d5c16b035506a60b581a889fb137427e44f989ba13e2228c3d908a10fc61ea83f087e70f541f944a18b0612822cac5810b2910261eb8408843b05b410e421b82da086a10cc16d0431128e2c184a2893f160c24f44a58b061292253c583094d1ee62c287b88f6316143d847b58b0a1ed2004c0091a510b5e0b782d685b305bc16c42d582de0b52169c16f05a540f60b7903c82b7161c0ad41558b0e05520abc58702ad1ece2c287b28f6f16143db51318a6a44c2196c39506591cb63a6872ca1bb05b486e511f82d6447a3e7c21f0f9d41362c3904ca2a300ac45a810d024d453e2ba85918b0214d42c8514d8f76229a8a5c1312293046c1cf815d8b0e0572821c5872085022601e8089228f006c08451458c621d8a8a1c13d073205662c38158a27f161489f51418076020a89fc11b0746410a89ec527025144ee2c183ff0a5144e617c83011ce144ce2128528a263160489850b58b0214ec3e49132907b42d441e485390ea214a89bc869117944d60c68edea267133c2ca51318ae613242c7447f8ae612fc23f459f8b02167a897c67d07a1211e4568846903322ac40c512d8ef215fc1c687430f3944ae3a5876aa247138c29442358b0e0e8c11a511790aa2112275c4db09d544562c08590a227226c37351118e8e1d9a3ebc00d10e61f5a886c5d90b850b0e2c282c2a20f076c698506987fe41a2434c87510d144162c085390b2143be6cf8d2d0376350242ac8c310a92c860b68b20a1d32c7444d50df8ec61cb43ff45038a06140418e489f9142227a86cc5150a4e1d9a75dc7490c3e1d8a72dc39d0b0a167a6aacd551d7606e472d504b8b0e167a41bc5872095204e41b8812a1ab131482c481191422042868c86510650cb62c3811b027a0572195c32b0a4e0cb2867c103022614cc094480d8b0e2032161c3970585432e24b80caa12713748494829916e20a2864c4db07ba13a2848c03b0161207e461881e962b15e458a4b1f8d462c6a435c8c310d6142a58dc74d0ea2170a58cc4dd212120d641b8834961f232442dc8a110b52a1e2c3839d2095278e3a5811306c61fec29484350202017c0434307950e278c58d8b1f0a6e043c0948103161e2c641ba8733060d2c4e8388b12a18f13842b44b1387260d941b382cb162542f604c802a914f160429b88a6a177141420b50b989ba444284cc2fd1cdd20864568820a10b1d243a285c2a10702dc05e80ff0055230646082a91186420a33ec67d1181420e41883d0a0d31a6c24f50418efa1dec2e1472d89c21dec3964d998bb218e26cbc2591e9513ee26e84fa9b2b176433b44f789ba13da6c7c585074a1a743db4d6f8232023620185288117022c007808c8fff18a43ff4d65857e3e326acc6a30d52170a6a4c77306e21e4269ec2bf1f01345e34786950b85342e04b805911691fee29f87fa991f14fc0944c8d8aea053a303c3750c0d2c8e29d86310ed52c863248218963b230c4604b178afe1d0c1c3879c962b040c0a74b13842a170a588c6310e3122e63a18387101122d608080fb00550c1e45c85810aea14dc2c785910f8e2c7c590830706fa0e1c5888a870236410a183c7c71642181c45e887510d222d445b88c50afe136c40483070a022c5c27484c3097e2c4c1ee8b14917315b458f48a78aea1642432c8b71169206e4328791115a22e2181c2bf0605205e29f8800902b22b4432480d872a046c82548098afe1dc43df86070f3a201e45a88b71189200608781288fff1d1c2c2861f0b861df434787b08ff7044c09447f389ba1cf483385c28cfb230c41846078f7e17263b887908b3f043c82544438b0219f21fbc5310ecd05de01c817686ab14bc2bc84f8860f) (ReplayFast.packedGroup 6 0x6fc63f4c819902072c64b52e98c7a1982973c587156616142c38383157d413e241904e99631efc5ec4ca1994232f40da8cb0a5cb00f404352e380ba06b2970c05d03514b7e2ff81ac951f02d454752dda1ee4b0a96cc58725b24b6e1c3838315a14b662c2858715c216142c3837f15d54b5e2ad85590b0a161c1d583af04120da296ac01f0b854b4e1c18a96a5a3014c95f52cf8c0606b2966c7c10f8631ea965c5850b0e0e241c08aea832b014c0ca52b58b06161c04b92b4a593190410152538b9a1b242f7925302e94b1e36492c58bde185a961c05504be4afa960c05d00554afe2f98192a57b1aec953466b8cd6170a95dc097018d4ae637b86b4a56f028435b52b580b2031a66bc603211914262848cd71972073464e52b38a7e1daa6a8c2f105ea3a32284c509198a074464d45098392075c6534319863207440e78d8a86333a440ed8d26862f0c642848316824307340e98d50823f048408f52b1806240ea850c64904464282957d0330cc14ab63f583f3008207ea955c42b0fd5165e2cb859d0cc1382e9558e0b05f63992955c2e505c637c24cdc6870f3d26664cd899900550c9e29387b10f66180c142832703614aa617a82df1ca94a9e3218674a54b3a7c17a8fb28d2f1a5c202849ea54710c42ee804107e94a860e690eca53f17642f0876281d703ac04f802aa15f171c85752018ef2480294ec09b04394a6e02085dd08620fca94cc22703054a5e08184f8a5134a2473b8e47038634aa944d289036e073c69f52899ae206e47664d359a6a07340e081d91a3534d694481d3037634d2944d2891a3d4a563279216a5271a6c268871aa52303b416c528f837605d2946c1bb03823962945c47709a94a260e38e3ca50f07a48445285a50a4a1c73682f91bdd4a1e17b82f51c214a167be8e0b060239920c1c5e503054a0e2b8852d22294a063da87b70ea2410293fc0bf017200aa93ec4d124f71c6c24b8712a4f305ac0b481f4a4ef012402684f8a4eb16cc2dc86b2a4e7169c35952718af213da937c52f245149b62a38484a4d70b4c39587290f6549a62a9855506cd499e227802aa4cb191c22852638a5e1102930c043008e13e292fc5d903e9497658d87b6856b011415a525b8ee61e4292cc0970191118625c8460a4af410458fc7b3163e1ed292ac5a905a5494e30b925190e21fe2927c5150a4a10fa926c5cd207643dc0c9524b827204540ab524990860f7a870c13921c1491e098814ea48b125c26a5243888a1222920c20906c148fe2b187b4827f04fc16a51618232458291ec03b231148ee3b9865b0f2548e609984510ad148b609982d0823f03a408f5147801e451a219c04b214d108621984210a5117ee2fe85fb0a514266916923921323e3291cc2e705d63a3a916cead245a3fda15ac5e504760ad21d8c5870b0a0ec291bc3dd09d548d689b85c8a4671ca481e52318e4a40f2917c22b164148b61718f98a45708241b342118422170a40ec04302110c0e181912d163a2072181c373060548a61ff84c50881489e040811310c547d609b91f486ab0fa40838354a44b1f6433052238d3a1eda910c0110109487e4328790a43b1a0c3d0521b814200aa230c65b08c1430e32490c2a4331de41c7857ea42f026c10c52158d3e1304251521380ba4502908c3d90ad1483e34e9054a41b1a6c24f520b87ba3f42904c5f92081481e293815ca40b1dac3be877b240717e42ed85c2a4030e3c8c151ffa0821ec28fec19903e547ee0cd81f0a3f3178432185c2a3ef06640fc486d90da21041ef51f58efe0d928f9c6370ed5085610a8366a3e3072c79f484390861fe28f7c53923c947b635386a10b8547ae2f183f2827704ec05c8154a3d31a043b88b1d23521e7c059837d02b54676221919d085604928f3c4090a5147962ba9114a3c71f1c88851e18222021a8efc77f0f7147761ff849ea3b701dc0888126a37701dc08891baa3b3011c1f851d78a7e44f48e951d587f641ba8e9c53f23a318cc3b551cf8c661d928e6c15d239702dc05e802aa39315ec82f814ea0a7130482951c78f8a47163a3876aa15b42b433251c38e8e1ec28e0c74322bd46fe059848aa37b18bc2e151bb8a7e04aa8dcc5eb214d46de0879076a36b149c09651b3821e04b28d8c631088146be2a38460a35b04448a851ab87fe13528d4cb1d10aa1dc4340879b0a0a122a8d3c05d03e5469629184a6a3470e8c0ab51a189ee0f6c22e519f90b623243d0519d89f2466e02383f2a3332134231516da2da23228cbc0bf20ed465604b80b0a327149c0ab51918aea14d42c7518f823641da8c6c0410109462e31b862f07e5462602c8084a30f0e748c2c77f0f650236030808ca3071a0c3cf5181887e45fe291876aa0f70e7c83d517d8a8e1e6a8bdc21306cd45e604c80b0915714b445551778b8645d62268691093d45ce31e85c70c2e45c6330916f90e621f28b6c85b091145ae01e80848937419c24d8450a2d301041f851678bc219da8b2c5370f92165208bc11d022d458e42888669147122c587879e8fb71f6c4515161822a00aa8afc7710afd45760aa813d0751456e32d86e4a2b3145483b51578bce0fca8aac44b093d44e629b91198aea163a876c5cd2075438608a80f0a11717741f9507b83320cca837c445090941ae0cb90698e9606c2832c68307221e8281bc6370879))) (q (q (ReplayFast.packedGroup 6 0x2d1a881c2252205434686883d0a7a706640fa50878efe421c1b393d18ca611429e7c4af090d483e1cd920ea17314b485c53cd8a6a0ffc261843a8517031c14550eb87ae43aa5b7c37516dd4d169a2804708754f2e296926127354f263a983a10f714f1e3a983a124454f160538116a7871d4c3d853c1833607d29dfcfa705f639f2705ce0b1ce23ddc1748e14a77b4e749ddc55d094d4ee60cb81aea71316949c453138b7a16e41ec9312a76f0f6422788b4a76b07c489081fa826b04d42b0811326a24d6445888b49b3f16cc1eb85b907b2367a9d9c00f01614ec625386f709414ebe04b93aaa75b14f404353ab80b203128dcc04d23714ea6324821c8a9b142c2a653a7809242a29d2c13305b14e8e2d385a90f094e8607682d6a73f101c294539d835206ac0338196a73714b485c915725fd4e660a18568a72f029410e44638806435a22fc45f0a82118a990d32111754e569c685e30ad21e0c33a508b8852422a9c9c1370efe0d9a9c8c4930ad14e3e201843ea71b178c3238674a71728549948a18a71316bc33a53878f1a40aa9c2c5130a2a0cba9c1c7230f094e06201807b087d4dfe02c80829f77068c1994fb59e723ed43648fbaa6fb0884881537b8bce4de602390a686470c8c19085288a1f143c2b453778b5216dc33a5375841e0d9a9b9c5e9215113f684984fca6e3101c253536f8af215a29b6c58307fe435a9b5c0c100554d9e9b381faa6d319a42e15367a34e0212949d2930e250466098904302b2025c08c51ab887e46ac21e536583c64d8e02e8086a65b128c25383ff09b1421e2c2877f210e0d9a27ec7eb09f94c8e299932ca5b74b6c9918aeaa6c30f44868878ea6bf1a149ad87db0dc94d7625c868526b61f6c8ad535b8d0a490a915c2a3060d46be44d889d163a21342bf85438a8646ba7c8c0ff020e00aa5b6c36f06e22db240ec81d029d340e1cd877f1e2533fe6638cff0d92340a789c13706f248aa77ecefd1e263e441a38fc89dfb4d6c78583431df94d6e1a683451f0d4d661eb84df0a5148e601084e324714d5e94b853322ae4cb28d6c51523594d5608680f0a6a7143428d8128a27b144c89e535182de05ac198534f8a3213849a6c2d706614d2e7a18f4d09ce38127e1cfc91f86115c7e25349a6920f041e48f4ea6933cfc1e28fa887734d241e083b907923d029a4d3491e660f147cd5349877a0ecc7985347880601aa9a2c44108764d0e2ee90a6a65f15e4299932ea683016499fc03b010d4cf678e8f97068e3f8a99dc53d252e040c2158126a67323144148352a66f490c3ed86e6931326244c388b4a66b1a04587c7a1161e490a482c905120e00aa999c91d123e00aa998c11100f2049a997d297265a179c93083f28427084c10480b0a65b040c58c532b873220da994c5350986163a993c5110b1d4c9608d839f208548de2b5923682330464074802aa6470dfc1c18ae0a4a70734929523b8ade48ea8d4c7bd2351126e2a8849a915b1764456412183a20482832c74320c94c7608a8154a51f17349474d5185f2354297dc58526394a1e2f392fa8a971dc42a5521383c6484a193c067064d047e02d811ea3c700fc94351a38a6e478a448c11b234505de2c2889082c305840bb487982da21e297fc52d25fd49b6340926d0f3d499e25284a3080e499a990c89f0dd11d363a8874d2082345c3da50d789ba435a24dc0a309354c7e09e8154a63b137c1eb853f26371d1c294531986e248ea7decfbd26320bcc17e8e78a6333e8c7f782f71d113ef67de8ea905de3fba40dc733103613b298bc53124e14a5e2bc929688ff0f541ec847ea1df14b42b884f69a6b34d487781c703a63922989c7850ad1406e04093149dd740647af86c320353a869428e1b05ba37ea6cfc6b1094d34fe0f481849a6b367c77581b91d411e7669a93130f3a391c0e58d3ea62b0f541eb853d087d49d693a91c286bb0d742b453098ea64c2294bc533252d48361ec83d724194c4e69a8d5b1cbe06e475f509f83d6427a988c531261f15e427c530d8a6213e2985c53f09be0f5c3a59309822614a2983c53b23e53e262e187c313753dee3a587b69cd739ac7bd8e7b05c63e927bdc2dd05b63a2a735ce6b1ef60bbc7c453059346265c1ee89b290ef026c43b53038f8a470a980d2a70cea19143d8515b8972456a461c4c511854bfe2b884f8a5fb06641c98332a5f713d41fa454b8f7e2c5a1a8c39b23090d3e1a8854b069d46f631391bca40b17e432585c28f2b14dc3e3874723c61edc90287b28f1f1e3c2a18794a5f3003c00c80b0a167011c2f190b2a5eb1a6434985c2a5170eb40cc833092ab160c2c0928a92a7254c4aa85c295f302d457c522f813648ba977c16f02da0da2163c163058d00b60168166998b01740414c87990e3312928d2510c294b9e2ff81aaa5ab177c0f6803f030932e60f392ee994f21bc43d4c9d8fba1fda64dc55b0ab248aa648c20d04164bd496a81ae990f321c64881cb194d321e0e692e6990b180c0d74c7f990e31fc64d81cf190931fe0ea81c918fd321e65c8c9d0396321a97bc435010d4bd62d981a70055331664d8c8503a63312979c5ff035d4bc602e8059051d4bbe2ff92ed80ba06ba975c63f04054b9e0ec8c7e97a31a045e852cb8c0606aa657c0630351325e96592e6990332046578c850372326a640cc81036a) (ReplayFast.packedGroup 6 0x52fe39f8768a97b079496f5445a8ea207299cc2bf267244b2a0ac0971169460e3b891829053231446388cb1052208441a834f288a0c5a246c5050919123e0899415244e01dc16b85b109c21cac2948569091e1022a5dc57520f1511612183d081d714e40759444a97301a40d654b78ffe1dec98140eb81d6055aa5ac7c723dd52ce29c9118a9630dd4a57c33707a152b61ca9152a40f046c8215053822201e44314697a40e1ee2260c4c120a645d434b866d8cda170aa55c571116e4e6aa54c5d90ec9529e08d815690db0f4c43650c584ea491424b858b24b21ad426987a90119168686288748b33017421a808b25ca323c0898cb882f71d1c3db402d8b321684016817aa94b1eac14486b4a94709e42ff908ca943115c20783de903314e42ca4167901640a440c8166a6f317749bc52dd8c7e08128aec5ff1f17081c0d780670a5139b696e81789c2345741d742ed8032004404342e585ca3e2ca5082fd05c63842172d4a305ca3a341768e6685cb0b9417f8e6ca94737bc6f982e71bf552867c58e0d05d6389a7c5c30105f60ba47c5549f80320044041549d8ba205ec3f787370c7e21d2717c039006a38baa4dc6c325d1526636092e8a92f4dfc02c9153018d17562ea8301006a05e2402c805101e52560c980070405524e2b3815ca9231efc3c9548f8d362c6c8ff548d8a7a522e45a8800a6bf196c14f935ea913016492c54878186452a8f0c12923c204928ced323252e179c08185790a66467299ac4ad2669384e70982f505d23dfa709ce1d05ba384aa42c1b903963b028d5d47923561362a41cd8508223f62a40c401087d51fe0128017016151f60118015016151ee2f3919aa8f314ec29b84d8a8ef11342535475803600840644a958d921b5481a4a9385a2446c0778126951b2a54549865b151951ce050821ca8e307ec0f9805d036103ae096812900b200f4075459b82d2166c854546f807e061aa36cbe1177e063459742178142085aa35c72505a551a62e385f108261b4c30b54678b960b1ca32c3df28c720ec3fe53ab80220322843c77f0b0a421a09cc097010600ac9d5813926a95086328821a9efb50847368f8b05de3df2a10d4211d1a0b747d3542185b60b8c73e52118b0e04c49084ccfa842333a8bec855163a45f2a30c5370b29517e24f84a3080e0312a2ec53f0ecd4c36986873ea8b701541248192a8b3395c73b81c11c7d37c66f882ed1cf9515e0988158a8ab139c1808bf0a3cf065c8f3545381821342a28c2ad25ea1c4aa27c72327461cfaa26ce391f820bd4756544b89ba138439f521d87124872a24c7530f7145f624584890a0a45f2a23c2c30ea6087432887b0a88b043c0ad54438efe1ec270dc41107bd07fe04881fe8d6f0d6c35b4e1585a20b4c00d85b103612d4e70a8e1b05fa37c25a7cb6116c627e45a98b4ea88351040988a98a88315d483c8b5f0a6e163c5b08b63288212fc15c8b590d6a0aa43408f4b06ea2d3aa20c575029e010c0588097153246dc4fc543f8a6e1f1c88a543b8e8e1f148e94b5395320dd42b78b53101a2d44a1d88b896a72a640878b530ade1efc1ba87710f2e454c1d487fb01e650ec867880916b6140440d4b5386fa0e0c41b8b52a8771cbc399943aa87b15b4329c7331036140440442198ca60862a1dd32316b550e69138306a86f14dc3e391e4a793044c9cbc74b26a14e3682093c887db1cf429883eca6b712b49ad53198f864c6224dc565093522b629d88ac88d311a49c652378a5648da998c53d26614c7609c931ca1cf194c9cb50e5863e09dc1ad90e521ce08728ccc56b2331278e29f89e2992305ac64851e98f7a47a298cc56f263146968d287b6a86b1e346af517f8e4a1cfa801c51122fd400680190010d7a3ffaa19c1e5057550c63148768a85f4a8c02083f50bce1da2a16c6ab094d477e1cd91dea8571a7498154298bd21cfaa13c19d03f15096312876aa847178439f47938ee21e4aa10c4e309c20b52936c7a10a0a49b2a0fc7c50585507631991f6a837187c2e154198ee21e7aa09c63108792c4e00f802507ae0314250462b8726504c58946218c561882a0bc0452205188631085c2a423137c90848b18ac222c2a0ac113251548562259214a6d711dc236849e817702ec9b55413834a0a4aa08c83b10f9503e22584bd23b9431e2e19071218d364e6c98e9703723b8a85ec51b022242f2a06c4050a51502e08181248e5b1cb468b51b58a2646d28bdd0cd22f600aa3a6c74d0f6550262f190a6a5df04dc97752878ba205d20cfc04b250d01ae0cf806a89f720bc40244f989f2455c27d404980924222a03c16f02d60cd2a02c1bf25a1500e7c89092a80305bc0b68360a7ff01249b953fd8aa61eca9fdc3fb095610529fcc063035d4fde2f185e109ed1f6e34287daa7eb1ecc3d8869d074d4fce2b6881aa23b019488e521fa43e23129f8c05900554a2e945832e8b3716ac01544cd8ae613342c7416782ce166c0bd53ef8bae05ea9f6c09908a14fae03180c4a3ab12ac8ea53c99ab24f229f4c36f18694f9e2b68d48a7cb0a7c1e853278ae612fc9939154a7c712fc2c753e1815e0dea3edc6e70fb6122a22dc56f0f26151c22d53df8d3e1c4a9eec2bb1a060af29e7c445279d4f6e1bc814ea10f421c2b453d9a7b21a6c34e8bcea7b3319c3568bd4a7af0f7460c53d58546)) (q (ReplayFast.packedGroup 6 0x300218ec95b102e25ac4b4810f20ee03ec08091cb12ca2fe426d8bed063a12a42598bff012e14f44b480c921d601648d8431d92b630044ad896517f2142c1fe850509fe136c40b896b12d2043c83b80fb0202472c5df829d02062ff44b380f3016615b418e8c030d0e1dc48be879b0fbe2184222844909d613b42e9873110da00cc071431d92b6205c0818bfd0ada141427f850709b62fb44b58969021e41dc07d810123962efc14e80f322a60df472d913f17d22f841b887730afa0f444188833103e187443287470f221cbc887946d063915f619d886301022cba285c95b09b62fb440b896b12d2043c83b80fb0202472c5df829d02062ff44b28bf90166454c1be8beb17d2142c245885710be21944098261180215b43b98d4911461cbc6018747227e443ca36450b92b6454c1be810f20ee02cc4b28bf912d6205c07d810112d2472c5df8beb17d2136c5f6829d020619fc343868518062ffc89f8be1180214f45fe896912d615b41b8850b10ca25c46a4450b90660f4419d91c70c6e2cba26dc95b102e25ac4b4810f20ee03ec08091cb177e0a740818bfd09b625945fc80f30166454c1be83fb0a5612c45f58be918020dc43b988a3180644fc5f0850b0cfe1a145ff857d10660f4419d943b165d15f65f4877317fa15b44b4896b0c3a21944b887908a1715f4245885910be20d440983d104c20c34187850a91471a1c4514beb9cb620346018be10d0e1d0c8cf848a97cf043c97d4977a0a649622a3c08d24b112362a3848c92e71d1c86f49718e5e25c23c8c4ed0f220dc45f349718a7e1d1c3e294b70ec525be081896d8a6620024b2c96512b625a44b0496592d6256ea5a8959180e2564a5984a923de1eec2ba810f20ee02cc8a9837d0f9225c44b98c0512b62fbc4b08bfb0d020fec245885b11921e7c3d087790e862fac4068be492c3043c83b91970172257e45a8c8e92b744c49948bf517f61114340933509121d0c42d8be5119220343cf877917d525662ba9079296a256c4ba8959181e25924adc10f20ee161c4ad87fb224e4c2c685489f8e96460c34188c91022227c13086e70316182c198905d0ed1256e29c810f20ee2004096805912be256ca0a495f821e41dc29c812d00b252cc0368801095247bc3dd94b50166454c1be8097116a25dc4b791c1055223243f280e292bb1b0c36a8d008273016401d813892b347bc3dd94b3021e41dc059915306fa25b49cb895912ba03cc647495d89521d0c8e088c51192187442d8c1512c24cd4340895f091644c41fd895c982b12fc261895f246e25722cfc3990b3d303e94b94b308e64672605c86110aa47525f1c7c7178b1d1c8c24b378e8e461a56ed23f2349290631b94ee93071d1c3e39186930317ec31c481b9036308a1a8c7c706a1206e60e8add29f6260459b8a410a7252d40878c2517c61dc41ba8801025a03cc08180811836303c2b6852b103519363268450930353ec15189811816290460e8add296652d48258c2517c60df41cc877106ea0cf44c18bc507a220c44198b1d10ca266c3038c170ade12fc60a49838e5e1ccca784981983a29041a0898113062b74a45c5750a6e50fc087907722a60ea405b80bd291553ee3df8c1d286e3092a7cc53b0ed553de29d913aa9eb043464754f3a35a04b2a78d323183553be29d8440a9db39cc76481b51e65525624b86b481d7043c07553fd8e8e4ff4a1f4e1b82de05ac19548758f7a2d22411c5cb1c351cd609e877f073a0d9a38fc5f30c82094ca4a41ff868e1c7c17381ff10461cd22ced09b0e6e03342ce8874a9d7147428885250a2e17ec0f784250c7153a67848ed704a2374a0b8c1711c8a071c6c9417182e2074c6c947cd8f9a064aa73d4b70e2153967fa8f1104a63b7aa71c3a501861ee42b18567094e14940ae54e18e9614fc85887670bb645faa6fc08110c553768e5827d2495536e03182790351465e0889196a9b314aca6754d7803a008c06454d589c20b5a199c113066604b409494d380ba4b92a68c10f02a91f6e05a87daa99f03cc9f954cd95962b9c15f8adca8830e948a953db826e4f6a7aac0cf1ab9028e05180c895633d54568838115613d561bf838515653d4e7a98f570d7a3d52984c58526114fb608888aea7234fb42b451bf8986031a85ec16b02da0a3a5b1cb5f20ee0e9a5afc113021e0e9a5aec10d21792d66833849108a12d5638782b896a31a0c3438ba6969f05449c84a9996ba27e64fc8a9916a22d8429c8b4f226213342b98b5516be163ca1f84bb097e2d8c35a8b5905720e1c34083fb0552152c7ab88c907520ebc42d91bf22d92d5e3e491ee969f50dc5a74a99a86e2a64a56837b28812d3e5a78b5687eb14c41fa50e38c721d2c8715045a99a41147ed86bd1fb953367ef8fe70da63fb2a65cfa91d1e06dc76f54c98dea52da9c3d38720614efe0e781c31c812d4e76a81b71d09225e5a98897277d399617e8e64a98f0b9c7be5375a6ea0b8417b8e66a6eb39c41758f76a20b00ac86693748d231a448ee4c418a7e1d1c08785870f8e44142a785530aaa14a48e18c4102a9531629f91f2a9871bcca5b41958062065487b903aa983092c346516d821e4c7a3cdc687016a45b43cd53e38d0212cc3b8915b113641be42a8b1d20de14143cd4119808604629d3c57327c53eae7d58fcf05de0bc474a93a71c59) (ReplayFast.packedGroup 6 0x2e8614380c897332e6494282e105d637c25cecf7d173a39949ba4b9d9efa0bcc9ba4b978e7e1d924d7c0810c6e4c524d5c7c70f92270a4bfc9ab172e161c5ce834117ce137c098897f133e15ec989497f973a161c9858be712fe25ac1b783d5252e26bc4df856b13762e7e39988b8973b0d045c94b97868223b45c9c5370b0e137c2ba813123ca1f1c9894b5786760a941e849ab922e23445ab8029002e007c0128581261624141bf834126660dc45c98913003e009400b8029266615b448d89050b0223a41ea85b909be16cc2ba94b512461abc1d593130d0222e47fe8fcb09ce051471549a987062692266c5370999269e157941c934b1de4340879e92f71d1c3e28d8e92c70afc1bf8f7892231d2c5cb48e991d224444d385390b02043c9ac89630e9625ea4b1c9a70b0214e4087935907aa258c4d290ef0eae4a0a4b1cb9d13560e1c4d38539021e16044d487bf26b21d048af88c510ca2e7c3998962973f15b45ce89ab0c0e258a5ced4b5134d2e669428ea105be0ba473e4b978b0214dc9ac4b9583da51ba5c9c3d5252d2e463a5858702364d625c6c0f30ff52e262af85590a512e0631e85d10cbe40cc9584b7d97b20e0461b458d8ae616325b9c66f26d12d86136908c955717a48bf4aa3843e215a54fc4730f35282e118909e94074dcc3b149ff9aa6279606a8d0892c3025c9d9925892b70fec1ee844527f6445c243494393ca01cc50a49418292205a49fd255215124f669281bf1c811f6e34091128eef06dc79b4775a5de45ea307c74b23a118365da85750a6e25044a1893d127e302c2c8943f0b1e41e45058aab08162ef42548bb912c2043c4ad82a91752134c83b89ff07f61a044bb845301662d843ed889b1146183430786e50eea1ddc856495b92b60e0c5c449ff928624fc9928a0b125a522a4bbcb1d10aa1a04259926c92b70df45f18bbd070e2aac4068b7c925f14c458c489f84ea0ae22c8c89f22621644605892f296a15d485a932913fe0aa44ad8ba117562ab48b6892d01662a649ae8bbc92b744c485a8575265227fc4ad880d12ed256e4ff82a9296a25dc496895b16fa459c5ba497794062a824adc743070e04dc2ba94b3296a47bc6058a9916aa4ae45a8921d1eae232c1d7883522da256c19b83d106da25dc0a749ffa96612a4a5a8c0b15522eec5ce8ba722a652b48b6892d10360df40598a990e862d445874959895a196c3b894910d0241bc459492f913e164449794b512b244c42ba932913fe2ab4501cc0b05522aac9f18aa293ff043c83b837b248e25de080919492b344c46058b81173e2e842ba94b3265212a45508b97021e4cec8f48959173224ee45989398e664f9a497c89f0b2242d449c893b0aea4ca4554810f20ee522c9928976925b043c995489f953e2e4c2c894b5172a52cc25491ef0f922e4449684bf171a24bc41882a90a72302c087915320ee25641be80b306ea0f4419b880116e603ec4069325113e2a62497cb1d2352152c05a8b7322fa2a7a496c59123de1f24a59892d125e134c4b08a9e8b2316444ff4a018186450a2c8d10f2262280460585750b224ca450182a914164f8c8c2c7c71419460613a827328ad45f69928a98a2cf302c5bb93e316fd453687b92b0a21f42d4504507b82361d2c83d50f187463dea605d14d1815303e21a84d889db15b42764c0b981e302a86fc1110259418e3a4861f0ed53b363a487451d993cd68318f351d9606d473a5063a0c639740de8e44a0c706dc0e48ebca08f149c823808120da418a766c71b23f21c62761d03302c1208e01988229d6f14c43b54c0f981e281a60dcecd039a3ada276c52b09d9303e60d8c0e9a174efc69c4c1b8e8e1eeca2e92b30bb614fc60d8a99126e24d42c2943b21262c8ca6487ff060e2daca25869b0e4a437c5c28d0b16f6044c198930900d2479a685c305031a0ce415f8d0b1d85437e1838a990f760b0c5bd8d0b031a0ce414c8eb6a1a71d1c0bd92090f65424e3a394b72565306e6078aa70f761a741d28d8f18361ed269fceb91b7e094477a4d3d8ace055a685c58525964e74680c55f2385309627184dd0ac22072611c2852595307608790772682049a60dc5672325305e26291dc982b010c0a74b6d86fe34f25b3c37516da2d9a607cbb50f862eca275c68709d5302e5da87bf176d301e2ec86eb0ced301632186f122cd027e0a8809f28be032a601c47321152ff62ee919a97f721c430d4bf984de4b3a017c02f00e92fd62f7861710f6426c12982c697df011c878917897d744f49594bbf8076025c9a0827512ce503c0584973910618624b8c5df01ed259e138949692cb10ac3cd808490db1774431c04707e6424c8534861a3de136242cc5f10f99215e01f8d3e9087044c97e479ba6ae0fc23c8c26d27d51cc629d91808ba714ec3a591f287c3175c1f0857d90860582285c3fb1145140e01d808489ff4fb497244eb981648da26dc31d145d122e8b0852888931d2c29f90b121a61d9a1fec3fb0962122a18ec95b102e25ac4b4810f20ee03ec08091cb02062ff44b28bf901e602cc8a9837d063a1eec1fe8e5b227e446c5f08c010ada1f0c5ff853f287625cc597946d0e5e0cec22484db17da0fec258848b0cfe52dc8e344db92b60ff4600831d0f862ffc3dd87471645112642b88590c3a208428184ec87fb0c744ad8c030f7e)))) (q (q (q (ReplayFast.packedGroup 6 0x17a4986492984a2096476d49118bca497a3cac33d05463cc22ccc827106113b60e98e40897f138ca6a448f866e4d82075c48f097e044c9e4891101d62ab41d08794897f14fc25f874717261f1c2c88d9f287e165420583a50aa615cc3d893f50d5a134a25fc48f12522ab2247c4bf060e1e5c276907b091e1fea276c59929761e5c4948a9d22ca1cbc3068c0b070e4704465883509da302c5b3892a89db302c1c3860d2382232c41a88c50c3a164409b84ed191a0db4495c3d1066e2a6a276c0f3020613b45c38b6892531644a5d85990c1a14fc087892d208620048db946b063a24ac14480c3170512fea5d81b30a7e12fc0819297233a04a4092804107ca016c04344bf897e06cc15e922b175e06cc2cc91ef13c616443ae8b790c220cec79b44bf83660af49158599125212fc4f1c591081647bc3ae87fb224e427497281a3243924a6306856d03660af491587970b321cbc605830506760e1c8e088b9118a0db430e8591081613b4079853f183a323409b89e28fb744bc8e0459992520c1c915859906761834a5a94bb26460af43ed8b6706f63cc24f1c3ab1e651f6e4968b8a8b3324a491583070a7e12fc08993c90e9624443b487670f920af407587db0ae61d2c2c0853f0ff6449c898858f25aa4b942cc93ed195a32dc0db8c988fb71f2455482bd245618342c086791542196c25c8f61198e278a075c39f01d512fe29f8a9d021e24b42c88b71081631045bf84bf2976206a25fc5910c1a302c30884bb16ca2dd42b9858f097e2ddc8f487da96cb196c9909318925324a45b2923f0ff62a7291fcb65125242e48d18b8b0c1945961548aa896cb24a48d18b650c1a040c5c5caad15362e1e4c98aa496cb1644306848f125703cc6058b7f0ee2040c5bc916516c9123e089874b0332210c19880ed224e1d2c2c0853f026a15d424794b29253468c91f860d021e41ec1b18077021e323c496813102aa055c14480b701860d44494911b170624ac45a4b8386ea0dec19b924917063e945c386811715492619b8371057e3dda494c10f0262055449480c306a202dc45a523f8f92473a8b4c42b22d144360b684e109be1924886520389c2137c901521d83e61ddc183520d892e1bdca5242058dde4a9a0b3c80f105e1a2a016c02d02ce0812446c2472591165e420888d1106165c30b5209a822185a8fcc51b0a1a04b28f5c7030ce9479e17d80f4a3ab0104a0451b18b9a06ec2f88616a353102c04551a584965012856c4112159467e01d805d03ce4bda8ccc47326f5464e21a933ea30f165c30a51838076137c271809727e1143e286850ea2fb17cc961917b89f61a328b7c7eb27fe13da8b3c5a50b4e1ac28b2c52b06ea4fca8a1c4dd26dd432600f802501893df629590c89c4f12e461f4dfb8a461ebc24f44998b06145c24c85689aa30e9c9e183ac912f225c6fd8d511be60bdc7134b9d973a4dd47be4b9da98e2e726fdc8971aa20bbc1798dfa9c2b17cc0ca4bbd82c22b747ea48258c82094c41249578e961d1c1d74825a5a22094101435d86be0d724a9c1e31779254618f82831c29253e14e82a917a9252e6e88f071daa4404742494992923da43688f6e92931afc3628f6691b3253c1a888d9128f131c8b248d991b250dc4a748d986a2253c1eb83d90b7216cc358849f0986251c25f89490952007c0128577018a255c4a883d50b7a16ac3e088d9252e450c4a588c507ba466432d8952a2870d442c1810f0a724d643a0857522a648441be876f0afd445e154829d12a12e8604b849700c62e82889c5c70bde22148b78616a21f1bec92250c38f7a4f8a856c03328cd3ff61508ffc97c700e45f143e180720f82852c52d295541be2e794a0952b1b7c54a4eb789c63ada723c5d71c8d40ce11390c2980f190c6034d9f8f8e4ff2348c44d0d211ade13f86b696270f6458945779b3e0d4224dc55d093508ee117909e830708ec0c140a5814a4f4210cc0a504310fb62bb83ec8c5748341a8447f88fe0d422add0bd0c5504d62ad81349ffb02d49ae4ebf895a4cda75bc51b269d2c4e58983509d4315c49e54e4780720f8a71fc3b10362019c8524e3d8e9217fc9594df18b4a16c43a4862719af3adc39f4c1b8af615e48534be38bae49240b04bbd80ba2fe25cfc047216611ec93191ea850f0a1c66b4add8ba240ea4d5c24501224baa4c6ce77038e38fa3bbc98d0eee51640de81c51cbd26364c68c1b0392074475f498d9c7e38f40eb8e468eef06d40dd877692ff16dc2d3873e924729ec25c8a62923f1744958490f85024ada204c40b0811242e3e1838923051e8e35694e28d2f0e9435680c315ba538c3d1869691ff407481086bd204523a626f93128f431a1c1c487a086a326344bf890b135623a4a5d83511246247c48d87c105524f8c48780af11fd0d464d585b90b661d1c3e3944306a21aca5c9c39b17c5264e2b689929357263448b499386ea2e7a4c6c97f132626345de88ec932725fc5c989ab0d7637c44c98bbd11f937c63e3943f27fa154c1d2927493572e4c29b89ab23c92e4e5c988e9177a3a8447c87c105524f8c6f888e69d4315d483c88f09cfb075c0e88d1e9ccb1d1c3e294429c5714ec21f4df1815e23526c7c7470f8a461a5dec025003e45b449680c8977314f498449a98f8226a25dac80729212ea61d182350236524a5d3c7c5278d) (ReplayFast.packedGroup 6 0xd442e1482984ea432a1c5c38b1051130637d90c48897112c26050938f864d7a4acc7bf12b12fd60e38bf496fb1f148494b5d9efa539a5acc52116b92d3e2c18b4e871b0e3499c41358aa22d62091c12302691e863d08b7ca09f0964827409f8aca027a0b8c06d02e150c60b694dca2e717bc8b9540d90660f42921c2a9248543ae8758440a553065c95451778a461d3c8bb4d178906097c8be43fd8d0e0ff23aac5830eaa5032578c3d707b22bc258fcd17163d19f61c287bf0cfa152aa0ec41f010d5056298873d286150461d592db1f9d04fe1b0813f06cd501663987bf18e14ff613d86b8a7ab0aa49ea53fb8df63f8a082c69b260503f607e810523954fde26e93f711494fce94e8d58a7e3317c3e18c60a7cf31bc3e18c70a7c7206c5ea818d168d4f465e68c13031a2cfa9e5c4a106a130063e18c00a76730cc3e18c34a75b220433b495b8a2a0552255c52b0956256a9cbc3dd1fb14dd65b99450a6df1d243a28b72a08f0e2455c4be1870e2b6a59ec5230c662cf48234b2f965e2cd419e8be097870e241c38bc2a6d30e1c1c18c08a62b043c2c3813b18ba4c5401545618ac205729aec2a3053a2c929accc21169606345ec534f8c62230a99bcfdb1d0a06ec76a53358a76230a3d0c38907062f1a246c3890d0e1e84246899aa65b30843df8c1ea0cb0e243e0829f20ca44be19b912ea6434c4c1985315a3224fb2421c74b10851b96259868112ee1b92989c529032e52e2984c5dd0c714b361cf94a68cfb19f414c4673a59a19ca197c74b02265384197467398ee1efc63c44198c221062335c6730cd54bf67e783b71f511e8e1d287a30186149c0ad47b38a2614543d94d979b7e365c77a436b873a04f41b54a89867a0cdc5444b2b86122caa97dcf99047d4bd684a823ea4ef28bc19b8a3e9a7b49dc51f4b8787b22e1a3d9cd3d0f6549de19d89f0a2df16c48b7525ba082470a921c29d157546be397925a965f0cec19b8b2e86233ddc76383111f350c2e7988f4106163ae28c8c56102a93b269ce8ec886a70cdc1a9516f8b6e1aca825cb050f862c0a69bc5632385317609d80bf00550ff605a83fc98b712b49214655836a3a12226c44d0ca931668d7915a98af201c900459589861652628c5b50b761aca61ec74718574a7c9804c1da65a1352608c5630aca0d925e5c76516af1d1439f474d8d8e3d1a2cccc1d0e990d4e1bf836f057e0f442cc835293671d2ca2e49b1936626c4015466d8746307411a46678cce19b259ec4cb01022902578c4a706a129863a387b89333315ca1b8c5b18ba2f2c608854b119620d41c38a61114e1f2462c85750a6e163c3dd8af118b6043c69b899916ae537c59e4bf18e5e35225e5cc2b17e22f2a615d32515e12fc65308c57297631643418af129661efc3b88c2b0f3e232442d8c3d17e2130c6284c3d987a46dc4cc80b3098e0ff46284c2b86fa0e0c8258c2a933346dc2698817017202fc07d810113312fc63df9131232212a42678c5914c20aa4578810f23d220c469b904329be0df45f88b3d067a0f4269bc37517e131b6141908c97bb06ec69b4bd197a231b43428bdc97a31a0c5e84e47a4ee45bc9b984fc893314e479640a380ca145c2b48499014515f62be8e469f83005400e853f0a7602127ccc045030d3dfe6c28e8f03a63faa7bccf0104a23722739c33713cd385e70b8e7305d23de2737c63303e539867308f7f1cde0bdc7cc4e619cc239fc1758fc0849b3c341268db4a553383c14651f1a3e239fc73181d51a6147c68f88d75039235828f8c1cf23e13df61eb83d9093e0d4270ec56b1ef9384e38b85f90e35383e34f835125e90e3e5728ab9071e2c1a701c2491d5d380625a83dd08bd2e4e7098b931bf937b66f68e011c060ba47924e0185ea0b747004ded9cae4aa46f64df5a89a37d417b82f91bf937d670e83011cfd2dfe6fa8b7f1c1d37d616e82df1be94bde3a394f8a5d3065c97152d5a50647bc08452cf81724142964cb9d256f16b42df873e8dcb226c37250fd86c243f41b352a78e8e1eca942c5a50b5e497293ac5630f5a129a72fd275039e075472f52759e6e072c73b526d816a228a931c5370b1d497e169946b0e525172796c10f024d258e19b89629cc30b741708eac96cf2d9c5974e55a4be395479682dd1cc1395617b82e11ca9497e79e8e5705d63c928a2c53b0e8e1f148a24299867a0a641e851cd82360e7c8e652578a32419c842478f8cb61f0c3c74aef8502016424b8aeea4931af497451738d7a45ca577c0a101912ad65778389156948fe24b84d2a45717340e9903a840719041298202a43b31241ee8c6ea33b318c3df8c60a2cb512c3b150bf97aa1f0c5eb509d916a0492799c5310a5138fe03090be9b3f0d4435992570d5d356611f8c0a9a2f1dec3be8d5924b9331e44b93a11739329e6c18d850f0e35fa5e0cfcf17823e32620c16b02da0a3260ec77b0efa345c92e4bc1869a3c425d7d3c912f92e4e73f82df1cdd1f362f885cd0f9924ae9ff892a89db13b469c4b8ba7ee19d227bc53109ed2e1e1eb835121921a6c25344f789ee1cf43b14b838036004c09493ad024913de2ee85db09ed2dfe17a8e6896f3004c0434b77853a0aa45e04b758c2a329c3454b71832e38fa5b4c5db0ed52d9e59a82bf16712a862f4904089db13b476b49e38ed22e5444b492ba12e)) (q (ReplayFast.packedGroup 6 0xe3c5eb4449943a28fc1c7c18d0a962d22161c1370bee043c58a91cf23ae537c7d4906d063a3f6419b82c2864f05dc0ac880d02b205dc33c81370892183c1c785f7021e2c5429f880129be0404193460f826e0e640618209209a43f21c7c2bb27aa3d3a0bbc15902ee0e3a2fbd2771f51015e2fb805703250b0e60993d7181905de161920f02ee3d3c5798b0705462a44582856f0c1e22e456d839325f9183e39791ce858705dc7a7829d157105de0bb920f160e0abc548860f052e2b6c5f0833b07a220c458e854b160905de30789db05860ebca1d82c3075e2ae41598e650d36308c0658edf1bb609440bb438f871e3d3c1548b02871f19e45828bb3046e3fc2161cfcf1572411c1c282c315b50c9e26c879b1fc63f64491921d18bd05de1108f1082b305641c7813102ee4794a30857523de42d428a852d098e053c8219077008646246c2944504e2036c7a74177871e0c9c9928327048205dc1c781590d2e3d3c4cf8fcf0f42376c34b80d51e9d1e8614180c3051209f476f8ff51e2219042f982a301c2036c4028fe31b0a21c4268840b085610d47ec8feb0b964b1a34bc69704e2267c7e74697855e46dc27fcd3d1f510c9e0bb8159071e0c9c7a788890d2e13fc07080db1fc6361402c803b24b213148c4432782b205dc48787a1064e1a5c27f8a63149a29fc3bc8879185e489a43cc0b310f2228c5354c2f898a3f8c06e8d85185e281a451cb0f0a0a228a617c2b1185b00ec9bf44ff99d633bc27f490f871e05dc444d18f0d2d0c9e34b8ceb19de13fc50e417782b21aec1c7817702364f1c1d18ba921e208d43a98fcf0d36243c3bd9407218a0c9c7f1910f0dde3d3c9ae829d153205fc11f4327864e0e0461684af185d0c9e5e684af27b105de1c7815912f60e3c0ac9349227605dc19384d11fc621e606e94891b090c9e89d8327143a21e41588a0690f328fc657913513e10c9e205817722761e5c6759153021e14f443c888929be32bca728327260522263d7888924b121e635d8bcd179e12bc7f1910f0e0e1c347fa8ff11fd6171c31e85ef0d16225443f861282ef44ec34d80b9017e05dc43c9227940e0ac484ec08b13e252e46c248798262454c0878b1523b23f64610887929ca05aca3381b103c616cc84e4c21979a2f241ee8bd282ef05dc4a688d9143a043c610513b9bb646dc83b9457143a1494293913b23e71a6c93a87b0a27702d453541778d3602fc0bb856321ce1ec4a7287510361308609d80bf02ee22d42a8924697ff520c7f545958a6a16520acc8a702b10c9e328947282b311241c7832702b2317c6198c7907063f3c5ff839f129e3d3c15d8c211fc612dc2e98c4898430564619832718f20e0c7e78bff073e253c7a782bb0ba613625ffc697018646dc53d415997fe521c0ac8fe312462ffc4a78f4f0ba60aea491c92329cd2ffe19381591fc61a5c06180d71bb5248e25a8e2682b30c9c09884d91246030c8db948728f205624cfd36917fe30da0acc15902aa0df4293899f23e634f25ffc37f1841267e5268a3f14fe23048964923864e04c434b811b1246055450e92451fea1a0c53f4923864e1a5c26c922705764d2234bc3a90f423f3a193c1310d2e0c9c6198bd507023f3c1d1881b1f520cdc5ff4327933e0c9c4918fe2864f1d1c26c8ceb28f244ec4cf81310d2e28741939457248a05ea193c15309b20ffc0988ddb02aa49d41938edf049209447a788791e21267e675810f232e04ec4cf853f0e8e44ec26c84b91fc5267e4ce899f291a539a224c4d51fc611249cbcc5f095e319a224c4d51fc612e4a78438f88920e3a6b2c9d300e6271a224d4bb08925044307cceb19de276c27fc53f0e9642c43fd91270c1e18c427f44499aca4f1ca15877b089135964ed8af315ca2ae41c08fcf1aca1a6c6a885630ace05dc58a91d9272e2bb2a5cc07314b14e5e9cb8afa9acb2ae457b80cb016a376a224cac915ca2b6c1698d64871f53041c791ef160a2ecc5cd8ff0871f53046758cef23de2c1c5828ae516062bcca5c8679071e1dc44ac8bb3070622cc57b8ff11f9e2c749c483ab0f3e15fc089867f0e8214fc858913b0a5243e42248aed0c920aac0cc84b5051e12547f14b9b8a7e30f233cc67917363fc2615c74728f230aaa78c4d518a612cc7f154e789b230fc25d8fe2a9c727544ec83dd13a553861ee8afea9bb15bc3c954d585462d32a63cb0b07062b9aa60c8a713b552e6582923b15e542de87390b6a9573ea474794cb039e254c6c24bb39606196c5794b9b8c1a2ecc32d8b9a871f0eb41c78fcea94b00ec9b354a1837e392a8e0c39123813e1e74482dd1f0d524e1278ef4a9231ccc70e4c5b8d02316a108d071042145de262917726d92c3e34384af016a2c3aa45cacf07122aba823d047160d51be6a98f45081e3d0a64ec03100ea3274915546d8c82014c2f9825328d3064c27d868aa8cf4b2c0d58caf0ea205542b387b0a8bf06e464c545987120e0c5594bdb85520a745ed421184220d9aa26c07313ed424e2569092a2271af48894a9f808e2a7a4acc56f12b12d763e28b5ca6bf17cca604195837206521c6c779071904d62ae8134a4cf3df493352498b8e4922827c6c7209d30962a78c24a673071ca34436b8efe0daa915c031245541be019906e9807011c6014691898a1a4224dc5570935431634a868f0d36) (ReplayFast.packedGroup 6 0x1bd413a81651fc603746c2819183de0aea0b2c2750bf21bd46758cef292a11d424b882906a2535c35985a720ce0544869408f84d2193c0974049806e001c37a815904de079405782b6806f001c0ac8ff5006e012427f8d85011e3fac0b28edf038e17bc6c2845308ee11ec7f18fd929061b1c2e59209104505960038037009207740c1408f800e00dc5058049806e3fd40ac8e8f00923fac0478edf08ee11ec04a8fe31fb22104363840d110646c204ac5cd08a611dc23d8fe31fb200e4161408f9fea01247f585ef1d1e173401b800702b2114c0478f1108ee11ec7f18fd90d8e00e420683df107221044378883209e185c6ed81911efd023e04a803680933a3c02480371fea001c0ac84530e0217640b28edf011e539423b847b08fa3f8c7ec81931b0a53ac0f79155056e532c5df8ddb0906164c5a141938bae00e40dc8053081e519495f41658bb21c046758cef223e07942ff8ddb08ee3f8c0698d8529d632e4909811321c502560038263245d023e00380370e0201243248d94809300dc11b8006806f3fd47f8863d000e056422980951fd617bc35e9249110e222c39b886f211e05940c98d8503d200fc10b8edf006e3c44a7290fb04061a346ed808f090201644b39258806f07a4551821f0bd217ac7fb8fd9006e01247144217807e07a46758cef0f9e017478890fb1bb62d84136937f010e4b84089853d032d064e0b28ff502b2114c924888b211e21fc443909b000e33ac67788231fb2064c76f81c726720b1c9618fe30482539412e8ddb08ca11bc10f8fcf06ba085a0c9c00703ba08bc81c41659fea05642299249111640a444387372136001c747922b1b0a059478890fb1bb6064476f81bb0e3d064613681e300b24964a07934082cb05642299249111640a4747922b1b0a21fc443909b0d7a05b40b28edf037646c456e92c302c2102c01a8ddb1fb2026c714805907aa22d48c641659d1e48ac6c2800703c6098c0c8812f8442485a04ac0950476001a04acff11fea001c0ac80951b0a07bc74785d10c7a114c0978f1102ca3b7c2f981931bb6532c2d041938ba201649a09193081610c47f18fd9293200e441e83de82cb447c8cf8ddb1fc643ec6229498825f07bc6758cef0442026c183857b025e098ca6540959d1e17447fa8007012a3c440b28edf29ca014c0dc85f3229a064a0b2d11f1bb643ec40590290bee247a04ac5d1000e05642298ceb19de088404a8edf03724ac43f787f921361f647d492d12586526488482411bb63f8c7e78219042e11d41ae4095800e08840f285f7060d001e003890e812711f423690dd06ba19240b6922f013600ec23d85d901260a4c02c90cd21ea431c3c085fd1b2a112c3119496812717640b6922f00ba32e402b803b21ba43342ad4007861a001a02bc1e72945001e04a8fe31fe20c547f585c71e9e1b54003816502b2114c02b80931dbe07042f880d90492376c8608f1081273fc47a781df050e180c6ed92e304f6024c78840579fe23fd431e8095062a3f8c7a78feb0daa0594003815908a6015c924888710de0a1476f81c126be12c48b9428580b23fd401f845307c5025618a800702ca05647f88feb08a6105c23a85c71e9e1b5422982851dbe07042f882491e22089494a827f01290a1601f816919d633bc02e81df190a0a1c30180870106044c97184cb097a108c5dc828506a241d47e788a9219a531a20bcff11fd63d3c7fa84171dbe07042f785c70daa063c9244417807e3fc47a7805d07c7077c043840b165e45ca18ac007172a0592189c059010d092631f8243244a2012003cf4f000e228a0c7c83f1115024e31f8c551355015e4918fe2800f3fc47a78e8f0ba205940ac845308e63f6401c80071fd61b540e68add0ff21f644389186800f3a3c01c8ff11e9e17446748ced0c16467c76f81b515ba2f8c2be87ef0ff214ac84d87370fb2526c7fa818f1e22090c9758057000e024c7d4418f895201b46748ced01362bbc6ed824900aa516c02b818f0bea105c422886b062a0c4c7e786b71f1905960b282b50f410c3e1428d9e861b11dc0ac41659b0a3d3c34b8ff10f4236147a7815908a611cc7ec85cf17c225c47f586d503b2520c2cb8822812b4bf47a740938c7e173c3f787f70ff2426c39b88410fb2063c975816507c61994187830d012602542b687730a991e866c281590f423d3c23b86968f433d3c6c2869702b2114c7a78ff11d1e17446c2803103962b743fc87d929363fd45f087a11d1e3d3c6c281cb060e2e840f84be1815e0562000c5cd0be246c443d887d21361fc40c9800120752f0e37f8c0e97671fe4438860e965f075c7d4492381b2376a487cf4f114703847f1489988ae2f8a444c8991fb121e612185f10c2e21c44024857a4fa136227dd1a509f64d7a3d0c0d11bb51a5e06f8fe28cf3011c9be460f8d7a4b122fbc1cf1f5113fe2f2823110ad0e3e0dd83278b3a1fbc0b042c3881a0f7a0f5c5e323350566453815882ef07a40f58bfe82b305dc0ac880d064e05dc0ac82c30732454c1c784fe8893102c268438f855e3d3c1cc92fc85870c9c0bb8159026e363c161935d0892454c8db8b1506fa32bc597831d07a23b7c418883326b24f4458e8865071e307c60c856f0e6617221c7c54b071d11269ae8ceb19de427469e853b273a3b7c9ac8bc307a220c458e8448871f))) (q (q (ReplayFast.packedGroup 6 0xb0e1d08f7a84531444289860923fd056629885791c8d025611480950002001c389815905860114881831523de19cc3a392b2862b020c9bf92f104320a8c59342c38e26302c0bf8765058619cc29b928316ae1daa161c76523861d1c3bd8cd6845302545ca8000837f021c045853f27d9061e2728764812b025400080070452061c0df8d7d038234e20dfc1d9037e3b5a0c3c007000202540c38229845205641e5829d1ad63e8c7638fa1056f171c0298858850b1cdc38f4229808a440c0ac83cb1ad63e947d18ec71e0251b431e824b0be620143df84fb0fb2197c33185cf095e3e748458f9e812b02541148000830f01140c342479afe1e1c6c14229808a061c0eac2291afa07547d0422983b2075c6b541878366061a04ac001000e056404a82290e26091c126c0db13c9091e1df83cb053a3e6c1418b26845302547cc4165826e41ca04ac095079635ac06f8f9e812b0784389804502ca02c404b809d012a30720b2c1e1008a05a40538165079635ac0688dc88433093412382451bad0596389806300920a0c06480c5222e38fc62e84e30b0651e4835876a80930f2c1df8f9a8003012472c800102ca3ae40db8f3082cb012410c8e59000205947a381d11e6108660248d53000e01246ac8e59000206e475c81d31e8e06cca5180cc837b22d48e440498002012410c82291c8206f473842298092086400081651d0e075c7384219800207240da8ec7000207240e68fa102cb01740038001036635648cf8cb90bfe1c5c97182771ef600ec04191ef0ce5036668480d91af5058e0b18d2503b23a1a0b1c1cd039635f2024c16302ca0124692416582c600040e589e482c7000401b80070366356404d827902c6536c03181ad023616bc10e8395106d00de49e81cb036a34e2000c30d000e00dc6a98c0b00021c5c7a280af1e923d2c35f863d1cb208646df8d171d7205947a3929b03ce3d0c22b8b4082cb3d247a586bf0ba217bc1dd8f4302ca21f4114860f1e9a102ca3d41659e923d2c35f85d10fe221cc56e8165006a41b4702421980761afc2e883df1e864a6c15b8f470816444c307878710fa3d343f8906d15ba00d47024001800e00dc1868d5300763d247a586bf0c7a396418a82851b7e0b0c3898f470432017475c825f22fa000424083e38816134a10cc5d112ca08647a1840b17660582161cc03233e3d0c1618eb8862b174422984730cc23b0c7a14285806e0c346a9805900763d247a58e590ba225947a181610ff221c418a8285081610d43078f46862b0c3401b83151aa50ade01d82b687bf115c44c840b231247bc62f43d381c23f721ddc40d11310c5602c87130c66464a186c3cf000d0c2e2f785f31dad0b6606a8dd485874b0c87b8160856f1e6c8c4428580b2086643080848407080c7a241e9815e302a01bc007006e036c2298e591e923d2c31e86bf0ba24abc48f418f88160fca0b1c27927d500de003803701b639647a48f4b1e8e25242e88b81123e1e1c3fc8f4d10e2183c205841128f63d0a01bc007006e058c029818f1e8a39647a48f4b0d82247c5c087f70f0e21043ee8f4d20de3d0c5fe906d081600be0178e04831f063c8d287fd0fe2037c742891f1fb9058e00380370e2e35640b18e591e9207a475c421788ae3d0a0f4cf4b1e8a1b0404d891f17021fdc3c388411e9a41bc2ed8f43008e429c45581e90407034c6df41e984f24484a23867282c700dc0b1819381be03446e8418f81be3f7a0b1c007006e1c5c6ac816301be3b520b1c09b04f24484a2394610ce500de003803701b63d2c2f98f490d7e18f46018f4307a639642e880310316058c6ac8bbd1702385479887ef0fea1e1c18283090616168c3f68f4d1e4e1c74918835b1c0a0b6417a80f581ca03d20c2c5f322f64b4201bc03701b603360678dbe812b51e48f24037806e03340038d59013609e489094470129056636c86cd1fd9025600388a70ce500de003863302b200dc75c80d11b6100de0038d59006e09dc04a417782c23f5204ac09501a23cc41dd8f40812b36fc1df8dcc806f025435d8037000d05967a48f4b1e9a18f43c3865e806f356406785ff035a019c9738c95192636fc6ea8037077e1e1c6e68dd921ca0ca43af932082b33564a5180cd81b63ae204ace59009303446d540379bae2e046ea4007800e00dc024809509fe08c42f28d85213e3fac06681b3038e061476f800f17f103360038049012a056427f8d8508a611ec11d81831fb23fac0ee81770b96208c76f88410be225ca04ac037000e52ac0248037000e05640b28d85031e3c444a98edf1d1e08dc0c98ddb180e3fac2f8809528c603320c9c2370de2227a0b2c16501ba3f8a0c7c049006e001c134922e82cb0c34024c037000e05647f880491fd60594747822f031e478c6c2418f82ca3a3c1178453031e3b7c0c981e91fc5064e0478f1108a611cc7ec90ad04a2064c6ed41e9a67221f441d88231111064e13a86fb0571063e13781dd050e376c06993fb056d05960478f110c7e114c0b28d8512a63b7c0dd89531dbe17c40478f110c7e171c2d08ddb04ea016492c84971fc61b4c0c7866082cb171c229922b0fee1fe442087d9104619847ec86d308e63f8a024c037000e05640248edf1fe208eca55823b1d1e023c78885f90dea05946ed859d0fde247c0b08d851fb207bc218930882cb) (ReplayFast.packedGroup 6 0x16942d8811b0b0e00ac27181970a622e5a1dfc16b1a0216148788753022e4c4c29e89da865b0cb40b58d010b0a0efc9e18753022e49d42889312877f081c0d5875123e50cb668085851ef61edc289939c862b466c26883f1153e16b42bc89db18ba04c407f814e861b4d04262948886133b5c72081d11d8d097665790f10f21095e12e82571d5d097e7e38ed1038e35da10dc63d0cbe22142e88e86835b001c184802e82b3129c71584d081a70f74a02404f809e3fb474481591e1619043868fdd0d7606b415682af25f2034c76c821b1baa085c68b421b84822efc1388d7f1f9206e40298799077d034e157870d1fba447c6ea863101a64cfc6bf41ad84361c347ee82b1035a3b641298b25042f06dc7d141ada23e17fc9718dd501a635fa0acc04f26fa00ec6bf870d1fba097c13380d31ba9013e174821b0612013c15880ab014e470c386919d0c3e18c45fe85a3065a3df40b58b6125ce4b8c0d6874b022e01a410b8cdf0a521d7c0ac43098442302a12fc221043718cc159404f8c62013a0cac25f1db63abc12c8db0809f1c345fe804f003a05bc0b5801502da51f415682b1010e2674332830d08ae3a0c7eb8f9d1af23e0c2e885f306120652027c70d1efa53245fe870d1efa013c31982e904361d7c3ac831484bf097c49482531bad0c567be82b3233a02ac0538315065b0c3433284571d063f5c7828f9d04a606dc592430d9fbe3c1c7cf8ed516a60c3218ac5590abe4b9c08b931285d30ab4605421b8e1a3df4027861f0c5241c43198bfd05d2086a12fcf0d04be36d2174d19d05d2022c9a091b713660eb45588fc285d30ba422b8e831fae3c146bc81b9061b094c59242e99fbe3c1c6bd8e851fc2094c0dc87871651086e3868f7d009e187c3198bfd233a19945b092e302b2085e22b8dcf01a635e20accfdf07863c1c6e88e851fc23e7c12c8787039e2ca2027c65110ee1e04314941a805f229c000c04f005e001c000830d02b23d1c33986ad0e8e3d2436894f909ae3d140bfcc490962319a0acc04f005e001c000830d042e1c742fc85df0ce61ab43518d9f051236fc7cc863703da354c26b80d31e89013e017800700020c3410b821b0bee1a7c38d8217009e13442cb8186805f00bc0038001061a085c339874702b20ba47a48045140614ec07b817e85d305640038001061a3e6410b42c58d4247b47c489b682b3001c000830d042e00bc3398f4902b21d1c0f494f902ff1fac18a4159808a07a41ef402f8436001c000830d02b2085c022802f0bfa03dc949402f842e056434d8351005d056610b871b1e9205fc0f4804502b21534262857c82b3467484b81591e864254a028f4d07ba1e1c625417f88fa085c017c71d005e013e05784e4805f06cc23a8f491e8e171c38d86bb197632f4174853b098a00bc16290cb24b2126c2ad8961026202342a9817f24ad00be35d81b31e8e102c30d88830fba174c30181df0362354c8e78731009e41b401742e983663d247a385c70e361aec42b8dbf058a077c19642c59b7e3ae469f87ce84370c3400080070796085e10b8673042e3564162827b1d720a046df805504fe09047a48e590ba2026c327871d178a1aa4356821b1b3e02bc26a8f450dae30ec174862d1e8d085e6ac82c504f63ae41408dbf00aa09047a48e590ba21c7435d82e9042e3d1a174d28d10b1085e34f83510d3a1a64140827f0136193c31486f30c62170c8428f45042e15ec05682e9015e086a174cdbf013632ec65e8137041241c41b28725059e3d343c38bef02ba1dd47a1931715fe139c7028109019e14fc9f68d52842f46745fe8216858b1adc17482c5166e412a1efc63723160c5626c8f431e8a115c9f842c585d235647a48661058a17e43018f471d721b449468b4685d3356494a80af0d6e396465d8cbd062a1a6c59b8bc5014a1e841ae8f27029638141748ac8862b356494a80af01561adc7a48e590ba246741f9871b048a0c52196c0cf1aa50c567a386bb1e621d940e883151d7217c430a887d0fe205849158f431aa610aca3d43158c060a1c96592e3062a42c41968d53098a3592122c2450ba60f7a1f9c6290de618c47a283f3042d208e0dc8d528fb303746a947cf80aa21623d0cd5906b61ada38ec16902da356235bcd590c9e4fca1fbc73b07ed1a5e34b81b503823a1a34bce41039a3b5a332ced508ae3b4a331cf0704863b52330cd59058a17e430181f28c4737c43b244e589ca473a2fed3732289153629d854d009a14eca40803f0a9917de84a87648beb12dc90545a399c6337422b8cda8b2f1a7c1a8869302d205fc2c9d085164515f635c85a72151156e865925902624e048a191b88917161c245454da6e63aea27fd16120ed11f64df87bf137511d6112929488df4b6466c446d8e560b4a0aed16102b9119623190a6848b025485883de8327064c6da82431b61064e1228e0281b3064c06c43df83e6180ca3843158c9e180c9fe4095a94a07ea000c007000202541ef88a7062a3d22225c03f19890c567a586bf0ce6470c2a9877b136e0c544958f4d0f0e31da18ac77b0efa05a48de8314882f045c19843df80021c4c1e5c6331f310efe2f9946881ef01140579088812b025400080f7077d06863bf877d208249740d0819d074d0efe057818681ef177c05780f68743470c18ac7470ef61dac3b285312851)) (q (ReplayFast.packedGroup 6 0xbdc51743cd8c6e001c61d83cc82ff000401781670576189c317846f000e19cc3a3863717fa26d49f8817f058a0fdc23ad3e70bea31220b2c75f0e4a105c0b283a702624584245849d02a905fe0bf83cd879a3e7a237c02f000e19cc7be846f08e911f617b8fe088cb12ec713416782ce00bc00084d909aa0ffc00386730d5a05ec8e1827124e90ba61748d0b1d8d0ba617481b9277e39c2174cd25036e35aa0b3c001000e059c1558c0a82cf0004003802f0482059c339834d27e22d1c0ac933700760af405384af27b20ba21a6c34d1fba1b447ed434d8dae1b747f242e9805e001c339874700023df4237817b168e09c4174815882cf0004003802f08ca059c33993dd08fa09cc35683510c5a434c0b789b527e212e47ee8f071f8a3e1432d834d131d11f601780070ce63df4237862d0c4a11d64da925a88df11bc7ef86bf1fb911be36586d71fd9119604782210136099433987b520aa50820b3c02f000e119433981670d5a30ec7ee8fdb266e1b445a34167805e001c0b3800088cb00bc003800117fa19cc9ee816704ea428c35685a90bb630ec7f08e851daa3f747838fd11ba200e4a4e830105d638849d08f8482cf1e5c12091c302f6158c13884a318763b547ef8fdd1e0e374435f85f30c82059c87d43f382f6096a1efd003148100be00381e9005d0c566a383151b010c262c389da809f0c240278fa1036e3a1a196c06324b101160228fd3082635e2022c40d081e35f2017c045005e08bc272832c877f3de4763432d808a1ce401741ad896e2cea022c007005e06b4022424f9ba606ec6d541ad835a0ac460541ad835a1a74127828725962ea4548824f12a61bd4123424f835a1bd4127832d0e8e1d8c29f89f0865b1bd40ac8747228a1d8c29f808a849f1bec0d6862b0d361a7437a824f29120cb43a392b313e10cb6047832c85d34acc174432d865a3a1406b8daa865b0acc053803b05d246dc55c94e903763b5406b8db085d3020c4ed801d09fd093e0d686f502b21d1c34e86fb0c561a6c2c2808f056602ac053824f29ae4964065947500c2019439a905d09364dec174915313e10ba60ac874707460ba45b38e6685d327c429f848b19c6337467083bb19b5093e0ac8b25049e0cb43d689f1216214fc5b1813725de0da48d68725207a049a0d6c6f504b606b44a98246835b023c37a82e90eca096c0ac803b07be4ebc9bf83bf026206b21efc3cb29d2013c12dcb490f7e2d2a12ac5cd02ea252c3fc84b717f5093e12a8db1049e36d212ac25b04aa3aba16fc3c31cce0b7c6f943c385ba0bd470643bfa6824cd4a44432d9b9a3b441288f0284bb393472082511b55013e0278308827f065404b813e848f091c7438d2503b639c2123c247039e07446be42479f42074c6b5421b9fce3c2412c8dd283bb033c06b8004835b2c549bd404f838a06ec7384045809e0114017822f0162025ca3f937d000e06b439c81dd055e081e0ca83ca835b00bc11d822f02d206b415981dd0e8e470c3b290030c122a820d6c02f045e0114157908882b30564276404f800e00bc174804e83530b0c1359285035d056625881bb038e349209fcc150161013e003804f181502fe62587bf1899013e0d68007005e013c38886bb056202fc7f68fe51d123c2c2f781591afe0c346ea813f04b23b640dd8b2482b317340e99251245502fe055802f056206b4003804f0e221aec05f813f032a2c941e58797238605ec3a3815916461344043805f24e905660ca8d35096218f418585c70d162254449887f10e61f54309821b0816091c8ab84750822351c87d8d08827f029c05582b1027e4b848589212827f2bc409f817b1cca0cb426883c30a7644ac1d3413f84ba097c1df81590a760f7c85891b7040e06ac0d483af087e16c43a48ebb00ce4dec5c490d7027e11ba1efc16b15e213fc4ed415989a2160ca5c90b10a7e1e6c103939d0aba05621dfc25d02d62bc41df84c50a7613fc5478c9519264e7485889f0878714ec0b5858722c244ac10381ab035210fc2d2874908c90efe268858313e242c429f82072779097e6a38d8104b2342212ecaf107961614680832d09a214ec1df939c817f029c05582b1009e1c4435d830d017e1e5c2c28d01238605ec3a3825d1c7e097c1e184c50a76151a1e1c4d10902125424d8b8907e214fc4f88d35096211d431e830b0b8e1a2444a887f0c2610446a3831584a634e212fc8d9164a34d4258863d0616171c345889510fe184c20584d1062a125423a849b184102fe027871105620c3405380ab0d7611f41e1825f1c7e02fc20584c50a76496406580650b0e04c421f83df1a6a0c2c1f983a90962171c309887d10e6086c123906d26f615e49ed44b19d0e35f40dc8ed6848f1e1c1238e8d03a63fa21f9c53b21621d2c612852887bf46745a487870cba27c458a937b048e3fa476e8f0f17ea3fca05fc3cb1c7e11f48ce84d10b06125418a83df08ea12c41d780bf07e614fc94b8127116a034c4ca43f388ea11f48ce83f31896034c9888f91061206344c244b1a33a42c43a5849b07e6034c625449b89ba3cca23acfd31af2071c76943f38f7e29fa1efce3f08fa27c4858853f024e0ebc07d80bf124a00aa1e5ccb117ad097e12b8b2504be34d43cc8bd884af0f2c12b8edb049e3c321e5cf031f96094c76843c382d64234657879100c6) (q (ReplayFast.packedGroup 6 0x1540b58001019a077c0ca900303260c3c578871908ee0eec293908528ee134483b94df13b50eee8e98b2301290c3e3b2819b02d61bbc0978ecd23a62c8c281419380aa00040ce816b03262bc41148672832706540c942bd8dde03620dec0010ce606f406c42b38566015415e805d027f00ec09f42bd8566000437f870101b10ace00080550bfe17640b582b315e2496c33942b38bb2064e321819284ab095402a4193832619ca14dcfd71b9e09647824229832a496a0c9c60302d61ab418740938a22148c94f40558126015415e869b0d3a064ca4480010dde1bac1dd86f101a60acc9178b250452168a0c9c05500020af437586f101a60acc049869d245e064c5928001057a015437880d305350eee37586f10af50af600080550c860af40c4c23703110af600080550c860af40578188857b000404981bd0bbe0af402a86430cea30f49f885e3115a0eea2efc00100aa190c87c80af180d0b161df86a70589174617a8f9e8b47198c7a2459781de0b422bec4771785056e0ad89da8af70ad40fa43159fb635ec2088fd0857b0af437186dd1e8d0af67a286df1fb5024e049867285371bac0f9425d8116450429d805f0871024e00082b50125089e298873b0ec5024e00080550de21bac0f98092825f0f5c1ec93ca8127015400086eb0de20af202ac093000201543a3944321b9024e0008055012604bc8194093844e024c0f98093044e0acc097825c844f01540008223025e19240c4c1950ced04be04981890e320154000812f044e179432484770cf506260008055025e089c2f2829b055e0624590429b8002015494c812f8126000414d812f08ee1c62127c019244104be00080550c9204bc049824e85370154000822b05350c3600982d08537015414d8093062a0c340fa431581260a6c15ec2b304b504be157812e8537000402a86490446065433d424f84b6015400090a10afa093a049c055012619cc00086332531024e339829b0002015415e822b00021c0465086490bb219ec30f910d0e021bfc7be8092861b026c848429b853607c4186829b006e0972186c29b006e0af6319825a853700042ec80550c921c041118676827f18cc318808681a70ad4000409f893e37ec20291fe80ab000415a813f23861dec000864501a6027c02a82bd077e0a6c23b8f7d237a07ca14dc747187a2e6c980853b247a244212bc143114908a607087d8840f036c002413f8ce6034e04f8e6f00a9027e069809f000208dc8e181950c8a19da069c673013f00043838f7d0e0201541148207012e0004383870100aa0abc15883cb04ae027c06981f720064daca4440d388de4674058813f008e00ec2bc9037062a02fc06984131fa5081e00087071efa1c0402a82af040e08a63a381f7032a1dac7e08228837b11dc61541958bc252a2054c0a9037901560ca81e900aa065415e80970002328401b82b30bb200ec14d91931efa4d049bf8437077e19cc8c1802b021a17ec92d42bd83260a3c85f429b80b24bc40c990be832b01540ca829b164a096c0c98597057a11bc18680db06290a6e000805505661bfc7be81950af60a6c2cbceb91dea094c7a5457b87962534a5b419580aa0654146825b079b0e9454842bda6061dec25487191efa24943ff419580aa000415986ff032a3d1432a8ed485671a5c75c928d1e8d065602a8037051e4d042548b10806f0f3401b8eb880ab000402a8167846e0aca02ac19500aa09c40b3419580aa09c41f982ad00021c045df815880ab065402a90bf164a000438387010af64cdc15e8483049f093c6d842bd80021c1c1e58bcf1a6e128a02ac055000208dc15e4055832a000438080551b6236d46eb8dab1ba617cc32085cd0376165c3cb825a8b2f1aec5ba405580021c1c38086bb032a15f42cb8edb1fce015474545978d7606542cb84831686485486a81ad835a2cfa2cbced51d0a3f6c02ac0550f9915f600087010e0e035c99b457b9db63f9c0dd8e8a869b0d3497342198432365a101c5ff0c0a38f4983809483ab07547a38f3103b6354a0b1c1631cb2354c0e98f4681b303641018d528ab7078421a803f26c50d362ff92df00d20d321efc3df13651536a7780be89db42c471e81b089cb1c6c5778712849b171c99c863f22e103364ff824d0199135e20584d8896303747ee449d80b622ba0c9c1931a7d11d601f937287bf1d643af9133037d0f3601b88231cb1097612e8b46877f0f344da41e983d22d1a1a6c06721c5097643a8b4a83d31f0c5a4418784aa0aea0bfc76b0a76022a017cfe50d7e3f9a000c00703d200bc000822f0476061a0b2c6c50da23fb2017c165005e001c000825d28f20954a19817e84bb059412e8001005e0aec0f280070eca078c1ef947b069a19cc9f887470ed60eee298847484bb001c017816500020956137826b02cf05ec3394165805e001c00081670576059426c863728f205fe8e2867282cb001c01781650ce61d1ca7c8001000e00bc0b2834d02ce0ae4110867327e22f543a380ab057606cc3b292b30ed607dc0bf947b0a620214a74825d077e095417a91471c3e38941dd8e2088df3b5478382531fbd05fe959918903ed0596003817f02ca0f363e189b882cb000401781670576189c317846f000e19cc15c80a7015608841e686a102fe1d1c31b8f8909c216f4869816528ba11947428f9f1fc2) (ReplayFast.packedGroup 6 0xdb40c98255063a27ea12ac53723661eec504880d055207ac4fe419382ce0de40c99127139106f632d94dc8327059c1bc818b0f920db40c981bd04062a74832821981d627e2101c379139107ae2a58387225d06f640d89931392502c57e419382ce0de454d41678326059c29b91b282cf1f242ba818b0326498c254813102ce0dec29b87bb0b020db40de81eb09024e9c101874b02364c940aa8495093608641229319116622f458e886924024e2ca488a1a848b266449c8c57142d0866524865b29ba22cc58e890b1425080e9d385750f2e160409888e906da080c1c182a9043244bc2a5421985520e0c3b88a3b26322d9445988bf0c162c7441a920122be1e7c1e88a110e8219fc19e8e7311ba030c155907703f6146c292817d259e122a101ca490cb653744598b1d0a9628da0f5c57524c612a4098853704061d2c08d9325240e05541be80b3043202bc269840b055207ac11ad38b14be08a662b931884331dc40f0913114961a043cf88c910b6291c1fe8a12840708641c182290406152a114c0af147a086e4ac8a3a843328dc2a5838704070cdc46041bd8a6e1eec0de93a7144e080c512932514564c644598b1d2402283a101c54b118a219491d8a2a837b15d493184a9026214dc51381bd144a1d2c08d932502aa2ddc0598a2d03d71a044d491e91192226c459885b0dce12243058541235e1da20dec54b118a219491d80af1455064e3cb81bd0316449c1d592db0a6e2a4ca05816706f615d43dd836d032607ac4b18ad9040624e43999329274e22f45698ad510d23872101cad715b225dc49d41eb95a2264c571419383264e9c5618ac1158a152c4039318832702bc0c941bd82ce0dec0de89cc83cf275c4ac89d483c3292c4ac8a48837b062c29b85750f760db493184a9037a4e9c4e8838313aa4c644598b1d0a96480498c88bf106a273c4e582a907a22d9419e860b138e0aac8fb41bd86da275c4ac80af13a906a651689591455064e56389591589059e0c587c90a6e059c893881b281646cc565899315f9059e0c5837b0f921e5c2ba87bb0b02064c09888e91462293c1c181310a6e15d41b6816711de41fc992881b0a96264c3a1838d118e29d42a2882110124124397810b21724984841815482cf15d493184a902621dc42c0836d03520f4419b833d103627cc3a5811b264a481c0aa8a1f037a03cc0b38a7509360fe424a926d14d9059e2b68166837b08cc11c81f1063e37b20d4c57524c604c43b88581106220cc58e88650a96457c3cf893910361d0453a811b264a055424d8a1f092a06863438a6c83271f244ee418b8316064c0a484988327062c0c49127296a14e41d58a9315d22b344b18ade83171f243dd87c7030e06261bc860c830f2a142ba9263150229441b6853713be062446588351192204442d84a9030e299c1c1858105520f44528838314660cf419b89f5148641ec3a5811b144241dc34180b318b60984537818b092a3adc2944189a25a480452193251441061e29b89df0ef20e0c89893a714b629bc154897707f620c493683d114424c945218337146505fe1f3917682cf1dc432940d382923a8205fc56f117101562b78998809315d48ac858e800f001c000c055009205fc05f800104da059a05fc049017e0ac402a800102fe447c0ca90030e0e1bc4136832d26d645d433d40bf8ce61d1c2c2805502fe012488f80010ed606542869301017e470c2a98567015e4eb205fc00100aa01240bf911f0eca08dc6024049809201540bf80d3185a05ac8c1803b256a02fc08983df216102fe6168e3d27f1012602a817f01a6018c0b58049211a32bc96f85a50b6602fc0b1825b03d219b43b640bf80aa05fc069828700c6012496f83a100aa05fc069806300924b7c0ea825a8093302c000817f00aa0a0c0698183030e0a1c16183f30ce6058c31880bf0dfe19c40f5804928dd061e00080d3030601540bf828300c605ac9fc92f30b4a16cc0b18b1f04b5034e0c3805502fe018c0c4863301a6077c0d040d3831218cc06981fa808b011418a4189830e01540bf80630312079c0ef84ed0ce64bdc04a4189830e01540bf8063000206540c493b50ce649643b690f1046a1dec162418980aa05fc0c3806303c21d9433986230e8e06c43b5853115564e141d1876c830f01540bf8283077105fe0c38055032606240f1817e831301540c38193031205fe971860500ba4b7c276817e831301540c981870312077c0f3805d0343080c83483ba8313000402a8193030e06240f3805d09da19cc85f874723864bdc10c94430c8a093c10e418983be079c12241878312064c0008167030e06240c98001037a036491786ff04320c3c59241878312015400081a10de2061a0d0c001057a06f20c4c18915e2015406681e502d600040ca81a90436470c8e3856712b6068210dc0cd03520004383805503ca400c0c48193079615349178b9f04be086c208829a835301540668001032a0624578816b0ce608a42d781a88313000432180cd0de206220d4c2370ced064e02a816b0566064c1378af104aa01740f181a90ce6168c9094255856600040c98255055e060c02a826b04de091c1f9425584aa064e15980550326033402e857b2282168e02e90b10a7e418c0d74593832a164a2bdc0550566064c066867300ba1d1c9599140861f060c0b141938566)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4415086830e8631622d1c391161d0d561aa8b148b3f16c43138749297d15ee85b821c8aef1b4c7a34557973a446c44b454d97961daa010c02120e243340158365059e08422a0c07721bd143615e873d26e9140e1eb83d906a243249d844ed89da149420388a889db4144253856502b913a63a4853b2849139e7528fb9039e368224cd167094d123e1f989808913358406a8d1286ab040c1aa933120bd0c36186893e890b079c7f544639f2a0d1c78a420f8f16368a0a0c20f02825214a50445b83564b9c9ce85a50e924592227cda71b22139c68c420f828234c40da8d4282833584a428e6280430504010820e8833009400c801100421062225d0c90aed1066a0091048257223c82e812b082f006c5bc44158b6616e43588f7c87f701cc20c43f9a98a2cf48e743f7a00e0d1478e43f38eb644ca1efc6bd1ec50f0e2c38caf23224e72107c20f21f90ec6313862286af0bbc1e1411d8b8e183a035c11d00d504d62ab8134865b09b419642278e8a089a18ac1df08950af63a283f6855f01fc646429b87622dc2122c51f24ad08d63e18b6484370dd433e40a38a3a028a10ac36f16d9080e0618351239507ae3c18214800300047a741e78f7600020f0c3a322a506f603f89da83271ef40de418b9326206a0c3c56f030d01fe03f88a6831306ec6a1418787ba14ac399923509d1059e45e87e701c501562b6805481a74d44960841680ff1f1c0c382a903ce1f240c9818b030e01fc0c494b30a72059c2ba80d30f7616041b681eb0986078496d8b0d15ea2bac5709319066e43420f5c36d09a602042159297161a06a496d8af516022a2432d829a832701fc0c9418780fe1f240b38b0a80ff07ac0f380d3031246dc02c831d0262062ca5987c902ce15d42c0836d11d2061c154807e830f46dc8a984d30406030c9e483a880ff04c42ba858111d246dc02c915306fa043ca5985390f7601fc994933b030e086c99280b7239626c44d089c5055e261a10dd489236d07ae0f380d3031246dc02c915306fa0c74087818b29661f240b387bb06da27044e18c3918fa080c04094d503d5080e08784d3102e04ec45a41eb81024cec5a68c75067a434449c41e7815e0dec0c5c18b06f2059c556419382ce2b3a0c5c7c906f20624a5981670aea034c8a9810f236e0c74406859f06ae01645ed8b55291204ec5a7881713120cdc65b418982ce27840c481670aea034c3dd836d049e44c499483df0316294c51a8a6914e20aa498c8315117e291441a837f295d062e3e481670325062654281678292034c2c0857502ce14e40c5879703124ca410181e106f64e9c85281470f2e23a401d8239014e4d4c094913d27da04342cb802b0b5a16fc39f81ea83c31d2c08993c90ff6079c9db814525ca4a2c25f81e08407034c0b387c903120de40a48539274e52cc2ba9329265e45a43cb8581007651f4a3f80b1089e0bb404b9353025244f48bc85250f061e0425391bd0ed24c3407591668313052410181672966034c3e4818909a610ac94b843500fe0d443cb8539025244f43b4944f256e15d45ac42038f92059ca59818909a60de415e418983124f820f5cb991201079e02e8eb727d907862b4872b274106260a4836d0f76059c0c587c90f2e44c41bc81892966079c0f581e116aa1ad43fd83af04322d449218f5683c31dc43cb83892916078455a8ab729b21fea0f5c16706f203aa0f3c473252d07861c38a9c835305243fd418b9282059a0c3c0fb1001059e3cb80d30f760db410181670f9227740c389cd0ee214dc2ba858f095201b44e88383055207ac4e7874b031627540f39319265222cc45e89d3163a212c2bf85010a0a10541ed94e3261e0eec8b5418b8e960aa41c18537274e44c44eb89d3134a1a044bb83fb1192226c459885b0dce1214305854117e21da20b3c2030aea034c3dd836d049e14d489893290b1e108c1f9818b03c206a42ba93292262102c2c082a903d6059c10d89590e96046c99290d70489062e2ba85350b1e108c2159329226242d42c08a3114ca15bc11a8a7521de1cbc3ab88b90316435a11ac9931036046c992948920ed059e2ba816704690fce069824f0f2e42d410181878f76061a101c20307bf0de406982bd049d0eee02d805f20f9093e127801f0a05093e281824f001e007402c84fe87432ed42a542c5a2c2410a161cf551b85097e403879284ab0524092418b8236206a0b3d3251479034e06981670f8e062c18e8a348317034c0b387c7159d034e12f853723660b1405782c506f21f1c12f825502ce15d40c587bb06da034c161932914d229c453c8a530cb60c5452282a90e660dfc24743158262046c992815501660c52161c0d303161f1c12a816706da0b0c53440d3858a0de42ba825f03161f1c93184a904aa059c3dd836d01a60e841dd872f148a29a452982a9066e196c1bf936087774c5c1ed8a4514d2294c15483370cb60acc1bf940c874315d499481310b02046c992874b02aa118c92c4315a126288a187c11b26a231740aa42c582ce4612161ca790e660b0c89b878e85871ccc70e8a5c857b102c2c842b3909a219422d425f84be449ca5a853902ce2ab41bc8a9307562bac4b18ae0855f196c19b829b8e664d8212fc7c702ce278212ac1670f92095429c94b523662c2a12ac1670f92064e3e38a8282cf059c1bc818b0f92) (ReplayFast.packedGroup 6 0x16ec2d680ae85bf0d5c16f43d9937a26e43df89690b7e05a42d6816f07b239845c9873f020623aa1ecc16d02d205ac0b783d90f961ddc37e875d025e08fa05fc375017d08fe11f80ea815f02bca5d8674862305b40b7836102d6258c19b898f06ea0c421ecc16902d6249473787ca814f029c07543d794620c7456543d582221d5c9f6812c878f3c4c07543918aea01fc92343518e86168a1a7c5a524e50cfe68180ea862f005c0b6921a85c3350476781cf1c910b6e0f38fce85730de40754025804a0f14058c3c91f4500967a483c11e71005e00b8351004a251c47640258162005c478802511f21f0c47688f906a216e42de85370aea02bc5c89211287e239c46f88fd0f0a28041c888d88163005c4684029881a362a012c5b90b5619dc00b947f08fe23b200bc30705720b6c48183d5252e16f42d5873f002d007e1e381e6802f16f41a88583261600a416a8025002e02c400f8239025f05245cc401f85c2052c1a8858309be0f640a185690ede03cc2de930b00520b5415c82db025e009400b80b107aa4a5c29f801f173a08bc2cd89af067e41e48d191ef0f7623a4920837d07ae1da430585bd00520b541ea831701b60d3c7948f4305ce3d721a7c0170052009400f9305120e244c4c99332862f24347be84a9069e1f8c18b88470a0242ea1ebc741236a0c5c036834f95e202cc7be84a901c60aa448d433f85b6245a170c53f024a44f44f142db802e00a42e08203236d04be19f85bd06a2160c985802905aa0ae4012801701620f5494b85ab025e0de4920873f04e6240c1a783d707920b6c17043d787ae372406a8f3087af0b9c1c0c3c51e790d3e1a78f25078a3dda1a7c3c907823c9a097c33f05720d443568025002e02c429f858326160f641d58381025e415c2ba88e90286478415583b8825f0ae41a886ad0702160c985833f025e16f401482d50d3e0f5494b84d912d626bc1a7438186a2160c0a3814d11d10d3e0128029003e005c2cd85bd0b561cfc5ce433f8b7a0d442c1930b00520b5415c86ad0d3e009400b80b107aa4a5c2d58497051252cc4b587cb0e7e19cc7308239067e4b6c2de83510b064c2c01482d5002e009400f8b9d0b3626bc23290051f8a0b9c7c7433f844a08e41b042b985720c1e05780ea85730f5494b82b9296a2f9c5c38b13222e13644d782bb004a00a400f8017135e166c5f385bd06a2160c98582d50b561cfc72a8ac885730ae4183850308950c1e15c87bb07aa005c0129297016216f41a88583261600a416a88d90a7e137c1eb801f236e043c8a9831d016614a41be83a90e821d6c3ab8379236a20045ce806d01e6052c117859b2422406c3b783070b1e41e4254911701c60c5e00b8029004a007c3ef87e1163a18742bf89a3132e48dc4d84307853a26ec1ba8f311e4e0b861708f4c8573009400b80b10a7e0d442c183d509be0f5c00f82b9269e0cfc0438307062e2c4a19fc53f07aa009400b80b105724a5c2d586330a990c1e1a8853f07aa009400b80b105724d3c8f785b3003e160c98581b109be00a41eb859b010e0c1c18bc10f236a14a2183c01f002e021c1a883d907ae009406284a70df61bcc3ce8926857347bc1ea92970b7a0d442c1930b00520b5400b80250b56007c20a844b09b2454c18e89af0752166c1bc86730e7e426214ccab307122baa127c381157d08662bc87f31631048e29884f881d7183410c80eb06ea27ea075c219024615d403f80eb029e04c44e440eb8432272407582991532048c2c8840b049e234c183857500fe14dc83c907f222a163c15c8a09019a1a0c9068f4a860f235408c42998246010c07588d305320a7e925820328ad0a662ba93250c1a1dc4605837d13fa27ec83c8b17066e2304504421982460a7c14c8218853f18341ba8306853303ac09185910c2a142c295860d0ada1dc42ba807f18160a7c54d82990e66487c485429fa48e533c18e42998aea41e455440eb8532048c2ba860d00fe283407591ef296652ec54c8bbb053e0ae45568131236e44a4923920d16de04048ca93271e961a145d54307863a2a6a14cd43702472dac55381230532281ca208a99053a04c489491b7227e2dec3138b8518160dbc19b82bf07a220c440f8827062e0d3c0c68253060e0ff4a1d87ab067e3cea1fecc0b06f63ea214cc627170a0dfc5bd8aa7227e048e55381310c4e048c49a8937140e46dc0879129075202dc05e895e82472edc5538627170a281c5b5836f0e961fec893812301f6040429f83830ef224d449b8c0b259a4c5454c8ba513362324465885b106a0ff414c9439171d189e5538a07125a2a6414e8e5b176e04dc894837d295a2dec6058b6b066e1834311c3750fb5185608185910c26102c7504613888611cc97f450b954a2eb42ba860d0c262ec43b8807f126624c460581310b22053c021811906fa498c2548a05236e043c07580fb016631745ad850b1745184ea1b8bac8bef0a5c2fb85f88c1f107c21785288c0b040c92345fd9b4206e477645fb8d7a1b0480e43df87be3d7c7b386c11ed10f7e1ef86d30d8e3dba1efc3df1ec117e677586cf0db6409a2fbc6c90dc2407a0b8c6cd0db2409a004c1711b2643cc00445f58c4e509a1abce0b06ae0bc416d8dee8343068450f45e58a72150445a44b7826e0d9a232c465189212dc62f45df81564f121c8c65b0972)) (q (ReplayFast.packedGroup 6 0x3aa111c22301d5088611080ea841b0834075420b841603aa1bcc66901d50ac615880ea855b0ab4075431b8ce203aa15fc66f01d50aae15580ea84130824075429b831647ba07ec1e71f51004e07e8c7900262c0ca208a7a802703f463c831b00262a1c581401394f60f5c00983a310360c6c6198b030262055c15f80fd18f21d1c19b853f0316333c4a7829b0cc64f8c15d8ec086370e8c40d83d7063630cc2cb8379074e258a1bcc10f14f50c6e07e8c7906360e74581431b81d60de41d1881b06360f5c19b8c7706ea3e6a1d1cb0301fa44fc63c401381d631dc1eb837503ce0de461980fd18f21d1c3dd8585160629ec29f944122a6043c4a783a310360cdc15f866308b60aec9f18cad1d6a14a4a3582d115261d8c0098425037d198e29f836324be1dac0f78f24863703f463c80eb06fe0e146198d0317a903f61eb87970f9603f463b8375000d03f653d80fd22a62c0a07eca7b0f2e03ac3e5867306f20f5c4da8b030cc60c6c8db8c6f075203f44b6466398f20c6c40d899318ed0c6e0879325129e1d2c89390b113661fec5ca888f06360cc40f182ba85ab0e4c7dd40ada1fe0b542d485b10e8a18e418840a9815a02a20c5c18b071252d458143898a7e20048db80970046137c02c91b28317062c58589c1236e1f2c1c8810101f6080c331418b8f2e1f2c1c4818b236e0e4405b80bd0b23008c26f418b87ae24643098afd0a7252cc2ba807f07121e5c0c5837d298e0e1c09b881b029e010c08980fb0e96449c332905308462e242c846658a72210c3a583328c2701fc991929702060d54309947a831719940c58b088ccb1eec3fd8b0901e60e2e3b8837528790e263dd866515760e241c583d716121fec3b88375219e03cca1e8afc871719943cb881b15761eec1eb838b026e1f2c584807f13262c5457e438b90360f5c19b874315ce533490c836f071519963cb8663a36e008c3e583910a72040407d862f291246ca330c4af161e14149364027821e161c02c916d02aa384401388b08cbf18143b4465da93e13fa142d09b050919560f38ff08433052c9cc4017802e08622f2c0170bc90d5600b83548bbf005c2ef4021802e0082286c0170a1902ee00b80ba89db005c276462f802e49fa316c0172719034e00b80d2861f005c187417f802e05fa2c9c0170b25027e00b809e8153005c054462b802e4a02245c017091513fe00b84fe82bb005c0ae4211802e084207ec01701f9189e00b936e8c47005c3354621802e317230ec0170e59185600b86668c1b005c3364605802e42122e1c0172399091600b82448b33005c2cc45c1802e2dca2dfc01716f916f600b94f28b73005c8b045b5802e50c22d9c017280516ae00b94c88b47005ca5b459b802e530a2c8c0170ee904e600b81388aff005ca284545802e523a28cc0170c41046600b81188a1f005c8d6450b802e3e4208bc017022d140e00b92048a03005c86644f9802e47b2273c01722a1137e00b88b488ff005c3ff447d802e2c6a235c0172081112e00b905e882b005c838440d802e41ca1fec0170b8500ae00b802a8343068454143d989ce0f640e881d31ae90f668838e7e879f1eac8b34383990e3e2a1b5c07f0f950d5e44b80430aae225c5ce80ed207a1e041ab81090a4204dc8a185b70b520daa179c2f308fa3a12179c2ef05e63a721bdc33d1ce50dae44b8b9d01da042428a927108d6466c00b8897173a03b40848579004602748b084512652276a1abc0230aae225c5ce903d0f02052c1a64353881618e21a6c01716b10cd62f0917e8637398c79f82dd1e5d0c4629f8768860b492c40682d506d50b1600b82c486070b7459541e583ca0d32160c5690a1e14645b4944a84a34e5c121c4b30972314a10ad0e10405009e3a3874b0751008e0b6816b02de008c0138969082a24541b5815f131625f415f82150f76079c1df837b12f60f3c12182331d69090e4a6816d02de06344928633056249e477882511b7608f493d9488842b009c0b7816d004625a448a836b1316057c4be82bf02d6085415489b50f8a25ec77f8ec50486253210ac02702de05b40118969122a0dac4c589b902be25f41bf8773082a0f641a983d10a8a20cc43289391a9226b4397932311d5057e3a9816b02de0e8c08d8334815f1dfc9774027a86e008e1ab83fd042a0e0c0578297004e0054011801d02be233c8f787bb2792247448283370c45057e1ab83fd042a0e0c48080af815e0c7446d40af881a15d4057807f02d605bc30288dd02361d2c19840af804e00541c892d5081a110c387807f0aea18143dd80f3066e02bc225872f0eae1d74188815f0732238418188f482bf01fc18883370e860c1414b85bb02d2057c00a816b0b6a05bc00e83a905761ac497781f71cd61dbc0428423162e41f446388cb0216208441a831b07a20b8c16083751cf239dc46690ae889701fc0b4816f1739103603f816902de4b221c1c3fd124215d44ba807f02d205bc47d8605259108561fe807f02da05bc1be8361070625d44c88215130e481c490438387fa05b40b7807f06fa0d841c4838707062514484932512f10ff64de840d07f910561ba89b887fb26f41ab829712d20f644dc83750f7e1dc41e883fd10610f6619b83d8881b0e1c1c1891512fa20344c543fd963a2c5c1eccbaf11d50d5e0b6816907b201fc11f80af81d6) (ReplayFast.packedGroup 6 0x19143c24213a01e1e3480941ff804600aa096c12d1d260b9c734412d85fa0b8c7c940d381a6349469782e71a41034e0698d6905fa358a069c2e305d6360a056c359123d01de0b4816d047d017e36e87ce804f01fc18183b906fa1b4416b80fb004e008c15780190ce214e4069812d00b2017403c805f00ee050ca5a857520f20a6c12091ef0f7652cc2548581060e0b5405683ab04260da43c192f10abe2e24302867f07aa1d043ad85c5075e0ad42ef82a903fe2a3419d833d17be196c5f241ff870236f47798f251e621e340ff45df80fe00921d7c23f0eee2e7432b8b2d16622ccc1548c58860752cc01182af003214e4069812d00f22a7c36882d701f6009c338805900ba017c03b81430aea41e48f794b500fe160411b8221045e0c1c16a84d3015a0c0c24e83d511421d6c2f68604860715742af84a706d209cc96d8ccb1966328c1818cd281a71b4416b80230a72160428d852701a50b5e011857500fe053c64781110895009e01382d6855f008c36880a70896137c15742d7804614e42c091b5024a47e4069c0a70d01009e01180270aea41e4a5a807f01a604dc1d683b9057601dc03e844a81a701fc011802723de52cca5a82af014e179484083b9075e0c1c06940278a7252d40988391225246cca6880270bbd034e89382d5275e029c2ba8023224e1fec07d874b02261f9c309907923de52cc29c858109be179434080d30e62017c199855d09a6129c1e790a322fe35ba16ac7fb01f61d2c89381130fce008c2ba907900fe160405382d50bca0b5c06948098af2003c08387e2900f02ec9b8802a8fff4c8c94b835528f51fce05384fe8fcf04043fd47e3829e498422547e18176499a2e1c1310b850e6e1cd93928cdf0b7c34841eb873604dc0f5866e8fb7071c71d467988e619e23ecc7d91d6206e46a547d983a606ec69946dd8dba3b840dc8d8a8dbb074c36e47cf9d22390c0e38d268f9b079c742870f1d1d1f1e1c38a968f7b3a9472581c71a611ede8a98271236d076e0e281db1a350b7e16f8e0a8c43354c3108f308f430dd43d047b586ea0dbc61447a186de29423ccc60d0c9f193c321823e8f2f1ccc2b64793a27e276a3c8c0970da204943c5c05900551e262e385f104911e1e26e877f860e46e23bac0a700551dce09785c88e9f1d3c076876f973a1a423aac1e71fed0b9617286908ea3076c73e474f912e1a4239ac4df0a7e1502398d05309bd1cb6254825120b2119238ec01309722cfa388c53f0b79046608c83908e0336a40678d1e8ae715cc93146f3a9263d02368c03b0086049235fc117224600aa34dc4df029d1a46a5d84db89b62b2228cc0a524ca08fa082d23722c6380204fcaaf063a283a049c1050ac61f1434d8b5d093e024c04f42d584120b520bfc69109ba14bc9b687550e9e05fc28c88c28d631df4358412ba83e04aa32fc0230cbd0c0e0db8302860b0e7418242298f7a08a21fdc4bb07f5183694e823e8bf71afc2fd415f82be18321c9c03927dd0d960b586d085970e4ca00841506ca07ac16583fc82df05bc39283fc8de3070443c409f813e18aa108d40104210e061c08fa68ca71dc41ba86528dc7008c08c46dd837634ea2fccaf915790b561c98e1b05aa17e41b046d9995632a43c68c9e841f329c36c820f1b4d1b663c4878d1b491446288849e8daf142c9cd42cd998e155c1668b9c8a23144488c46d1812e018c01541358e3604d438946cd8e960c42362c4910c9904be0978b9c8d83329466682dd19a91ade5bf8e168d63161483391c28d533cdc35e8f3a8d4f0cf42e440e7850a039a351c1c91ab51a8629f8108870b0e149964697992e33d2347cea51c6e0c04818468b9ca637fc1808f228d13398c70483011ee91a1e64b83ad19e9076672f81d903a6395a340c10109be4fb42de447d80fe412a1acc2850fdd0be61ac922c85ef0bdc6fb8e9d05f239d217bc47d1c620bdc70c447d85ea0c047d8446d80461a7423e866f278e11b43d8467d83a6096a0ecc1d91cbd19ee74f9025060238ca33bc2bf25521702338c20309fd19be23e91de86d71bf41b542d7897e14fc82e82d728ba0c442d4848e8b9301fc2e48ac88c1f179ca17944b0c1d167e2d2859e8b9301fc26d456d8ada1722336c0f1005516fe08384dd0a1613fc032848a82571d4c2c28113004650ec29f85bf0f8a2e9c8e3868f13662c8c901812b264117e6164802a8bef16e40aa43df87be17dc36a85f88cd7181424d41a1834215d400941a180260684a1f8a828c43070c75c41a193ba2a040d08a4f11de004c1c88119073241fc50f880d10360e1c3df91c1119620d4a5883d683431e5c009813111de0e4408c83410cd60ea408d8155012e010c2ba807f0b0e1d2c29b8a8124c644541b8920d0cda00ac31080650342339c294466d89c651d424a848a8cd7004c1c8804311de4c9440d80a709fe080c07f8a7507ae264c54045df812e137a075c5df01d5008601080ea8a1b14340754669a48203aa20cc41901d5084610880ea8c4f189c07546238c4603aa333d2fb01d5199697a80ea8b8317040754663a7b603aa2bfc57f01d5116e96b80ea884b324407543a3993603aa118c23101d505f60be80ea845b08b4075423d847a03aa11cc23901d5089611280ea845f08bc0754233846603aa11bc23701d508ae11580ea815702ac075421f843e))) (q (q (ReplayFast.packedGroup 6 0x1b0c7b6417b8b0e16141d6414594fe1efc53e409988ce1b1200bc069044e0ae400b84f705a60ea41d581490af214c4930802321c2029c33840178a6201a48958069002e08f40a29011201a026436a82331eb1026603f8013046602620a2c2b900fe267a092c07d0379026615c8069044e005c11e802301321cf42bf81250b0e1a1a092c23d00d2089c38982b90af213740a38307014e419c09a87852285026611e80690e261c6c15c85790a62089c26e80230ec624bc28f81450131005e03480170ec9026683382450f0a0fb48a180990d89005e03f82b90a6201a41138673047a1374011873d0afe0f2c27b83a9070a4cb400b82b1045a096c0bd8125031a3b2200bc07f0e7a08f433980690e2615e4298807d09ba008c03f8149028e029c0558017048a122c4ed44f780d214c4895412580fe096c15c85790a6201f42c38c97075a33c46528125037622dc6628cb488fb2a547b886bd0daa3dca209cf450e9a3d2a207c5ad0b7619d403b43bfa00e0ecc7f143b58e4a19ba19dc6330a9a17a48e7428b814e142c3f1425d8a6e15320c0c5a90b6218e20bdc07f0d4e096a00bc51d002d01f612e807c827f0eac0bd412580d201fc34b8cf1194a19f4645407d829201a403e8125191e2fac02d813e80fb09540c0807d08ea14fc03485c902922e4c400847c83030ae403489b324be1dcc0c0807d829204940a491bb004601f4225825d26aa1dd212ec2b9029214fc19d41e9a042407436a8f6482f70a2c35c412b8ce600a63dd92a7178a50dc2b3877b03d20efc014802308fe05ec095926b060e08cc0a480ab014e4a4c9aa9331005505ee01194370156029c16289da8053008c3dd817b077e4a9c0f484130b32179c3a39223178a103c3cc86f50df60ac42b3855f0aa6161405580a70052504c29d849d0d360972014c3bf0f7605ec3a39223178a07a420787990df64a9c2cc84130bce1a4437a82b1286e079c2af85850f6a06fc1da802888274a9c2a987470b3213dc0bd9223178a103c3cc86f5228a17b418391d8881f4a9c3bd943702d2166423f85e9228a0c1c1179292877f50dc009840f077e1eec3a3876b0f6611f21dfc7bb286e0efc953877b02f6140c2ed90d9208611f2207d4370f762f140f38c0106de4eca0f4c40f0f764a9c0bd864b060e065433a4009801207d40f4440f8f764a9c3bd817b00461a542e04029805236247fc84111ffd00a60148d8708263fea014c40f005112fe67f895d19861af466444878da216f21eac7ab0d690e361c686db0aed0e367ed86d51e890db67a48fe50d923fb216bc0630ed906a6816814f01da20720bfc73b125d054e7a981530daa1b0c8054153897e4022034c1a900d206f2091c0a70589042e31f86f08147008c33840698262042c96687bb05ae06a4051815300fe048c085838d00d2046c09885c906da055c1be8a7d14fe29cc50e87330ada0a7486840698e96046c2c3853109364c946b7873b00d205fc92c907682ff1d2ca0a811b00460c1c0bf814923364c42034c01b00d24d321c6c80d0217048c03f815303521eec53f83d50b9201fc1b68771147e2c5c1c38743118e2324465882110b620d41e880e101aa0a7415c8a1d149a0e3482485490216141c83b8487018629aa091c07f035249dc11c812283b74a240e881da824708cc90383950236048c2718eb701560d9483b41238292481c1cf81530e96046c2c381a905ae0534055830720ee16d404a81228b6b14eca7b85468247048c0d485c906da1eec35389e913ea27bc4f5818713ed054e3e280a3814641dc01180ab014e16e2051c0a302a6008c04b859781560b122a2c49f07030c1c12840a3870201fc3e581310e8e161c2bc849b20861e9c1d280a2802f14c43008016870301fc3e581a90f760e041eac07f14f90e06543807f002617245398a4d127222fc41a813100fe0db4821889106fa0e9493b93e5143906a63dd838112820f540c5854500fe16d445f883503522b6c2e4807f055252c41bf85968b6b172403f89390b2f0ae457243d58f8a0e044a081490b9201fc3fd8b05160e264c56d438192820e0403f8afb00fe1f2c2c2853f0046137499181030af2502c64783d5116e04343ba454580fe2c121c0c9410f8a0ae41c0807f0b2d0e062e485452646040ca3582390701165e8678afa8a8b01fc57d4539860e2662090cd710242348a093c50f024d12fe364900e88db4b4c545445788ae1b4c3638ea688af3a6435e8e9a87af1bd40c843af8b0a161c96c83ab0d810be615c82d700460b4c168859705f216a42d885b70e56006c2a2846d075e49640aa43af85a61ca49fa4381a5b60eac35b42d78eba0b5a1b5c02300fe051c0558149014e0c1c2b4845113b64384190c62f09fd0b5e16b82390ee50bde0dc8d7285af0b5c19082d705721d8488d833b03790b5e15c84bf0ec21d6c17b858506d60b5c2948131208605541d287a7029a028a16bc0ef0b2e0b5c694944886d70bdc3d582b90ec2008c0a4833b0156029c16281bc867704a40898596864306a40de42f782920bdc03f87610f9618c431980ab23c206f217bc2f700fe1c2c3e542f78eba0dac01185c900fe08e40558149014e0c1c27f892f102e1f2c43687090c660bdc61680e101ba35746ab8d5f1a2a347c22b94548607119417b42d78642165a16ac69107ad0abe2da931c8537) (ReplayFast.packedGroup 6 0xe641b34149801212da003c009000d051e37c827307a9051600481451cea0bc4742414580120bec2e8413580364c7492c812ba63a09c4925412580121bcc75c40f580124a347a381b51d0d00de004803681cf00243ff40b189be4d52012c009004a02c47a44057804e0682012c00900ae3b640128fed01ce35fc07a8fdd01ae375402c827524b2049415886f92682165432a41258012015c76c80251fda039c6bf80f51fba035c6ea812b1fca17c41178e890b9a09d4092803b1f46052494787f910e204d420584bb2312062c40c8012826b002430c8fe4825709d41eb4125801200947f681b303760aec37a8fe481eb00241178e89004a3fb40478f0b01ea3754092812b01162a7c7ea8217064d04ae004843508563f941c78fd4824b002474481b30b3a44047d187ef1f7a0bd40b08e251faa10ac0cf40f580b209d424b925881cf00240128fed19c6339406e80cf1fba375437d8307248a48fc260914e80af00240128fed12a635fc02b8ba10249015e00480251fda254c2588d7e804b03d40048f4907a600240128d7f01ea036c7a440258012009401f80f500ae19fc0958f0b026a051476c85f3029a07b47f2836d028e462454f8fd50b96039a0a3c00901ea19fc012814d03da0db47f281451db23d240958f0b0c82102c2158146829b00240a28ed9026a016407a8f4902563c2c3208025007e19fc1899193081610ac7f2836d028f3f542e586f0828b0024012816901ea04d41c2803f1e92338c67281df062a4d8c29e810d1f464ba414183b71f9104d600480f502563c2c012803f1e92015c6ea8091026a3b640ef93630ab6102c2158fe51faa172c963887b0e6e223209ac0091baa3c2c32080570be61682095c225004904960678dd481eb08bc0124057801200940d9822f1e9203d402b8fe481eb00240eb8fa280af3e64012c0091d1204ac02b802501ea35fc02c80090366464c7f281d11f4503d600481d3039606e407a40258012049401240a1814205441ae857a824b00240a381251afe015c0958e89026a08843f787f91e1621c41428ed902d6018c88f832d1fca17342f78145056218640048097081610447ea8473008e0fc436b84d8828b002415d90810289051e0048e89024a35fc02b812b048209b476c92d10ffa1fc409a4125801204ac7d18149024a0b520a2c4c70ca90496004812b00b2015c0928fe503de464a092c6bb00123a242e6812b1f4605240ba87ef024a0aec0f18ed9050a051a092c00904da099c76c82851e15015e004812b1d123e8c02b81c903a206dc07acf491fca447c76c4057801204ac0a28d7f1f46052402c8e8900ae38940118035024a053407a85d502f23fbc2eb8fd508624a8c020918d09e20c5c086812881eb00240a28d7f02563a24712803502921fd43f68385001203d4712414d801204ac0a28d7f1f46052433f814c824b002474480571c4a00d409581451afe3e8c0a4867f024a053682282d4824b053c3f7812480af00247d1812b028a35fc02c8e89007a05347f280570fde057c11f81ef010e10c40bb415f801205146bf812b02923f740af8f490d9e0b520afc2670d22064202bc009029a3f940a28d7f02563e8c0a48fdd1d12426c0a780571db244247e4827d05aa1a4436781911e91053e0048737213604ac785823f223e1c7c76c414d801204ac0a28d7f1f4605247ee86c705a905260048e891f0e0bd40118e2501da0e12092c0091f463a240b090ed02e63f547f28fbd05ea10c4092414784423c2a0a2c009096104d6004922b02c23f946018fd481530024054412b801204ac16c8f48825700246ea8e89025635fc01d82211e1643ec40590290fa604d47ee81451db2467c9b28fe508563e8c2e68fd503a200e481d41458012051209ac0091baa088478590fb101e20bc12c8641025635fc241904f1fca04d435d82ad0d1a08b42f98ed8826b00240958d7f04423c2c6ea90fb101e20bc8278fe510161f4c01d8e8919c6339409a86cb1fe2051c65c93652426044c21b83f2828f00246ea8ed9028b085c96141358012375424182211e1643ec407882f04b2190433f868d0be63b641839213004e1cb2095c06d001237540678d7e824b067c71241218bb605ba00fc009003e4d22042c0090edd01fe004814e80fb007c004c239001101a629992610699002618381f100fe002403e8144801304940908009004601a404286290b46057c17c861c824300240f880690b9201fc33991110a760524a3c8302810b01a40048764802f076c00b402983b2048200bd289002e2f74691401783a62632004c23300fa01fc1848147029a01a4004855d0abe0b02004c23d057207c4034807f002e25fc00493830ef600a439f87ad0bb605c43898012802f051c0a4814d060e07c4011806900fe4c4415e873d28f613a41fe86b10ce618c400b400980d208f40a3814d0582029c18380ab057201f40f8802300fe4dec4bf836b08a251ac82e917f01d61d2c00d85db29ee021409a91ab0256119418f800883e3052415c8245004601a42e4807f046608e40a3825523e237d45c9946b13b603ac903815512a207c44f843a98b724c7a122c14900d208e42e48df517261c9401d82b905a6417400d807d00d209142e98084870b00ec04b878a848b008c03f89db26fe1972116c05d297905c64a486df02e106f623e902f2056)) (q (ReplayFast.packedGroup 6 0x189c18d8095055a1a4438c81bf0b621c94959822b081a52ec07e822709a103f63d080fc844f521c4ed41bf82420afc011815b003e189c66b415b8eca007e09086ff28c20ab400f4121812a04847cc82ad012a008c04481bf0ba6082c090820d0c3e18a41fe815b057a1d7c1da80ab0296042488a82af13b5056e011875f090d04861568095037e174c10582090242022401180930d221c4c34f828104fe09eca5d822705be056c8db832f25b651ac183822509a21adc927934709bd089e01185e708e615fc113937a82b70ab404a8089024206fc2e987130d3e0a0413f94bb0762493c0ad41bf8eca0ab404a85d5004618a41068605024208240df88a70c620ec40608f990156192c18b41bf914e0254348945d13b604c48a48f990aad04860118095055a1c6c38b86290d26181409085d504fe0a04a30945d21b2056a090c2ad0e2e025438d85d504fe0a04104862904f61a4c70994610126048419581bf28ae4b6a0dfc32b0e361a442da825b265a0ce47cc94ec8113008c04a82ad0d22229c04483310e361c5c31886290baa2e543498e0f041209fc30284e100760c1c8cd81bf0116105c94b832f05a20eba198c095114e0224198833b13661d9415686910baa2e54104855686770cc404a88a701120ab42e9820900760c1c19d86310c521d64268944b0b0606fa19dc2ad012a11d404d88a701261a4401187132162139434f827f28d646dc26892db00f2137c35b4331812a229c04482ad0046022c318833b0e250b7e11393170e7a15fa044c3790046189c04a82df0dfe1dac298808885bf0b7c19886eb2162008c19d408981121d92198c3790046189c04a82ad0e3218c430f8b950b8214344d9811302420ed4a6983308a1b18c404a808a85bf025415682df0e3218c465c833584564d0414742df857e0de40118627012a1bac7078765044e022619a84750d22008c2c9808905bd0fe627f89da867700ec05389db09fe0a2414f425d826205720f9c44b0cd902561fc86990c660ab401191cf012a14340f985e904ba0cea0f9c1f308ff09ec11f433b87f21a6401191cf0c66025428682ad0e361a7c19d853b07630c1c268409580460fe43498633055a164c1d882ad056a02521fcc633055a1c4c23f83b18762065431980230a7e0fe48e9854d0e8a4a5c30a92ac88ff0ab43198713239e18cc01182b503f607cc01d805d26ce112c59185930a3e1d14322838f8c8e450ca11437b85fa0bec71c42ff9d5a0e3c17f8dfc81271d1c3e2837b23a216ac011837b0f8a1d1c2c28691238e1d9c23f859b0b461bac27085b70e461c94049869d212a0b7c3108137029619be18393908cd30d6c5558335047d16ae3e2837b0e8e008c2d5876a881b04dc206437b8f8a50dc348853f06f60ac453e879306ea03f21bdd4370f8a007a07ec37b01f9199e1ba93e8870713842d883830f39049e011853f024d199659a802713cd197605380c3015613fa32bcbd7004e2882209c04309fd0226959808887a7154c2b3807e82cb00940af86bd07a500be0b2802e801300242094045801201121c6c00907190efe00483be876b00241da440f8012103a145c009051506a600481a88cab0024404402f801200ba0b2c00902c9193e004875481fb002407e44858012121203bc00900ed056600481588c9700243a740d38012034a320c0090cdd188600487988c3b0024310461980121f32172c00905c9184e004864e8c1b00243f1439b80120e6a0f5c00903d5013e004804e841f0024107460180121b62165c00905951466004851881b3002406c42cd80120b32057c009015d091e004824686af00241ab42db80120b6a179c00905e50d5600483548be70024663400180120002174c00905d1155e00485568bdb00249c94021801200822f2c0090cd111be004846e8833002420c41e78012079a0eac00903a9058e0048162819b002406645df80124d2a2edc009210d0c2e004830a8423002410845d7801230422eac0090ccd174e00486648ba300243ca45cb80122f022e4c009184916d60048faa8b3b002482245998012225a2cac00928010b7e00482de8aef002477e456d80124cf21dcc0090771156e004924688b7002422d43a380120e8a2a4c0090c19147600492688a0f00248fa4503801237e2206c009081913de0048e4089e3002476b44e980123f32263c0091af113060048f42896f00247e944b180123b4a241c0091ba111f60048fd688cf00247ef43f380123d2a1f6c0091b010f5e0048fe687a700247fa43cb8012375a1dbc0091f950e3e0048e8e86db0024741436b80123a021b4c0091a4908fe004823e86cf0024702436180123e121aec00919750d360048cde864f002466e4315801233ba189c0091c510c260048f808607002471042f98012322217ac00919a10bc6004836685b3002466c42c1801235da15cc0091fb509660048d7c84ab00247a3424580123fa211ec0091f4108e60048f4c8467002475c422d8012396210bc0091e8907c60048ed483df002474241ed801235ea0efc0091d8d076e0048d3883b300247cf41cb8012354a0e4c0091ba506f60048368836b00241b0419f80123c1a0c8c0091de9062e0048d4682f30024684417780123cc20b9c0091b7d05c60048fe282bf00247f5415180123d3a0a7d141185a007427f414d82e206f209ec009027a) (ReplayFast.packedGroup 6 0x1c2c1178246827f03740f781d3057104bea5d89f081ef03dc07cc1cd09e903de38494bb03aa27c201ac1cb0982037410b84cb0e12056c20882548033008c019802501f2006409780f703420a9c01a823b0bfe0c1c0d0813f13be196c4ea413f814e02ac08c8c6d09fd04be0d089f50cb60c1c4f5401981f227c407c89db01ee00cc012801327aa00d411d85ff025e4bcc0d5800f003208a2097c9db070642340e340f981ee00cc0128027002614fc89391b315222b2401a83630eba3e641ab40f781ee04fc013812f01f20aec3db8a910046013c053803b00ba00ac26f810d170503e607b813f004e04bc0bb8a9127aa03e20bbc13f004646dc063c10f012e0e1402c80c681ef04fc01393d50e7205a409f803b01ee021c1aa81690152505c84b844b004e029c12f84df01621fec9b9830d0bbe0b3c3e5830515f503de013807901ee08bc26c8465042d04fe0978c2d228204fc02e804f045e07240b0c17702c1072612a80d5039105de0eb81c50465058611e81770382077a097c12f02c2022a097c03b00461d843ae812f00f2112c7cc80270302052c2cc88011591060603f80a709bd04be3ad875d0ec2008c013803b05da06049a091e109fe2e5456487cb025e17cc81e839706650a1e8988443268908ee30e823b05d1071e066914b057500d615381c7019a095435e8035050e0fca0e3c2bb045e0564136826f038e1af41f680cf0795071e12c80cf039100d636a81cb038e08ca019c033046e00d406640f58822130201ac237030600d48a0808b00ba04fc07a8161886a10dca4f803b029e44644ed413fa93e00ec0a789c681eb03d409f84f0806b009c01991b7006a060c54893d502e603e406b857d042d03e607c822c806700cc11b8097006a060c0b08c2d02c600dc03192f30bfe4b7c1c18d99264a46fc89c4161806608dc01a8183004e0b049ea835d02c2004c180825500120a1c09f43018bb24d0429e92b5091e008c08683848583058c01b8063224e4bca0b0c22d00b2464c07cc4e504a900ce0198c2d004e2a440878059012e24941c280c789be2e0a019c035006642cc23d80470bc6306c063940b138d031e26e858702622292019c035030612c423b822b0066036c1b484c7031605843f780db2712031c1de82c0818f31b490681db050a0fb2019c4b108ee08ac055803512aa08dc04b8183045a072c260819102c21fbc3fa87ed081e4e2401980c70b72410c636920d04660a141f94033806a0d740c1822d21f21d743228647043200ca063c4c103960954208815b23564f342c5938f018d00ce11c84c100660d9c2ef830101f112c611b8035060e12c227ac21701ba072a258d1390e3a4f5410b41cd81c2036c0f6403589621c1437e86ed0306073407080dd045a09540e5803509cb07440bb4035a682102c02c8c2d04aa17341f985ef012e1aec30b887d0fe2008c26f803506cd073625880970e0a1c0c37e86ed030607bc10b84670572073406d85cd03da30b402c934108164b1c43e87f10046137c1818035806a43b2258c7050e06120e25880e101aa120a258c21701ae05ca0e6c7030dfa12c40e680e1057112c60c1870301c207ba246c6c30d7a095223ec3ed08fa10441eb448783b612c420884f0887b1f2c8034045887a01140ad447588ce0f047d744199b96033c6b64417804e16042e48218880b14fc5af852887eb04c41fa8154842304dc1088405078e158ca16407b80f6056a1ffc13100fe154c1ce80af0832165a1fac1310af214c403f80970b7d0f261cc8118876b0ffc0ad43af8af20eba1d8c137060e176a1d7c1030a66476c3064383a64a276a1bfc53502b5089e25484b5044d0dee0b5800f0032018c0ae433b9f5a06dc7714339a16a056a198c53b07e90cbe27a807e851715e4145432b914e136a18dc43d02b50c5e26f8126862b03bc0748640862702040ad4227a3ba056e113815a85bf029c28c4227a86e089a0adc15b044e009c52e42d18d760af63e58006855f196c0124229817a13fa0adc227055e08a401382bd04b628a41ba830714aa15bc32d815b13a6203451c42af8f7e01f43e094bb189d08a61138229004e274a114c2bd044e0abc2ba9263004e096c52388e3060e295426982290cba285215ec227004e296a157d4bb044d096ea5d8056844f0abc6268aed044e303452c896f188e096c5f64227844e309c4068aec855f2bb41138c27073a454c52c422795da089c626809300260aa41138c4d17da312c1578c0d0126004c1bf837103ce52c4419886524760c1c61f42af844e44fc626422795da2fb41578a590ef225bc6238227116624e46254227a36e02cc4ca8855163a2c5c60693250ff61f9c5e480fb0c5e123411342af83ce0dbc5f6425f81561dd212dc9931895089e621802714ad06fe1e481d882df50d40e5415b84be152a09fc0f50466073427b41218e561c8c17240fd826e4e9204ac2af0ce1022618983010c9d007e1bd82fe8023008c09083790b26007c09082bf06f2008c313831b0112025415680930d22056c07e86990d3e1bbc707816f28c206fc29f90b100220e0c12d81ad1d3e05c41718f96802305bc01190ab25324ffc0078011081a3cb4642813e837f0c6c01182bf1c1e1c8c1bc869902de1a7ca2586910306008c11580a7081a19343d081e7062a08645c940fd82420afc011815b003e)))) (q (q (q (ReplayFast.packedGroup 6 0x43611f86470c8a105c070409d8b6e019401680e1252216ec2d7823f0c46050c05585c10c8a191c309829108b608648a184e3013a30743968207197d03862dd85af0b6e08fc31185c10c8e184c0708575021a307439680050223077406d8dc0821b038405580a70222049c08641118b5e16ec2db823f0b8215d42aa80ab014e188c2dc80c302ae094426a828300150436070857513b503e600d84e32576160c45240e18156029c03f81330262038409389da81c302ac032802d0c2603e41b280e1051903e6032802d0c260a44070d4370755023601d92f108950196183839b047e191409e81490b4e16bc2dd840d068218ec2db82410b8202ac03285790aea052c60d807d0f9619a41958afb0d160bfc34482011c5e038406d880b0cf6113c8148bc325421a3a032c5af0b7616dc2d3840d005a40f4331402d8b5e169c0168137059500b618386130b76029c05580eb00ca0a3c14881a303320c7c12f844b03e602c401640658b7608fc05586450c8e184c2db806525e2460c1c292b5089622048a192cd0aea508c1668ac880cb04942d3823f015602342db85af0b7618b43238613264a043412f87e106ca01940058c3b04a214d4143400b81f208fc32286470c26001406d8cc1197e3d8c77c8e5d1d7a086401881b9104a0a14703800b0fd2479a086c01b257614448ee807d0f960af423283c51ec9023611f8379047e11dc3098955014e0474992810d051e0a3408880c109aa134c29a874b011904464aa85bb01d619143238219015611dc95d81f3092a51e4191410d8b7608fc05580a712aa11dc323861303320444086411d8b7608fc05580a7023a11dc323861309c6097c2e1880709aa009c97891fb138d047609282a3023904961bc823e823b06cc11f84770c8e184c2dd8955014e02ac075810d02220a3408e833525e245048c18385084614f42258323016104760d985af0b4e1e7431c874b084232b4a2f8c82822316dc2d785a70b7618b4322864703460d9422584e3228615a4a1185750f960b34195410d81d602ac1478291183a068c18f802703e600b6041802c805300a43a88e5f0d4634aa085c13703790426a2c824f053103d6715815a808b011401240f18a624474285409d804e042204cc09d013100be017816481bf10fc0ad40d98996056a001c035021a089415a8025008a03640e582550466064402985f10c7e16840b9920d024a0b1c3fe88030faa1f749758003060e48fc205807481b3043415a80250daa036c12c4045891a0fcc36a83d6806b0114387810d0f9200d406c80f101b608940c540d9806a01143878703004a1bdc35d941701b2102c06d80de806b01143878703004a1bdc35d81cb04aa08cc1f98035282e064412982b6806b1c3c239803481e3011423984cb02b6121c37b847d04960c2c2298703004a1c3c35d81fd0492047415b85cf096d037e0e581db04b2062c2e3810a81b3056c3f584d1090e11f4240863d061603640e5818b04964d7c417880481b3061427d82530321011607a804501b2011c04b8111056a05a42f5871501be1fac8dc926f0a5e11048758525080604cc07f947501e216cc3928e0e81bf0ad401286bb08a6089408e80df04aa08cc10b824d0321037e06f81f105721e240cf411d8396076c12c87890315044607a810d83ea006207ac6f90e0a03d426690b5021903d60128111081603d401280dd0d7607c423382b90b8e04745fa887d033e1fc410f891f0c310446183810d82220ac402283f1025222ac0864129808a04441f882b10f360ab437c8221088606b40f6846f128504460238044821b079c0d6817081eb076c12c83ed023a21ec14282210315024615482d4805b008c0538043005603b428584ff019a00b40c193ff138e024416180f5019e353c6af816f05ce28ca07ac0911b76371417389cc8123036c06a82a71a22341c17382d4805b033411f90b301ca271c01680db01aa0a9c6828d0705c60b52016c70101ea033c6a78d571a8a0d1c1718039012200b207acdbb05c62732063c4f9094d022e53087ca809f17c40dd924c806f1d1c3e540338a2a045c8ae4019860e022c01380190066013c03b8037019a46dc241803b15221c240e480c70a7a01e422580f50252052c0c040f5821a097a063c709019a4d8c0b04037811600cc027807701ce009c00c80c7152203dc07a93af01960b5c07c80370e1213148dc815b00e6121c0e581c104b103de086811104bd03d6019804f00ee022c07a8b830f2103d604b802701f6137c398838528a603e2063c0970066013c03b808b22a6043c09880c7264a4cac05e827d04be08fc18680b0818f022c04b8033009e01dc0138019018e03e438480f505f203dc26880ab232e0c5a07ac019009e022c0198077018e03e438480e701b60d7412a80f702b6476407a40f78b0e14f491491b50a8d035e26f8800809f022c01380190e1e0ab437c870b045e02ac053804f01ae25bc09880f726820164a44853d182e230c2a890a70b5a060207bc96f008a1e6c853853d245216b409a90ea81af2a449d782d702b1013e00c822f0e161c3c0458027236e2a4409f804f03da035c0bc404f814e02ac045804f00b604340ff404f8116009c8db8a91003208bc38580f700ba013a07bc08b014e008c26f8c8e8117006405580a701ee022c0a790b513b503de00c812f01ee) (ReplayFast.packedGroup 6 0xae400486e10d9e0f5a00dc09d0911000600d85eb009a0c1c0c7833500020ce40b480a707f1006e84b85eb009a0c1c0c78001039e08bc8dc81ab02d2006c955828b00c607e200dc1cf035605a414581a300f6056a000c01b00021f2c3a3858506860c1c8dc85eb009a063c0d5878702d20354171828a81ab006c00087cb0e8e16141a1822f060e46e42f5804d031e06ac84b878702d24aac0ea85290516019c0fc40d194fa0b0c06a80db0f1a3432000c01b0686004c11782b5060e053406892450001034603e8157066e07a2000c01b00fa0d0c00982b5060e00040688025029e0cdc955902081a31b5436d901d1bd24aac0688da08003006c03e8013045e0c1c00083371eca4aac04e8d608037006c453414f829e03446d286df1b39053e6f586df1bc9006e2f5804d060e063c84b8335183646e40098343227204940ea92ab014e08bc15a81ab02d20a2c00d8347008a0c0427e8757029e07e2180d06d0602022427f82a905850c061b28300868f50dc11792b9033607e2161c2c30f1a277a001c003174203321a1c04d060e462c84b433789722fcc1ba8c60861305ec3d08308866b425c0b483af0efd0cce0fe801286470e740bd42598c2201cc6b38259068e352a18fc76903ae14a218bc2ad00250c4618390a6844b0c1c8364191804e271a08fc11f01d2148428d816d0dc6050c021814b013608642bd811700561944156822500ce0a4c34e938325b60474348411f823e0c1c052411f81d205b408f85d721ce0ab434f829300ce097a08fc94700fa149425084a727621bec37786e3013a064408f8d61077a3632181c5cb059b0c0c16642b980120ae43648466861b1d5c042430b839a07f4142430986e228ca182c25109aa0012181c463068a0d0c77f43018046142c03d81f881e3008c26e874701e10b9e6f08ddd0d7a377a12ac2551ed60b9c79542458a06091471a82fb1d450bfe31784a085f3396c0bd42f7841205ea17ac179062106860d0815a825f01f400980df0976135c09742ed829a1c4c00942eb86fa0d142f6817a85d311ec11f42e3834612740ad42e184e60f3a147c047051e063c2d680e685af15d41bf858e807700ec089808285a70dc40bd42cf87be1c5400942cd836a05ea165c50b02fd0b1e3a5911d00d50b060e6801282cb15440b242b78ea6161435f428f808208ea0bdc28f004e05ea153c05d010d0a6624e941d0a5108a600981cd04510a3e0bd825b14a2289c0bd943706ea0a3c1838a48851f294c2b7865b03260e844598a37163a242c509932513a108ce3e480108127024c00941e18d3e004a0c6c307031d05ee4c5828f031a2ce40f08c0917d20cdc3a38a4d0a7e199c17a82330b3e2b94a2091b722a6043c40b83630a821cd40bd831301721022119c18d167229344c583ae83c32b9489f828e831b293415181b3051e2b948db81e1288232bc6048bc7031a024c15d82330cce2fa2114c1fd076a08a2147ca4d186e2b948a9896f06fa30c45f4881701e607ac61a4057876a1292009c05700250a1e26e80f0850b06641da815a84a7465c2c8424f82b64d0c10f424d87920e642ca424b8f760dfc8f2417b82f61012050c27d014102c609980b08427084c1db41d383a63272124c5790c1907ae3df838a815f02bc0f5412d808e04b200ac0150ca9021e2058086847b102c1f7423b88160fc20adc44102b508a621c815a843f10ec0ad420787d2056a0ffc4bd02b507f6262815a83e710a40ad41f18856056a0f6c3e502b5079e216815a83b7107c0ad41d7883a056a0eac41b02b5073e31a815a839b18c40ad41cb87ce056a0e4c3eb02b5071e312815a838710c40ad41c1886a056a0dbc42702b506b6217815a80f301e40ad41ab8a5e056a0d1c40302b50686200815a833314ec0ad419180ee03aa0c5c0230b7906261ba82d4830b40a41c9412f825e366a0c1c7bd0bfa074c0c441558c5e05520c0c517277505e631b815a82ef0b840bb8d2d038639ea0bbc1b705ed05ce267815a82df13240ad41658aca01fa0b0d06d00fd055e1c68024829f41f4033860c828b3ed435486c30daa3eda09fc145027e37dc1778302827f051470c413d88ae06ec77286bd1dcd04d62389408825f40742089016825b11cc85341298a361582093c1271c8a070c73a4127839e06e476541258986056a08ec12d09d20dac175830881030834005403f812618cc15681130d9a210c3a589a723fa4a2c01f808115560c1c9ab410d94fa0dc452640ed97a6194c5ec40e181da03843b48d6f246503e638080db01aa3412044c08901b6033c6e240899a2203546af401f80fa0bfc00f808881c314c4350409d81b6033c6e3408d8a7e143c9cf84e680cb0ab49ef402d8a7a056a005c5af0b7616dc11f85c10c26002c046864525e2097c2718647005a0194311809d0ad215d405380e113b60b4c05840e181c216bc2dd85b7047e1704309800b0c8a4bc412f84e30c8e00b40328623013a02ac10c82d3042903862d785bb0b6e08fc2e086130016023432292f104be138c323802d00ca188c04e85690aea086405580a709fe53d44ed409d8b0e16042c2895525b24ad403e872d075610f2005c5bb0b5e16dc11f86230b82169c07081430296027400584e301f2161c452400b821a02742dd85af0b6e08fc31180ab014e17043238613100e0d9412884d50015)) (q (ReplayFast.packedGroup 6 0x2a42017c00100d200540f881f303f601a4239807d002a07c403d84d5009e0084034847300f61354017801500be0824023813502f607cc0f882ed00a209dc08f40518042017c023805080f701a4017801500be00841048047026a05ec0f981fd002601ec032804480f7017c0108047041605b413f80c080d300bc00a8069039204b2034c05f05560084133826500a3082c0b680c0805f0084110801503e600040f8805f0042082c104820703da00bc0b6805109aa01ec085857903ea01a203dc01503da014426a800103e207cc02f8021041200bc03e81d504f209dc25385630116006a028c01503da081c0e5802100be07cc0ea81f1036e00040fe8209005e029415684dd0412082c106816d00a2035413c827d03ea03841fe8605091601ea06ac05104560294104820b041a05b407783fd01aa181430440d582da0352077c2ad05da05ec0b680ef04ee097403d93c1059501ee26e86050f7211b40bf873b0d2201ec10c40ef855a0482028c2ad04560bb4104817b01de014413b812183ea047e032803481df1564105820d02da09e407781210e4e0a1a077c3fd01c31d243044051855a0824106816d052601441fe80d5834e0a2a028c55902421c9c395811f093500be03e826904f60a040fa802f009f1bdc00d402f82f613543568065057900860008473005e0084155804e804300bc000847300a2008402f801501aa072c0708273009d0146156805081c3137403e84d5124a160c24886a50d561ab41fe87cb05b60b3439587250432218a06ac05f000211cc0178085017609cc0538023008e030612e8a90817742cc11f4085a48a443c028c6ef047d00be02f805105560ab40178157152100be028805f0556249400a81d508e6014415684d5094e15942a8805f055600bc096806982c20352017c069052a00540008051055a004c02f82ab00fa07cc0f885c50bc6179c5a4802f079a1f2a017c02f1c461e341078eab1bd63bbc81a803105fa39b2034c01503aa11cc02882ad09aa129c2b18013004201f40f9826b00d2178c045900d202a1af48084069802a07542398051055a135425385630aa20604a3b858300be0aac0db812d13e24c8c03481970a521c841fe405180a2000411f85e3010211cc03e801503e247ac00d4051800208fc85985e3004211cc02f801503e607c4028828303ea24940008473002a06dc0f8823f0bc642cc0f9802100a20a0c0fa828b00be02f45484051812e08fc040807d051a3104031850b23d60b6c7ac8e2d201a405405d8e9480430004239802100a2020411f85e323d6001a028c05f004211cc15582ad09aa0af43d18a908043000423980c10042013e042823e80430304010800108e6090403e801503e607c4156827504de135435687cb1ca6353478f8db91d6600c4028804e818300841be807d0182008c23982ad09aa0aac02f837d008e2a44156815709d903060008473002a07cc040823f05220a3462080a70bc642cc031850b23d63bec7298f211bfe3c7c05dc2fb24a50086010837d068a05ec2ca851d074617940008473002a06dc17581370292157c3c080bb047e0a441469395008e0d94077867681770df40a485630b2a1794239805f002a075415582ad09aa129c06180c104be0b243e3866480430df41a2817b0b2a00042398015026e05243c08085047e0ab413a84d50422029c0e4815d00be0df40108a90810b178c10240218b2a000400a81f303e20aac9e993c103ea08fc30185e3008e008202fc07d002a07cc0f88001036602143ce81830e1e0aec02f847309aa1ab43e5405f802a07cc0f88001010a1e740d9807d03061c3c15d815901760384133827100be05941a2817b0a3a198a0b2c7d91a3a1f6c72840e1802a07cc0f88001010a02ec0ea879d00fa060c38780e082af030c0a7c47309a902160a78001002a07c40ea81f300fa0214137826d055a02ec070c30709aa059425340858366021205dc1b3002a07cc0f8800101c202ec15d80288177038405d801503e607540a7826d04de09ac183906d09aa129c2b1808b0ec9053e00a81f303e20476000802881c301f400a81f303e20004070410981120bf416a40e187b21c3c01440bb802a07cc0f88001002d021615d870f07b101961b7806480f733cc65282fd05b101961b88b30802b000403d80990af2005409b809d0bce01fc601804701c2021200ac109002a0c1c224807b0002011c053809d0b4e16a42d682bf047e152404a80470d3e042c60180650af213740bd85830d7601fc27980ff0a164e8416a80bb160a0dcc066830d0939042e2b28133100d042603d870f0e1a02742f3876481ab4c8c4f8409f8ace04dc0988d5080f7005418384d6802b01ec2f18471031e08f4296801480f701ec2f3809d808e063203dc07b0133011c048c307047501ee1838023286e14b458c804b031e01ec04883e32116004c07f84dd004e16040008679014e050c12f92830642038404e817b2746450c04c809f055646a412c89c6813f05ec08483ad023a15dc04f89df0426196c3418bf6813b101c08581b50ac60b84253880712ae4472048c70f250501eea5d9437000211cc023823b0a5a063c2f38b1900ee029c28580ff1806009c03d91a7235101ee03b80a707c60c84009807b22ce01144ef8375139901ee05380770ce202ec04480cd01f20bf404882c2809b) (ReplayFast.packedGroup 6 0xff2027c01b006e0a341058c410b2d00de0018015006e029c02f8047013a06ac02790bd09fd013e05e804e806f00dc02fc003002a011c18840378006005401b8307013a4a6c0d582cf04564bc4027c023051500de00d8037009e009c548404f8036271c01bc57900060054000808103ea00dc11f82e9013a06ac0e78b8a806f000c00a827d060e027402b81cf08860c1412881108037011c00d402f8bfe068200fc103138d006e053801b02d6000c00a8307214e007c28581030336271a00fc003002a0c1c853809d035605ac00f819b0491007e0018015060e429c00d84431521006e0b58003002a00040408131003e454c00d837b060e0ff42ff819d008e027404190a70356068200fc0a702d60a0c02384fe803b082c174401b82d6029c09886e3060e011c431815d0e4a085200bc415078d00562f185dd059d000e0008015036e07c40ea81f3003605bc0b9812500260074001801f005e162400b80a7006e013c03b823f097e0b7c0238209012a271c9e993c103ea112c12f827700fe054c074885d25b5013e00182ab0036005c053801d138e0e44095804b014500de00b8003003a00dc1559181138d00de0008003003e00d4014801b002e007400a81f303e201dc0fa8119138d00d6139827f047d00a6137847e802f00540f981f10002005c00a81f303e20004014800304d60004136801503e607c401a8319083100d6000801503e607c41d98246805f005400d81b723c9007e00a801b02de178c0018001216608ac11b9283001647aa001c015036e006c2ba80a7003a04940b9816f0b0207c40008003005e08dc00f402f826e4fdc859401f8bc605ec9d480bb09ba229409880cb019a0dc44ef4003802a06dc00d8575222a029c0b98013024a05bc2c081f303e2000400f8519000600bc1e08144805f188435a834f026e1e948a1812c8007058c0018044803f00742e4801e80430dc4157401f802a006c0b982bb036e029c00e8013024a05bc0f981d503e2000400f89d50042418406582a913ae272c9ad868510be379c6878daf0796204c0e983b300a60982010c575222a029c009858118a21ad48b786c5028e023c1d887a90f4a05ec294856901d603f40308576803f0e44025802309fe0cb40fb401d804e006e02f801b003a27c44b78a90803b029c00d8579002a07b410381cb09ba007401081f303aa07c40db800103ee07ec82d8221056213542c1801f005e16bc450906700c60d9422680c5036204540278b88805f006c2bc8015039607cc0db832f0cbd007e2c184dd00fa159409b8133028604c4225817b06ca218c0bf82c721fe031c1d387cb0605006e01a802f00360c1c8cc801d004200540f884a900020f6c5318afb13be15ac00f802508be213c40a803709de3aa417d8a2e806f277c3998ac8803f196c00981fd0e1e032c066878d0111006e09685a92332000400d81a90296007c195401ba332006a01ac12d0b5a029c023801503e21c4200dc021006a006c15d802f002a07cc0f88001006e029c062806303ed00de01a814f004200d400d82bb005e007400a81d503e206dc0ff803702f6011c09680a7044216b403483a7075a01ac15b4069802601f418185770f961d1c17a806594c6018632d89de806f008401a801b026e00540ea812d044206f40da856324ea126200dc035005e0074010801503e607c40db800108e608fc26a8047025a029c2d3821d0036160c0098497018a12fc0a680372239006e2c1807700fa006c06680890f96141c3a383cf030202340684035805e008402f801503e200040fe812d0196179c01a806101f100d60308035019901861588a90806b1aec084402f803a008402f801503e607c4000802f025a169c2d485ad0b8a179c0e4803500c21a4403e8e6101a61c3c06d825480c3018412293a10dc60e5481e406180fa019435d81750fea20b40308485270e40ac6d0837717020d0481786fb0a91019675280618e1e08fc028809b058900d6000801503e207cc02f8021003a00bc09685e7039201842e285ad0b4e16940fe80d90d76161c05384510192018c032823f0a920d04091805106be0e7417282190d720bb401a861b10fa1fc4415806901a6036c9158c9880d305d4300837680cb00540db81f100be00bc09681c9014e0ac40c589f080c316b43f94051847e0d6c2a4402f805e0c1c26a402f825a04c400a85ad039200bc28d84e302a900be01780150392179c2d681f10262007401081f303aa06dc000805100c2459c053848b0f5e0572030c001002a06dc0f881d503e6008400e802f0bce072402885ad02624b3c2fb40518b5a16a403e84970c5e02e4176848b0576013c195801f207a3982027c1f706520c9437190e0805f005401081d5036e04b42d681c9005e029c01b848a805f16b4271855d0c5e04a41e784a6803b005400e81fd0b0611c42f18047025a306c26e8257005e178c0238c1b046e005402f81f303e20004331817b03f6019400c402fa16608dc00a820709ba00740fe80130b0611c42f1805f00fa07cc0f88001045615e40178085009e0d9409988a4809f0aa477d8f6d1ac2398c7608f7306b248aa00ec021002a07c40ea85e308e213543838703008e04d401780cb0b0e0de404b80c9003a0184335402f80fa006a010c00100d2011c00a81f3004200bc0f8827903ea09f40b6805f053e))) (q (q (ReplayFast.packedGroup 6 0x24c8db80b312de043c12d8c6318e62d2c2a083631002137c0368313017212ac6354011807e0b5429f809304b6454c1be896f021e03340d982a3067a0044035801b18f631cc1e8883310ca24e401983c326b2077a035c03f00220b54011825b22a60df44b791b7019a01dc05f80cf0cae307c3fd806b0fce03ec3bc862f0cc231a2067c25b12de454c1be82d5017e0cf415191b7016604c4066837507a220c44198855163a21948af87970e82141460c93cf0ff61f9c63280fb061d02fe1838c611332304c5c681ea80ef00fc00882d512de096c05f80cf018d00460d982d5002201dc1b78018819f00fc16a80230a7e096c4b791b7019a02fc32b835118d2465c05c80d6817f086c4c98bd2807f0b54068803f0e5e4c8c12d8afb0e662c1201fc3070046034412d8093017e2c145798b0706ea15bc30388bd10d2033c18b803f0ba22a42067c30704b6024c5838b050ee22bcc06690471572198457b80e7019e387457d40bf8126096c1838b0515e62c1c05f8ada819f14fc19980ce81ab096c0c48a7c81a7096c0f0800481a3096c4ed40cf82260ed42c182c101960a143a58d6f0936183a066c25b00f9032e0cc8228818f0c1c63040c5801e4eaa060c7ab009102f60bc80bb8346037a058c341061102be35d83d4815b1aec26b40a98d760f8a009c30b0025029635d84d481471aec097403f807e004a04ec3ff02f5026e126817a8133260c0bd409786820432008c0110025023e1d4817a811b1aec0f2408b8d76103a044c3410535021e35d834e810b02bc0bd40838cc605ea03fc6bb057501ee35d93f680f31aec4524077925a05ea039c6bb21f101aea56817a80d31aec9c440678d7611a2032c6bb26ed018e1a093a280c31aec83a405f867e05ea02ec341111d016e35d86b480af1aec359404f8d761aba024c6bb0f9500ee1cc817a80670e540bd402b8b0a4c6a00fc3a502310076582802713bd006e1ba8c7a802b05440af86e102e100160018015055a004c00d84bb09720014138801d060e09441da849f046e158c630859d078e0b4a00ec01d002a0ab4009801b0976070c002826704e20f1c0bd808b00fa001c06e8d4d068a363200ec015055a004c00d84bb03ae000c2b185448037006c00a800504ce09c4156801300060cfc0bd801d0bc6177400f401d8036001400e8585014e03c41838432803b0054002827107a6298200dc07d002e005415687ca802f0054002826704e2005c00180011d3e05c47749023200e3c7481f880b0fa644247d94005802e0054156801b000a00cc015801d00fa000c00087cb006e177404e81c2806f3a7c77481bb2039007600a801b003a0aac548402b802a006c00e82ab152200ac0198003003a005400d8005055646a40e18017055a004c0008237060e04f40329018805700140158307051d00ae00281ad03b601e401180a7067e011c14580a900560adc85392550161007600a82ab008e001483b805b021e020a002c0170006000400e8033000a00dc0678db31b5a37846ef8db7037202b201bc221002900ce00d8015055a004c00184bb097212cc02b802f860e314a00ec2370029006e0018049002a0aac0c8801b002e011c00a82ad00260aac0018001003a14dc0938005005e00cc01b833b03a206ec76540379d2e39140e28e748067070c951875b0776021a017c8ab1d3e3ba4811858d254606ec2fd91d5203100763dd946080370054156801a802f00541368003055a004c00b84bb00ae0e0400dc0130976000c16b4017802a098c135816b008e0ab400982ab000608dc00b921300ba0a9c01681c303b6007c0bd83a3036a1404178855f00364bb401d910a8037484c0b580f7032d005e00a823704c609ac15680130556000c00b817b003e17742ff835300060054156801304d6098c11b801702f6007c0f3816b003600742358a60803f167480083451e323c5c35e8f1a803b000c0238015055a09ac131801702f6007c3e5807d07ee001a00dc199005d005e18380150006001400d826b02d6011c00e90a7035600bc00b401d802a09b40018237055a004c2ee81dd05cd006e00a826b04da0ab400982ab052e000c0398307013a02641e3833f0bce158c99184a3289a27ac4f690c313e9005602380330036000428480010066006c3bb800300660b3c02f80150662006c0d98001010205ac02e801d0b62069402793b904560ba433a831504bd00760018015003606cc198805f000202040b5860500c201741fe81af09c214a401b801d022d018629285170531017e019811d0035013e00084e309ba109405d403780060054853818f03560004040816b07fa1384019801b03661484292852700ce3e2c01d815a80670c1c0238003002a0cc400d800101024a6c853818f09ba071c01b816b0c0a0ff439d816b0366000463f831f014e00ca01bc047000600540c781cd214e137494d8331006e01f400d8001190205043ad875d00463cd418f892f01d21f841284037808e000c00a80370ae6063a01bc003002a00dc22190a6806f075c29b80010102000c00a801b0366008c3028581038e0ff427085290466004c0e1943705d2082c104848b0066045c0bb8f3507564b6c3678d54803f163c23c8571214d006e00d8037051a000c00f822b059d007e02780371882000c00a800101020c1c9bc809d008e462c0e3801f02fe) (ReplayFast.packedGroup 6 0xfc06e8033000e15d4041403f800e009c00489d88043029c00385750b0214b497f81070046042c03d4015800601a400380090cfe03bc32185e121de008400a803f160200bc05c80ed01f22274432889b163a50641d9811c807f1ab40544021805e19fc00380b9024a03b407c804f00be227443280f0802b00bc33f80b901ba0f7407680f9113a213422f4011800e009c00489ca800f00bc05c80dd011e009400380210022005430585d900e603bc31d86490c8e01340428171042e044401f819f03b21d741188201113a0bcc0f7880b030a0242042c02f019e048c5e7404d805e03740478025002a01cc32485d901de0044010800701960c9c1a68217011a11ba008c007011e02e414b80110042001c04781bf005e012407580cd02f22c92010c02f01ba023c0128021052e005404c8072802b008414b80b9000e023c008c04d002a00441dc4021805e001c06e808f004a032c0444007805e037404780250952008407780ed000e02743058111010a048204ec02f01ba023c012802101b6191c07780c1014a129c05980ad033203b425480f5027a01b439781670229001e017800901ba023c012802101b6191c07780c1014a129c00393af01e9001e04780ad02f200640034099856a0202010c02f01ba023c01285d90bc202b40cc813c80130024010808f86ea136a010c009024200bc00480cb01da04c42c3809d06e2008408880650c16023c0568199027a04343be838e811f00bc06580ed011308dc10b4009805e023c06580ed0262161c05c85750722029c37180ab011202641b88021022208dc305808b02a200241ae85f70f4e22045a7866e811300bc05580a70722009c06e80d501d2035c06980890136235c00d8a1a811300bc06a80d70aea498c05583910dc6029c076813106e2008403282370112022c1ae8b4f0bed035e01780e901da02e406e83910dc60df408d80270ade2864992809b147a0dc41d040d5805e02ac0538027017215bc06e80d514e21114081812d1446214404d88bb01e1035601388fb0722034c00d8a78811f00bc06580ed0172037433f80f91136227458e884d10ca03c404e80d5004e15d41c8809b014e498c37180ab00b6125c1be8543011e1e7c47d40d5805e02e4076867f01f2227443280f1013a010401780b901ba04ec0ca80ee81a700cc1c840d180262002019c02f01e6041401940c7a846409204ec3230dc6027202bd06700ad030605680c0816f008c07340af80fe03b47b2409782b6000c06f40938152498a019c12505ad00be0178033018d01ae0168126806700bc0138096805f00bc049802f01b244e40019437016e229c29b80a701a604641c8837d01e600cc29c81eb01a900ce2df8757026d00be01380d1017201ac0a0837501f6040406b91b722a6004c1018129005e0294019807702e202bc23a4141804603dc64740bb8176032209ec7690eca1d1c020413b9f7e0f0401240a38a26148c0ad80030145024606e82b28097012c0484137a4e243bc05681aa826b378c74f8f1d22023ba207ac0ad01e904362f080da81d302e407680e901f243a408640f5814a000c1da80f481830ed405240118182004200ac015002104ce47f8010815f02bc008402180420042097c30726f104b62308010815b0c1c05680108153004418380a8809b013400840a580220c1c0524129860e090c0084127860e093a051c30701460042091c227002104861688010811b02340084045808a0042004c0090021022e0088307011504160828010810f021c00840e7860e039a08fc3fb002104760c9801080ff01fc008411b8dca004203dc011060e01ea08bcbd1002104563c7801082270c1c8ea4111846a004203cc011060e01e2086c90b002101ce1838073002101a6008830700d1019e033801080cb0c1c03280108213051400841039ffa0042030c061002103fe183923881fb3afc00840f9a2b60042078d319002103be00883072579016e02d801081db0aa400840eb854a0042074c6830021038632c801081bb196c00840db860e436c00840d9860e298a06bc30715e503561838a2a81a70c1c47240d1860e2672067c4ad0021033625a8010819712e4008405780ae0042027c04f002102fe25d801081731f0c00840b7860e29a204bc30714cd024e18389d480ef1a14008406b860e2fca02ac6e700210126150801080830124008403f8dd20042019c3071799006e07f83208027043c09d82528023096c0088013012629fa009c30704b600440098a3f14c629f42b7854b118a213406a801b117229ac3978445095e0b544c98a730af214c48d0401b860e096c0088a6314fa004c51f801b01a615bc06a88b90e5e4c5c539899305a9006e066801104b629f40098a3f0a96232c41a8387143a0a74a5882d4802700fc09894a7060e096c008801b14e629f401f809314fe1dc408d874b14c623ac2c380cd06fa0e7c0198a1d012e19845358055076a066400980cb066614a402084e30aba0bfa02ac0cd030e0b5200dc01104b600fc08d874b11d60fd2008c307007e0b54011853f0126096c8a9837d12de46dc0668011003601ac6388999168a01543b885411002137c07980b9016e03b43308c6480d700fc008801b05aa008c29f825b22a60df48db91b3100203cc08080fb03d618bc10180c70cae2d2463484eb0625006e18380230a7e)) (q (ReplayFast.packedGroup 5 0x3a7c004800505fa4a9481282251c650016007800900fa026400e80a5045e04a400a81ab002e00a40028035077d00a677490211d3e01fc0d992870fee1f7401481330386366c018805300e900a603f81b30442016c0b88e9f20424a1c3fa882d009e33e467e813507ee029c06487af2239005e00481cb035615e4007807d01320074052822f025233e467e832d1bc6005c03f808d0122078c09981310342015a00bc02900090056052807d002a02ac0978311026609bc0434015814a01f411080ab025e0c440998037010e09d409a400f80120074052807d025202641178e9f19f233f411180670bc603bc06d8017204616ec322807f011e18ac0d987b1013e01e48a18c1b0226005400780c5014652f409a4009813208dc004401580ca05c417e80c680130074052807d025202641178e9f202e00e40b88cfb19ee0a5c8108083009a088400a8f1d07261fbc3fa909b0e6e20b4027856d07ee0d2c1a487d10fbe226c02a806d0012038ca4e8ee880ab0a5c6cd831b0c16449402a8ee903721c7a04cc01d025201f407680a5042e3d941d98007001601047a8832306de0c72012c0270049001e0038b048123001c2fc408f800e045a017d237005d022607e802e810b0f74017408388aa00ba03dc447005d01ae2b5802e80d3001c4794051800e23d2027c00706ed013622c802e808f0384017403f88ba00ba019c00711ed00b60038a768057001c5374025800e277a010c00714410076003801d002204940cc80d10015004e03f8313001500460088007003a00bc01083b5005a009410f8313004e01f40658583002646dc8a9810f0ab6030c2a78551015e14a46fd8040804b001c01083b5016e1dfc02390b300d60c4418985a70b5a007400991b722a6030c09c807f00a100860108011063a009c5644023800e0072010c007005e0044013807d019603b400a80410042008c1b78001045e0be494b94e11eb5008e1178216804300bc00880ed0196009c03e80150a7e01040118021064e029c07b802b080e137c09f4021805e001c01380ed019601f400a804106de0be400e401582e23d941178e9f05de3eca008d1390017001c53e400984d6078c03f4007805e001c013800b01d20024a1b89e0801700bc065802f0016037401f80248017002c89c80068017004400a800300420bdc15a823700160434019803f86ea001c0138009139900ce003857506fe08dc15a9115004e03b40048019045a130411c81b307c21ccc4e64021805e001c0138125001215bc07888bd10a604b422289d6802b02a40178011002a000c0768021007e0f740198371046e1302019c02f0022005400380030042) (q (ReplayFast.packedGroup 4 0x138c059849300f6038c050806f00e200343eb880b0fee4ac4007822f0982002477b400f9c9e0db4004c0b125b900161c4805100060e4402180a70035000e1c4800a8003008c0048001000a009c00e8051000500260008005002a04c41c8809b00120b5c05386e3007a022c0e085f7074a0a2402c8013056a003c02240038722029ca4484128003001401380010042000400b800501da0dfc013801d0056014400a80b500ee0e4404482d7014e104c30580030175005e1258004800300040118009800a009c09580a7015601443384001800200141bf808b0102029c004809700e608fc0558095002b00940024009800200240d180050026026c0114013803a00142c085750102022c12f80ff0156029c03180db047e02540114009811600240024001800a0dfc2ba9115045e001400e8001003208bc007c005004e008c1dc80b100750006a1b800102d20dfc2ba858102fa17d40bc80bd012e112c28b82b500c201141e081088013007c0114005813208bc26d8005003a02940948009001e1d7418d813f00260dbc02e81ef03b20b741b04013800a010404c805f0025003e00e80a50252003a004c01d014a04a4004800f85e6003c0ec801d014a04a417e8fb0801f007409480a505e639d2004c225027d001600e80a5013204a403e8171045e) (ReplayFast.packedGroup 2 0x46000c00280270aea000493180a900a21972001c005004e000c010400580160e2400340038046000400185750126008c1c4805100d200cc001839100861b8c07985750262161c0248001017e0044002804b005a01ac069852b010a00bc0238867014e21243f28851064217dc08f803f01ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30250 : (runProg 6 (evenMask 217) (s30250,get4 s30250 0) p30250).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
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
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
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
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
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
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h32 h70 h78 h90 h92 h96 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u15 := (R u32 (R u16 (R u8 Z785 8) 16) 32)
  have u12 := (R u32 (R u16 (R u8 Z794 8) 16) 32)
  have u48 := (R u32 (R u16 (R u8 Z797 8) 16) 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s30250 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3503,Z7804,(R u1 Z3 1)⟩,⟨(R Z1064 u22 22),(R (R Z4958 u12 12) u22 22),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u107 Z1818 107),(R (R (R Z5645 u48 48) u90 90) u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),Z7227,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z187,Z3797,Z187,Z187⟩,⟨Z1190,(R (R Z5052 u12 12) u126 126),Z1190,Z1190⟩,⟨Z1996,Z5976,Z1996,Z1996⟩,⟨Z2795,Z7453,Z2795,Z2795⟩⟩,⟨⟨(R u78 Z496 78),(R (R Z4202 u15 15) u90 90),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1327,(R Z5302 u15 15),Z1327,Z1327⟩,⟨(R u43 Z2213 43),Z6678,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,(R Z7588 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R Z930 u90 90),Z4498,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u32 Z1574 32),(R Z5456 u22 22),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6853,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u109 Z3150 109),Z7697,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,Z7839,(R u65 Z28 65)⟩,⟨(R u70 Z1124 70),(R (R Z4977 u12 12) u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1869,(R Z5701 u48 48),Z1869,Z1869⟩,⟨Z2660,Z7259,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1211 8),(R (R Z5214 u15 15) u22 22),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2044,Z6316,Z2044,Z2044⟩,⟨Z2827,Z7480,Z2827,Z2827⟩⟩,⟨⟨Z593,(R Z4250 u15 15),Z593,Z593⟩,⟨Z1398,(R Z5326 u22 22),Z1398,Z1398⟩,⟨(R u107 Z2237 107),Z6782,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2921 113),Z7631,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z971,Z4646,Z971,Z971⟩,⟨Z1616,(R Z5487 u22 22),Z1616,Z1616⟩,⟨(R u49 Z2499 49),Z6877,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3236,(R Z7736 u92 92),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3639,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z4998 u12 12),Z1148,Z1148⟩,⟨Z1888,Z5792,Z1888,Z1888⟩,⟨(R u49 Z2694 49),Z7402,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z345,Z3880,Z345,Z345⟩,⟨Z1258,(R (R Z5235 u15 15) u90 90),Z1258,Z1258⟩,⟨Z2078,Z6472,Z2078,Z2078⟩,⟨Z2843,Z7511,Z2843,Z2843⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4363 u22 22) u126 126),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1466,Z5393,Z1466,Z1466⟩,⟨(R u45 Z2299 45),Z6803,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2999,Z7652,Z2999,Z2999⟩⟩,⟨⟨Z996,Z4718,Z996,Z996⟩,⟨(R u32 (R u16 Z1637 16) 32),(R Z5517 u90 90),(R u32 (R u16 Z1637 16) 32),(R u32 (R u16 Z1637 16) 32)⟩,⟨(R u113 Z2520 113),Z7112,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R u32 Z3273 32),(R Z7768 u92 92),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1173,(R Z5030 u12 12),Z1173,Z1173⟩,⟨(R Z1967 u6 6),(R (R Z5830 u48 48) u126 126),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2757 u22 22),Z7432,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),(R Z4078 u12 12),(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1311,(R Z5257 u15 15),Z1311,Z1311⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6582,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2859,Z7541,Z2859,Z2859⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4442 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1513,(R (R Z5429 u22 22) u126 126),Z1513,Z1513⟩,⟨(R u109 Z2324 109),Z6828,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3095 124),Z7674,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z1019,(R (R Z4936 u12 12) u15 15),Z1019,Z1019⟩,⟨Z1755,(R (R Z5593 u48 48) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2553 113),Z7160,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3393,Z7785,Z3393,Z3393⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3519,Z7808,(R u1 Z9 1)⟩,⟨Z1070,(R (R Z4962 u12 12) u22 22),Z1070,Z1070⟩,⟨Z1833,(R Z5658 u48 48),Z1833,Z1833⟩,⟨Z2626,Z7237,Z2626,Z2626⟩⟩,⟨⟨Z191,Z3811,Z191,Z191⟩,⟨Z1194,(R Z5196 u15 15),Z1194,Z1194⟩,⟨Z2020,Z5994,Z2020,Z2020⟩,⟨Z2808,Z7457,Z2808,Z2808⟩⟩,⟨⟨(R Z509 u90 90),(R Z4210 u15 15),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1362,(R (R Z5308 u15 15) u126 126),Z1362,Z1362⟩,⟨(R u43 Z2224 43),Z6739,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2883,Z7600,Z2883,Z2883⟩⟩,⟨⟨(R Z934 u90 90),Z4512,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u32 Z1581 32),(R (R Z5462 u22 22) u126 126),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2475,Z6857,Z2475,Z2475⟩,⟨Z3171,Z7702,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,Z7844,(R u65 Z32 65)⟩,⟨Z1130,(R (R Z4982 u12 12) u90 90),Z1130,Z1130⟩,⟨Z1875,(R Z5723 u126 126),Z1875,Z1875⟩,⟨(R u124 Z2665 124),Z7264,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3847,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨(R u32 (R u8 Z1221 8) 32),(R (R Z5218 u15 15) u22 22),(R u32 (R u8 Z1221 8) 32),(R u32 (R u8 Z1221 8) 32)⟩,⟨Z2049,Z6334,Z2049,Z2049⟩,⟨Z2831,Z7484,Z2831,Z2831⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4318 u22 22) u90 90),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1404,(R Z5338 u126 126),Z1404,Z1404⟩,⟨(R u107 Z2241 107),Z6787,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2934 113),Z7636,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z983,(R Z4668 u126 126),Z983,Z983⟩,⟨(R Z1620 u96 96),(R (R Z5492 u22 22) u126 126),(R Z1620 u96 96),(R Z1620 u96 96)⟩,⟨(R u113 Z2508 113),Z7070,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3242,(R Z7740 u92 92),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3656,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1154,(R Z5004 u12 12),Z1154,Z1154⟩,⟨(R u45 Z1904 45),(R Z5807 u48 48),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2714 113),Z7408,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3884,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1292,(R (R (R Z5242 u15 15) u48 48) u90 90),Z1292,Z1292⟩,⟨Z2086,Z6482,Z2086,Z2086⟩,⟨Z2847,(R Z7523 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u78 (R u70 Z714 70) 78),Z4392,(R u78 (R u70 Z714 70) 78),(R u78 (R u70 Z714 70) 78)⟩,⟨Z1474,(R (R Z5410 u48 48) u126 126),Z1474,Z1474⟩,⟨(R u45 Z2310 45),Z6812,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z7656,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z1000,(R (R (R Z4922 u12 12) u15 15) u22 22),Z1000,Z1000⟩,⟨(R u32 (R u16 Z1642 16) 32),(R Z5554 u48 48),(R u32 (R u16 Z1642 16) 32),(R u32 (R u16 Z1642 16) 32)⟩,⟨(R u49 Z2524 49),(R Z7128 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3307 124),Z7772,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3713,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1178,(R Z5035 u12 12),Z1178,Z1178⟩,⟨Z1975,(R (R Z5845 u48 48) u126 126),Z1975,Z1975⟩,⟨Z2764,Z7436,Z2764,Z2764⟩⟩,⟨⟨(R u65 Z434 65),(R Z4096 u12 12),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1315,(R (R Z5266 u15 15) u126 126),Z1315,Z1315⟩,⟨Z2176,Z6597,Z2176,Z2176⟩,⟨Z2866,Z7556,Z2866,Z2866⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4450 u48 48) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1517,(R (R Z5437 u22 22) u90 90),Z1517,Z1517⟩,⟨(R u109 Z2328 109),Z6837,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7679,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z1027,(R Z4943 u12 12),Z1027,Z1027⟩,⟨Z1772,(R (R Z5603 u48 48) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2557 113),Z7166,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3412,Z7789,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3540,Z7814,(R u65 Z20 65)⟩,⟨Z1077,(R Z4967 u12 12),Z1077,Z1077⟩,⟨Z1853,Z5681,Z1853,Z1853⟩,⟨Z2647,Z7246,Z2647,Z2647⟩⟩,⟨⟨(R u1 Z206 1),Z3818,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,(R (R Z5203 u15 15) u48 48),Z1198,Z1198⟩,⟨Z2025,Z6012,Z2025,Z2025⟩,⟨Z2816,Z7463,Z2816,Z2816⟩⟩,⟨⟨(R u107 Z547 107),(R Z4228 u15 15),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1371,(R Z5315 u22 22),Z1371,Z1371⟩,⟨(R u107 Z2228 107),Z6746,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2887,Z7604,Z2887,Z2887⟩⟩,⟨⟨Z958,Z4550,Z958,Z958⟩,⟨Z1590,(R Z5477 u22 22),Z1590,Z1590⟩,⟨(R Z2484 u80 80),Z6868,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3181,Z7708,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7848,(R u1 Z38 1)⟩,⟨Z1134,(R (R Z4987 u12 12) u90 90),Z1134,Z1134⟩,⟨Z1879,(R Z5738 u48 48),Z1879,Z1879⟩,⟨(R u124 Z2671 124),Z7281,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3868,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1240,(R Z5223 u15 15),Z1240,Z1240⟩,⟨(R u8 Z2056 8),Z6368,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2835,Z7496,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4346 u22 22),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1410 u92 92),(R (R Z5350 u90 90) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6792,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z2952,(R Z7643 u92 92),Z2952,Z2952⟩⟩,⟨⟨Z988,Z4690,Z988,Z988⟩,⟨Z1624,(R Z5498 u22 22),Z1624,Z1624⟩,⟨(R u113 Z2512 113),Z7086,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3258,(R Z7757 u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1160,(R (R Z5010 u12 12) u126 126),Z1160,Z1160⟩,⟨Z1939,Z5817,Z1939,Z1939⟩,⟨(R u113 Z2725 113),Z7418,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4056 u12 12) u15 15),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R Z1301 u90 90),(R Z5247 u15 15),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R Z2097 u72 72),(R Z6534 u92 92),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2851,Z7531,Z2851,Z2851⟩⟩,⟨⟨Z764,Z4408,Z764,Z764⟩,⟨Z1488,(R Z5419 u22 22),Z1488,Z1488⟩,⟨(R u109 Z2315 109),(R Z6819 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u107 Z3042 107),Z7661,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z1004,(R (R Z4926 u12 12) u15 15),Z1004,Z1004⟩,⟨(R u32 Z1647 32),(R Z5570 u126 126),(R u32 Z1647 32),(R u32 Z1647 32)⟩,⟨(R u49 Z2529 49),Z7139,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3321,Z7776,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3737,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1182,(R Z5041 u12 12),Z1182,Z1182⟩,⟨Z1981,(R (R Z5855 u48 48) u126 126),Z1981,Z1981⟩,⟨Z2776,(R Z7444 u92 92),Z2776,Z2776⟩⟩,⟨⟨Z455,(R Z4108 u12 12),Z455,Z455⟩,⟨Z1319,(R Z5286 u15 15),Z1319,Z1319⟩,⟨Z2195,Z6612,Z2195,Z2195⟩,⟨Z2870,Z7567,Z2870,Z2870⟩⟩,⟨⟨Z883,(R (R Z4462 u90 90) u126 126),Z883,Z883⟩,⟨(R u32 Z1523 32),(R Z5443 u22 22),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u109 Z2356 109),(R Z6843 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u45 Z3108 45),Z7684,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z4947 u12 12) u48 48),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1779,(R Z5626 u90 90),Z1779,Z1779⟩,⟨(R u49 Z2579 49),(R Z7192 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3489,Z7793,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3557,Z7833,(R u65 Z24 65)⟩,⟨Z1091,(R Z4972 u12 12),Z1091,Z1091⟩,⟨Z1863,(R Z5693 u48 48),Z1863,Z1863⟩,⟨(R Z2652 u60 60),(R Z7251 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3825,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R u32 Z1206 32),(R (R Z5208 u15 15) u22 22),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2035,Z6302,Z2035,Z2035⟩,⟨Z2820,Z7475,Z2820,Z2820⟩⟩,⟨⟨(R u107 Z556 107),(R Z4238 u15 15),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1382,(R Z5321 u22 22),Z1382,Z1382⟩,⟨(R u107 Z2233 107),Z6763,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2891,Z7619,Z2891,Z2891⟩⟩,⟨⟨Z967,Z4626,Z967,Z967⟩,⟨Z1612,(R Z5482 u22 22),Z1612,Z1612⟩,⟨(R u49 Z2491 49),Z6872,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3220,Z7732,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3632,Z7852,(R u1 Z45 1)⟩,⟨(R u70 Z1138 70),(R Z4993 u12 12),(R u70 Z1138 70),(R u70 Z1138 70)⟩,⟨Z1884,Z5749,Z1884,Z1884⟩,⟨Z2677,Z7292,Z2677,Z2677⟩⟩,⟨⟨Z341,Z3876,Z341,Z341⟩,⟨(R (R Z1251 u72 72) u96 96),(R (R Z5230 u15 15) u48 48),(R (R Z1251 u72 72) u96 96),(R (R Z1251 u72 72) u96 96)⟩,⟨(R u8 Z2065 8),(R Z6456 u92 92),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2839,Z7503,Z2839,Z2839⟩⟩,⟨⟨(R u109 Z657 109),(R Z4354 u22 22),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1415,(R Z5368 u48 48),Z1415,Z1415⟩,⟨(R u107 Z2275 107),Z6797,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R Z2972 u60 60),(R Z7648 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z992,(R (R Z4702 u48 48) u126 126),Z992,Z992⟩,⟨(R u32 (R u16 Z1631 16) 32),(R (R Z5504 u22 22) u126 126),(R u32 (R u16 Z1631 16) 32),(R u32 (R u16 Z1631 16) 32)⟩,⟨(R u113 Z2516 113),Z7106,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3263,(R Z7762 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3683,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1164,(R (R Z5024 u12 12) u48 48),Z1164,Z1164⟩,⟨Z1960,Z5824,Z1960,Z1960⟩,⟨Z2746,Z7425,Z2746,Z2746⟩⟩,⟨⟨(R u8 Z363 8),(R Z4068 u12 12),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1306,(R Z5252 u15 15),Z1306,Z1306⟩,⟨(R Z2101 u72 72),Z6572,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2855,Z7535,Z2855,Z2855⟩⟩,⟨⟨(R Z774 u80 80),(R Z4422 u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1498,(R Z5424 u22 22),Z1498,Z1498⟩,⟨(R u109 Z2320 109),Z6823,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 Z3080 124),Z7666,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z1008,(R (R Z4931 u12 12) u15 15),Z1008,Z1008⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5580 u48 48),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2549 113),Z7143,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3328,Z7781,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z176,Z3773,Z176,Z176⟩,⟨Z1186,(R Z5046 u12 12),Z1186,Z1186⟩,⟨(R u70 Z1987 70),(R Z5865 u48 48),(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R Z2784 u126 126),(R Z7449 u92 92),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R Z4116 u12 12) u126 126),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1323,(R (R Z5296 u15 15) u126 126),Z1323,Z1323⟩,⟨Z2203,Z6670,Z2203,Z2203⟩,⟨Z2875,Z7572,Z2875,Z2875⟩⟩,⟨⟨Z907,Z4470,Z907,Z907⟩,⟨(R u78 Z1553 78),(R Z5448 u22 22),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6849,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u45 Z3121 45),(R Z7689 u92 92),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z1040 u92 92),(R (R Z4952 u12 12) u22 22),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1784,(R (R Z5633 u48 48) u90 90),Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z7197,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3496,Z7797,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7805,(R u1 Z4 1)⟩,⟨(R Z1065 u22 22),(R (R Z4959 u12 12) u22 22),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨(R u107 Z1819 107),(R (R Z5646 u48 48) u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z7228 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3799,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1191,(R Z5053 u12 12),Z1191,Z1191⟩,⟨Z2006,Z5982,Z2006,Z2006⟩,⟨Z2796,Z7454,Z2796,Z2796⟩⟩,⟨⟨(R u78 Z498 78),(R (R Z4204 u15 15) u90 90),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1330,(R (R Z5303 u15 15) u48 48),Z1330,Z1330⟩,⟨(R u43 Z2214 43),Z6690,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2880,Z7597,Z2880,Z2880⟩⟩,⟨⟨(R Z931 u90 90),Z4500,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u32 Z1576 32),(R Z5457 u22 22),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6854,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u109 Z3151 109),Z7698,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3581,Z7841,(R u65 Z29 65)⟩,⟨Z1125,(R Z4978 u12 12),Z1125,Z1125⟩,⟨Z1870,(R Z5703 u126 126),Z1870,Z1870⟩,⟨Z2661,Z7260,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z233 65),Z3831,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 (R u8 Z1218 8) 32),(R (R Z5215 u15 15) u22 22),(R u32 (R u8 Z1218 8) 32),(R u32 (R u8 Z1218 8) 32)⟩,⟨Z2046,Z6318,Z2046,Z2046⟩,⟨Z2828,Z7481,Z2828,Z2828⟩⟩,⟨⟨Z606,(R Z4252 u15 15),Z606,Z606⟩,⟨Z1399,(R Z5327 u90 90),Z1399,Z1399⟩,⟨(R u107 Z2238 107),(R Z6783 u92 92),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2924 113),Z7632,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z979,Z4648,Z979,Z979⟩,⟨Z1617,(R Z5488 u22 22),Z1617,Z1617⟩,⟨(R u49 Z2505 49),Z6879,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3238,(R Z7737 u92 92),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3641,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1149,(R (R Z5000 u12 12) u126 126),Z1149,Z1149⟩,⟨Z1889,(R Z5797 u48 48),Z1889,Z1889⟩,⟨(R u113 Z2708 113),Z7403,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z346,Z3881,Z346,Z346⟩,⟨Z1276,(R (R Z5236 u15 15) u90 90),Z1276,Z1276⟩,⟨Z2080,Z6474,Z2080,Z2080⟩,⟨Z2844,(R Z7512 u92 92),Z2844,Z2844⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),(R (R Z4364 u22 22) u126 126),(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1467,(R Z5398 u48 48),Z1467,Z1467⟩,⟨(R u45 Z2300 45),Z6805,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3018 43),Z7653,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z997,Z4720,Z997,Z997⟩,⟨(R u32 Z1638 32),(R Z5527 u48 48),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u113 Z2521 113),Z7114,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u32 Z3279 32),Z7769,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,(R (R Z5031 u12 12) u48 48),Z1175,Z1175⟩,⟨(R Z1969 u6 6),(R Z5831 u48 48),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2758 u22 22),Z7433,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u8 (R Z376 u6 6) 8),(R Z4086 u12 12),(R u8 (R Z376 u6 6) 8),(R u8 (R Z376 u6 6) 8)⟩,⟨Z1312,(R Z5262 u15 15),Z1312,Z1312⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6586,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2860,Z7552,Z2860,Z2860⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4444 u90 90),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1514,(R Z5430 u22 22),Z1514,Z1514⟩,⟨(R u109 Z2325 109),Z6830,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z3099 124),Z7675,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z1021,(R (R Z4937 u12 12) u22 22),Z1021,Z1021⟩,⟨Z1756,(R Z5594 u90 90),Z1756,Z1756⟩,⟨(R u113 Z2554 113),Z7162,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3394,Z7786,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3521,Z7809,(R u1 Z12 1)⟩,⟨Z1071,(R (R (R Z4964 u12 12) u22 22) u126 126),Z1071,Z1071⟩,⟨Z1837,Z5659,Z1837,Z1837⟩,⟨Z2628,(R Z7238 u92 92),Z2628,Z2628⟩⟩,⟨⟨(R Z192 u72 72),Z3813,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1195,(R Z5197 u15 15),Z1195,Z1195⟩,⟨Z2021,Z6000,Z2021,Z2021⟩,⟨Z2809,Z7458,Z2809,Z2809⟩⟩,⟨⟨Z512,(R Z4212 u15 15),Z512,Z512⟩,⟨Z1365,(R Z5309 u15 15),Z1365,Z1365⟩,⟨(R u43 Z2225 43),Z6742,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2884,Z7601,Z2884,Z2884⟩⟩,⟨⟨Z936,(R Z4534 u48 48),Z936,Z936⟩,⟨Z1583,(R Z5463 u22 22),Z1583,Z1583⟩,⟨Z2478,Z6858,Z2478,Z2478⟩,⟨Z3173,Z7703,Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3599,Z7845,(R u65 Z34 65)⟩,⟨(R u70 Z1131 70),(R (R Z4983 u12 12) u90 90),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1876,Z5726,Z1876,Z1876⟩,⟨Z2666,Z7269,Z2666,Z2666⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3854,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1228,(R (R (R Z5220 u15 15) u22 22) u126 126),Z1228,Z1228⟩,⟨Z2050,Z6342,Z2050,Z2050⟩,⟨Z2832,Z7485,Z2832,Z2832⟩⟩,⟨⟨(R Z615 u92 92),(R Z4322 u22 22),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1407 u92 92),(R Z5340 u90 90),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2244 43),Z6788,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u113 Z2937 113),Z7638,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z984,Z4672,Z984,Z984⟩,⟨(R Z1621 u96 96),(R Z5493 u22 22),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u113 Z2509 113),Z7073,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3246,(R Z7747 u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3658,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1155,(R Z5005 u12 12),Z1155,Z1155⟩,⟨(R u109 Z1918 109),(R (R Z5809 u48 48) u126 126),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2718 113),Z7410,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z350 u72 72),Z3886,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨Z1293,(R (R Z5243 u15 15) u90 90),Z1293,Z1293⟩,⟨Z2087,Z6502,Z2087,Z2087⟩,⟨Z2848,(R Z7525 u92 92),Z2848,Z2848⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4400,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1475,(R Z5411 u48 48),Z1475,Z1475⟩,⟨(R u45 Z2311 45),Z6813,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7657,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z1001,(R (R Z4923 u12 12) u15 15),Z1001,Z1001⟩,⟨(R u32 Z1643 32),Z5560,(R u32 Z1643 32),(R u32 Z1643 32)⟩,⟨(R u49 Z2525 49),(R Z7129 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R (R Z3314 u96 96) u126 126),Z7773,(R (R Z3314 u96 96) u126 126),(R (R Z3314 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨Z139,Z3716,Z139,Z139⟩,⟨Z1179,(R (R Z5037 u12 12) u48 48),Z1179,Z1179⟩,⟨(R u70 Z1976 70),(R Z5846 u48 48),(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨Z2770,Z7441,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4102 u12 12) u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1316,(R Z5267 u15 15),Z1316,Z1316⟩,⟨Z2177,Z6598,Z2177,Z2177⟩,⟨Z2867,Z7558,Z2867,Z2867⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4452 u48 48) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1518,(R (R (R Z5438 u22 22) u48 48) u90 90),Z1518,Z1518⟩,⟨(R u45 Z2334 45),(R Z6839 u92 92),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u124 (R Z3103 u92 92) 124),Z7680,(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z1028,(R Z4944 u12 12),Z1028,Z1028⟩,⟨Z1773,(R (R Z5606 u90 90) u126 126),Z1773,Z1773⟩,⟨(R u113 Z2558 113),Z7169,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3413,Z7790,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3543,Z7815,(R u65 Z21 65)⟩,⟨Z1082,(R Z4968 u12 12),Z1082,Z1082⟩,⟨Z1856,(R Z5682 u48 48),Z1856,Z1856⟩,⟨(R Z2649 u60 60),Z7247,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z211 1),Z3820,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1199,(R Z5204 u15 15),Z1199,Z1199⟩,⟨Z2026,Z6134,Z2026,Z2026⟩,⟨Z2817,Z7466,Z2817,Z2817⟩⟩,⟨⟨(R u107 Z548 107),(R Z4232 u15 15),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1374,(R Z5318 u22 22),Z1374,Z1374⟩,⟨(R u107 Z2229 107),Z6747,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2888,Z7608,Z2888,Z2888⟩⟩,⟨⟨Z959,Z4552,Z959,Z959⟩,⟨Z1609,(R (R Z5479 u22 22) u126 126),Z1609,Z1609⟩,⟨(R Z2485 u80 80),Z6869,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3182,Z7710,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,Z7849,(R u1 Z39 1)⟩,⟨(R u70 Z1135 70),(R (R (R Z4989 u12 12) u90 90) u126 126),(R u70 Z1135 70),(R u70 Z1135 70)⟩,⟨Z1880,(R Z5743 u48 48),Z1880,Z1880⟩,⟨(R u124 Z2672 124),Z7282,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R (R Z1248 u72 72) u96 96),(R Z5224 u15 15),(R (R Z1248 u72 72) u96 96),(R (R Z1248 u72 72) u96 96)⟩,⟨(R u8 Z2059 8),Z6370,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2836,Z7500,Z2836,Z2836⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4348 u22 22),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1411 u92 92),(R Z5351 u90 90),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2272 107),Z6793,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2965,(R Z7644 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z989,Z4692,Z989,Z989⟩,⟨(R u32 (R u16 Z1628 16) 32),(R (R Z5499 u22 22) u48 48),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨(R u113 Z2513 113),Z7089,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3260,(R Z7758 u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1161,(R Z5011 u12 12),Z1161,Z1161⟩,⟨Z1943,(R Z5818 u48 48),Z1943,Z1943⟩,⟨(R u113 Z2726 113),Z7422,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4062 u12 12) u22 22),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1302 u90 90),(R Z5249 u15 15),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2098 u72 72),(R Z6538 u92 92),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2852,Z7532,Z2852,Z2852⟩⟩,⟨⟨Z767,(R Z4414 u126 126),Z767,Z767⟩,⟨Z1489,(R Z5420 u22 22),Z1489,Z1489⟩,⟨(R u109 Z2316 109),Z6820,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u107 Z3044 107),Z7662,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z1005,(R (R Z4928 u12 12) u15 15),Z1005,Z1005⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5572 u48 48),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2530 49),Z7140,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3322,Z7777,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3756,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1183,(R (R Z5042 u12 12) u48 48),Z1183,Z1183⟩,⟨(R u70 Z1982 70),(R Z5856 u48 48),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨Z2779,(R Z7445 u92 92),Z2779,Z2779⟩⟩,⟨⟨Z459,(R (R Z4113 u12 12) u126 126),Z459,Z459⟩,⟨Z1320,(R (R Z5287 u15 15) u48 48),Z1320,Z1320⟩,⟨Z2196,Z6624,Z2196,Z2196⟩,⟨Z2872,(R Z7568 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R Z904 u22 22),(R (R Z4464 u90 90) u126 126),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1526,(R Z5445 u22 22),Z1526,Z1526⟩,⟨(R u109 Z2357 109),(R Z6845 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u45 Z3115 45),Z7686,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4948 u12 12),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1780,(R (R Z5627 u48 48) u90 90),Z1780,Z1780⟩,⟨(R u49 Z2588 49),Z7193,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,Z7794,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3559,Z7834,(R u65 Z25 65)⟩,⟨Z1093,(R Z4973 u12 12),Z1093,Z1093⟩,⟨Z1864,Z5694,Z1864,Z1864⟩,⟨(R Z2653 u60 60),(R Z7255 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3826,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u8 Z1207 8),(R (R (R Z5209 u15 15) u22 22) u90 90),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2038,Z6304,Z2038,Z2038⟩,⟨Z2821,Z7476,Z2821,Z2821⟩⟩,⟨⟨(R u107 Z557 107),(R Z4240 u15 15),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1383,(R (R Z5322 u22 22) u48 48),Z1383,Z1383⟩,⟨(R u107 Z2234 107),Z6779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2892,Z7620,Z2892,Z2892⟩⟩,⟨⟨Z968,Z4628,Z968,Z968⟩,⟨Z1613,(R (R Z5483 u22 22) u48 48),Z1613,Z1613⟩,⟨(R u49 Z2492 49),Z6873,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3232,(R Z7733 u92 92),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3633,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u70 Z1140 70),(R Z4994 u12 12),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1885,Z5789,Z1885,Z1885⟩,⟨Z2681,Z7398,Z2681,Z2681⟩⟩,⟨⟨Z342,Z3877,Z342,Z342⟩,⟨(R (R Z1252 u72 72) u96 96),(R Z5231 u15 15),(R (R Z1252 u72 72) u96 96),(R (R Z1252 u72 72) u96 96)⟩,⟨(R u8 Z2068 8),Z6458,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2840,Z7504,Z2840,Z2840⟩⟩,⟨⟨(R u109 Z659 109),(R Z4356 u22 22),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u32 Z1418 32),(R Z5385 u48 48),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6798,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z2975 124),(R Z7649 u92 92),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z993,(R (R Z4704 u48 48) u126 126),Z993,Z993⟩,⟨(R u32 Z1632 32),(R Z5505 u22 22),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u113 Z2517 113),Z7107,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3264,(R Z7763 u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3684,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1165,(R (R Z5027 u12 12) u126 126),Z1165,Z1165⟩,⟨Z1964,(R Z5826 u126 126),Z1964,Z1964⟩,⟨Z2748,Z7426,Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R Z4070 u12 12) u90 90),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1308,(R (R Z5253 u15 15) u48 48),Z1308,Z1308⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6574,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2856,Z7536,Z2856,Z2856⟩⟩,⟨⟨(R Z775 u80 80),(R Z4424 u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1503,(R Z5425 u22 22),Z1503,Z1503⟩,⟨(R u109 Z2321 109),Z6824,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 Z3083 124),Z7667,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z1009,(R (R (R Z4932 u12 12) u15 15) u48 48),Z1009,Z1009⟩,⟨Z1731,Z5583,Z1731,Z1731⟩,⟨(R u113 Z2550 113),Z7144,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3337,Z7782,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z177,Z3793,Z177,Z177⟩,⟨Z1187,(R (R Z5047 u12 12) u48 48),Z1187,Z1187⟩,⟨(R u70 Z1988 70),(R (R Z5868 u48 48) u126 126),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨(R Z2785 u126 126),(R Z7450 u92 92),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u78 Z486 78),(R Z4118 u12 12),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1324,(R (R Z5298 u15 15) u48 48),Z1324,Z1324⟩,⟨Z2204,Z6671,Z2204,Z2204⟩,⟨Z2876,Z7577,Z2876,Z2876⟩⟩,⟨⟨(R Z908 u22 22),Z4488,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R Z5449 u22 22) u48 48),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6850,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u109 Z3143 109),(R Z7694 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z1041 u92 92),(R (R (R Z4953 u12 12) u22 22) u90 90),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z5636 u90 90) u126 126),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z7200,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3498,Z7798,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3506,Z7806,(R u1 Z5 1)⟩,⟨(R Z1067 u22 22),(R (R Z4960 u12 12) u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1827 107),(R (R Z5648 u90 90) u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),Z7229,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3800,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1192,(R (R Z5056 u12 12) u126 126),Z1192,Z1192⟩,⟨Z2017,Z5984,Z2017,Z2017⟩,⟨Z2797,Z7455,Z2797,Z2797⟩⟩,⟨⟨Z500,(R Z4206 u15 15),Z500,Z500⟩,⟨Z1360,(R (R (R Z5305 u15 15) u48 48) u126 126),Z1360,Z1360⟩,⟨(R u43 Z2222 43),Z6733,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2881,Z7598,Z2881,Z2881⟩⟩,⟨⟨Z932,(R Z4506 u126 126),Z932,Z932⟩,⟨(R u32 Z1577 32),(R (R Z5459 u22 22) u48 48),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6855,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3153 u126 126),Z7699,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3585,Z7842,(R u65 Z30 65)⟩,⟨(R u70 Z1127 70),(R (R Z4979 u12 12) u90 90),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1873,Z5704,Z1873,Z1873⟩,⟨(R u124 Z2662 124),Z7261,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3842,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u32 Z1219 32),(R (R Z5216 u15 15) u22 22),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2047,Z6320,Z2047,Z2047⟩,⟨Z2829,Z7482,Z2829,Z2829⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z4294 u48 48),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1401,(R Z5335 u48 48),Z1401,Z1401⟩,⟨(R u107 Z2239 107),Z6784,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),(R Z7633 u92 92),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z980,Z4652,Z980,Z980⟩,⟨Z1618,(R (R Z5489 u22 22) u48 48),Z1618,Z1618⟩,⟨(R u113 Z2506 113),Z6880,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3239,(R Z7738 u92 92),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3652,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1151,(R Z5001 u12 12),Z1151,Z1151⟩,⟨(R u45 Z1892 45),Z5798,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),Z7405,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3882,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1278,(R (R Z5239 u15 15) u90 90),Z1278,Z1278⟩,⟨Z2081,Z6476,Z2081,Z2081⟩,⟨Z2845,Z7521,Z2845,Z2845⟩⟩,⟨⟨(R u78 Z703 78),Z4378,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1468,(R Z5403 u48 48),Z1468,Z1468⟩,⟨(R u45 Z2301 45),Z6806,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7654,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z998,(R Z4730 u126 126),Z998,Z998⟩,⟨(R u32 (R u16 Z1639 16) 32),Z5528,(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨Z2522,Z7116,Z2522,Z2522⟩,⟨(R u124 Z3295 124),Z7770,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1176,(R Z5032 u12 12),Z1176,Z1176⟩,⟨Z1970,(R Z5838 u48 48),Z1970,Z1970⟩,⟨(R Z2759 u22 22),(R Z7434 u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z406,(R Z4090 u12 12),Z406,Z406⟩,⟨Z1313,(R (R Z5263 u15 15) u48 48),Z1313,Z1313⟩,⟨Z2155,Z6588,Z2155,Z2155⟩,⟨Z2864,Z7553,Z2864,Z2864⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4446 u90 90),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1515,(R (R Z5431 u22 22) u90 90),Z1515,Z1515⟩,⟨(R u109 Z2326 109),Z6833,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R Z3100 u92 92) 124),Z7677,(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨Z1022,(R Z4938 u12 12),Z1022,Z1022⟩,⟨Z1768,(R (R Z5596 u90 90) u126 126),Z1768,Z1768⟩,⟨(R u113 Z2555 113),Z7163,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3395,Z7787,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3522,Z7811,(R u1 Z18 1)⟩,⟨Z1072,(R (R Z4965 u12 12) u22 22),Z1072,Z1072⟩,⟨Z1849,(R Z5675 u48 48),Z1849,Z1849⟩,⟨Z2634,Z7239,Z2634,Z2634⟩⟩,⟨⟨(R Z193 u72 72),Z3816,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1196,(R Z5200 u15 15),Z1196,Z1196⟩,⟨Z2022,Z6006,Z2022,Z2022⟩,⟨Z2810,Z7459,Z2810,Z2810⟩⟩,⟨⟨(R u107 Z542 107),(R Z4220 u15 15),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1368,(R (R Z5312 u15 15) u126 126),Z1368,Z1368⟩,⟨(R u107 Z2226 107),Z6744,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2885,Z7602,Z2885,Z2885⟩⟩,⟨⟨Z941,(R Z4536 u48 48),Z941,Z941⟩,⟨Z1585,(R Z5474 u22 22),Z1585,Z1585⟩,⟨Z2482,Z6862,Z2482,Z2482⟩,⟨Z3176,Z7704,Z3176,Z3176⟩⟩⟩,⟨⟨⟨Z35,Z3602,Z7846,Z35⟩,⟨Z1132,(R (R Z4984 u12 12) u90 90),Z1132,Z1132⟩,⟨Z1877,(R Z5727 u48 48),Z1877,Z1877⟩,⟨(R u124 Z2668 124),Z7271,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3861,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1231,(R (R Z5221 u15 15) u22 22),Z1231,Z1231⟩,⟨Z2052,Z6354,Z2052,Z2052⟩,⟨Z2833,Z7488,Z2833,Z2833⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4334 u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1408 u92 92),(R Z5344 u90 90),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2269 107),Z6790,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2942,Z7641,Z2942,Z2942⟩⟩,⟨⟨Z985,(R Z4674 u48 48),Z985,Z985⟩,⟨(R Z1622 u96 96),(R (R Z5494 u22 22) u48 48),(R Z1622 u96 96),(R Z1622 u96 96)⟩,⟨(R u113 Z2510 113),Z7076,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3252,(R Z7754 u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3672,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1158,(R (R Z5007 u12 12) u48 48),Z1158,Z1158⟩,⟨(R u109 Z1930 109),(R Z5810 u48 48),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2719 113),Z7414,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z351 u72 72),(R Z3967 u126 126),(R Z351 u72 72),(R Z351 u72 72)⟩,⟨Z1296,(R (R (R Z5245 u15 15) u90 90) u126 126),Z1296,Z1296⟩,⟨Z2089,Z6504,Z2089,Z2089⟩,⟨Z2849,(R Z7526 u92 92),Z2849,Z2849⟩⟩,⟨⟨(R u78 (R u70 Z717 70) 78),(R Z4402 u48 48),(R u78 (R u70 Z717 70) 78),(R u78 (R u70 Z717 70) 78)⟩,⟨Z1477,Z5414,Z1477,Z1477⟩,⟨(R u45 Z2312 45),Z6817,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3037 107),Z7658,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z1002,(R (R (R Z4924 u12 12) u15 15) u90 90),Z1002,Z1002⟩,⟨(R u32 (R u16 Z1644 16) 32),(R Z5561 u48 48),(R u32 (R u16 Z1644 16) 32),(R u32 (R u16 Z1644 16) 32)⟩,⟨(R u49 Z2526 49),Z7137,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3318,Z7774,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3719,Z141,Z141⟩,⟨Z1180,(R Z5038 u12 12),Z1180,Z1180⟩,⟨(R u70 Z1979 70),(R Z5852 u126 126),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨Z2772,Z7442,Z2772,Z2772⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4104 u12 12) u48 48),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1317,(R (R Z5280 u15 15) u48 48),Z1317,Z1317⟩,⟨Z2178,Z6599,Z2178,Z2178⟩,⟨Z2868,Z7560,Z2868,Z2868⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4454 u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1519,(R (R (R Z5441 u22 22) u90 90) u126 126),Z1519,Z1519⟩,⟨(R u45 Z2335 45),(R Z6840 u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u124 (R Z3104 u92 92) 124),Z7681,(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z1031,(R Z4945 u12 12),Z1031,Z1031⟩,⟨Z1774,(R (R Z5620 u48 48) u90 90),Z1774,Z1774⟩,⟨Z2574,Z7190,Z2574,Z2574⟩,⟨Z3417,Z7791,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3553,Z7816,(R u65 Z22 65)⟩,⟨Z1083,(R Z4970 u12 12),Z1083,Z1083⟩,⟨Z1859,Z5683,Z1859,Z1859⟩,⟨(R Z2650 u60 60),(R Z7248 u92 92),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z213 1),Z3821,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1200,(R (R Z5206 u15 15) u126 126),Z1200,Z1200⟩,⟨Z2029,Z6136,Z2029,Z2029⟩,⟨Z2818,Z7467,Z2818,Z2818⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4234 u15 15) u48 48),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1377,(R Z5319 u22 22),Z1377,Z1377⟩,⟨(R u107 Z2230 107),Z6752,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2889,Z7611,Z2889,Z2889⟩⟩,⟨⟨Z960,(R Z4602 u48 48),Z960,Z960⟩,⟨Z1610,(R Z5480 u22 22),Z1610,Z1610⟩,⟨(R Z2486 u80 80),Z6870,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3184,Z7711,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7850,(R u1 Z43 1)⟩,⟨Z1136,(R (R Z4990 u12 12) u90 90),Z1136,Z1136⟩,⟨Z1882,(R (R Z5745 u48 48) u126 126),Z1882,Z1882⟩,⟨Z2673,Z7285,Z2673,Z2673⟩⟩,⟨⟨(R u8 Z310 8),Z3874,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1249 u96 96),(R Z5226 u15 15),(R Z1249 u96 96),(R Z1249 u96 96)⟩,⟨Z2061,Z6372,Z2061,Z2061⟩,⟨Z2837,Z7501,Z2837,Z2837⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4350 u22 22) u48 48),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1412,(R Z5358 u48 48),Z1412,Z1412⟩,⟨(R u107 Z2273 107),Z6794,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z2968 u60 60),(R Z7646 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z990,(R Z4694 u48 48),Z990,Z990⟩,⟨(R u32 Z1629 32),(R (R (R Z5501 u22 22) u48 48) u126 126),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u113 Z2514 113),Z7098,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3261,(R Z7759 u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1162,(R Z5021 u12 12),Z1162,Z1162⟩,⟨Z1949,Z5819,Z1949,Z1949⟩,⟨Z2731,Z7423,Z2731,Z2731⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R (R Z4064 u12 12) u22 22),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R Z1304 u90 90),(R Z5250 u15 15),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R Z2099 u72 72),(R Z6540 u92 92),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2853,Z7533,Z2853,Z2853⟩⟩,⟨⟨(R Z772 u80 80),(R Z4416 u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1493,(R Z5422 u22 22),Z1493,Z1493⟩,⟨(R u109 Z2317 109),Z6821,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u107 Z3045 107),Z7663,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z1006,(R (R Z4929 u12 12) u15 15),Z1006,Z1006⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5577 u48 48),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2531 49),Z7141,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3324,Z7778,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3763,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1184,(R Z5043 u12 12),Z1184,Z1184⟩,⟨(R u70 Z1984 70),Z5859,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2781 u126 126),(R Z7447 u92 92),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4114 u12 12) u126 126),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1321,(R Z5291 u15 15),Z1321,Z1321⟩,⟨Z2201,Z6628,Z2201,Z2201⟩,⟨Z2873,Z7569,Z2873,Z2873⟩⟩,⟨⟨(R Z905 u22 22),(R Z4466 u90 90),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u32 Z1532 32),(R Z5446 u22 22),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6847 u92 92),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u45 Z3117 45),Z7687,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1038,(R (R Z4950 u12 12) u126 126),Z1038,Z1038⟩,⟨Z1781,(R (R Z5630 u90 90) u126 126),Z1781,Z1781⟩,⟨(R u49 Z2590 49),Z7194,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3493,Z7795,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3563,Z7836,(R u65 Z26 65)⟩,⟨Z1094,(R (R Z4974 u12 12) u48 48),Z1094,Z1094⟩,⟨Z1866,(R Z5698 u48 48),Z1866,Z1866⟩,⟨(R Z2654 u60 60),(R Z7256 u92 92),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3827,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u32 (R u8 Z1209 8) 32),(R (R Z5210 u15 15) u22 22),(R u32 (R u8 Z1209 8) 32),(R u32 (R u8 Z1209 8) 32)⟩,⟨Z2041,(R Z6312 u92 92),Z2041,Z2041⟩,⟨Z2822,Z7477,Z2822,Z2822⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4246 u15 15) u126 126),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1385,(R Z5323 u22 22),Z1385,Z1385⟩,⟨(R u107 Z2235 107),Z6780,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2893,Z7622,Z2893,Z2893⟩⟩,⟨⟨Z969,(R Z4630 u48 48),Z969,Z969⟩,⟨Z1614,(R Z5484 u22 22),Z1614,Z1614⟩,⟨(R u49 Z2495 49),Z6874,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3234,(R Z7734 u92 92),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3635,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u70 Z1141 70),(R Z4995 u12 12),(R u70 Z1141 70),(R u70 Z1141 70)⟩,⟨Z1886,Z5790,Z1886,Z1886⟩,⟨(R u49 Z2682 49),Z7399,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z343,Z3878,Z343,Z343⟩,⟨(R (R Z1253 u72 72) u96 96),(R (R Z5233 u15 15) u126 126),(R (R Z1253 u72 72) u96 96),(R (R Z1253 u72 72) u96 96)⟩,⟨Z2076,Z6460,Z2076,Z2076⟩,⟨Z2841,Z7506,Z2841,Z2841⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4361 u22 22) u126 126),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u32 Z1424 32),Z5391,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u107 Z2277 107),Z6800,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z2986 124),(R Z7650 u92 92),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z994,(R Z4706 u48 48),Z994,Z994⟩,⟨(R u32 (R u16 Z1633 16) 32),(R (R Z5508 u22 22) u126 126),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨(R u113 Z2518 113),(R Z7108 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3266,(R Z7764 u92 92),Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3686,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1166,(R Z5028 u12 12),Z1166,Z1166⟩,⟨(R Z1965 u6 6),Z5827,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2751,Z7428,Z2751,Z2751⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4074 u12 12),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨Z1309,(R Z5254 u15 15),Z1309,Z1309⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6578,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2857,Z7537,Z2857,Z2857⟩⟩,⟨⟨Z776,(R Z4434 u90 90),Z776,Z776⟩,⟨Z1506,(R (R Z5426 u22 22) u48 48),Z1506,Z1506⟩,⟨(R u109 Z2322 109),Z6825,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u124 Z3089 124),Z7671,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z1016,(R (R Z4933 u12 12) u15 15),Z1016,Z1016⟩,⟨Z1742,(R Z5586 u126 126),Z1742,Z1742⟩,⟨(R u113 Z2551 113),Z7158,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3357,Z7783,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z181,Z3794,Z181,Z181⟩,⟨Z1188,(R (R (R Z5049 u12 12) u48 48) u126 126),Z1188,Z1188⟩,⟨(R u70 Z1989 70),(R Z5871 u126 126),(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨(R Z2786 u126 126),(R Z7451 u92 92),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z489,(R Z4120 u12 12),Z489,Z489⟩,⟨Z1325,(R Z5299 u15 15),Z1325,Z1325⟩,⟨Z2206,Z6672,Z2206,Z2206⟩,⟨Z2877,Z7584,Z2877,Z2877⟩⟩,⟨⟨Z921,(R Z4494 u48 48),Z921,Z921⟩,⟨Z1572,(R (R Z5452 u22 22) u126 126),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6851,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u109 Z3145 109),(R Z7695 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1042,(R (R Z4954 u12 12) u22 22),Z1042,Z1042⟩,⟨(R u43 Z1801 43),(R (R Z5638 u48 48) u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2604 113),Z7201,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3500,Z7800,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3517,Z7807,(R u1 Z8 1)⟩,⟨Z1068,(R (R (R Z4961 u12 12) u22 22) u48 48),Z1068,Z1068⟩,⟨(R u107 Z1828 107),(R (R Z5652 u90 90) u126 126),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),Z7232,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3810,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1193,(R (R Z5193 u15 15) u22 22),Z1193,Z1193⟩,⟨Z2018,(R Z5992 u92 92),Z2018,Z2018⟩,⟨Z2807,Z7456,Z2807,Z2807⟩⟩,⟨⟨(R u78 Z503 78),(R Z4208 u15 15),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1361,(R (R Z5306 u15 15) u48 48),Z1361,Z1361⟩,⟨(R u43 Z2223 43),Z6737,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2882,Z7599,Z2882,Z2882⟩⟩,⟨⟨(R Z933 u90 90),Z4510,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u32 Z1579 32),(R Z5460 u22 22),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6856,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3169,Z7701,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3589,Z7843,(R u65 Z31 65)⟩,⟨Z1128,(R (R Z4980 u12 12) u90 90),Z1128,Z1128⟩,⟨Z1874,(R Z5720 u48 48),Z1874,Z1874⟩,⟨(R u124 Z2663 124),Z7263,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3843,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨(R u8 Z1220 8),(R (R (R Z5217 u15 15) u22 22) u48 48),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2048,Z6332,Z2048,Z2048⟩,⟨Z2830,Z7483,Z2830,Z2830⟩⟩,⟨⟨(R Z613 u80 80),(R Z4296 u48 48),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1403,Z5336,Z1403,Z1403⟩,⟨(R u107 Z2240 107),Z6785,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2930 113),Z7634,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z981,(R Z4656 u48 48),Z981,Z981⟩,⟨(R Z1619 u96 96),(R Z5490 u22 22),(R Z1619 u96 96),(R Z1619 u96 96)⟩,⟨(R u113 Z2507 113),Z6883,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3241,(R Z7739 u92 92),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3654,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1152,(R Z5003 u12 12),Z1152,Z1152⟩,⟨(R u45 Z1899 45),(R Z5802 u48 48),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2713 113),Z7406,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3883,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1279,(R (R Z5240 u15 15) u90 90),Z1279,Z1279⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨Z2846,(R Z7522 u92 92),Z2846,Z2846⟩⟩,⟨⟨(R u78 (R u70 Z705 70) 78),Z4388,(R u78 (R u70 Z705 70) 78),(R u78 (R u70 Z705 70) 78)⟩,⟨Z1471,(R Z5408 u48 48),Z1471,Z1471⟩,⟨(R u45 Z2309 45),Z6809,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7655,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z999,(R (R Z4921 u12 12) u15 15),Z999,Z999⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z5537 u48 48),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R u49 Z2523 49),Z7117,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3296 124),Z7771,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3712,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1177,(R (R Z5034 u12 12) u126 126),Z1177,Z1177⟩,⟨(R u70 Z1973 70),(R Z5843 u48 48),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2763,Z7435,Z2763,Z2763⟩⟩,⟨⟨(R u1 Z414 1),(R Z4092 u12 12),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1314,(R Z5264 u15 15),Z1314,Z1314⟩,⟨Z2175,Z6590,Z2175,Z2175⟩,⟨Z2865,Z7554,Z2865,Z2865⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4449 u48 48) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1516,(R (R Z5432 u22 22) u90 90),Z1516,Z1516⟩,⟨(R u109 Z2327 109),Z6834,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 (R Z3101 u92 92) 124),Z7678,(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨Z1025,(R Z4940 u12 12),Z1025,Z1025⟩,⟨Z1771,(R Z5602 u90 90),Z1771,Z1771⟩,⟨(R u113 Z2556 113),Z7164,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3397,Z7788,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3525,Z7812,(R u65 Z19 65)⟩,⟨Z1076,(R (R Z4966 u12 12) u90 90),Z1076,Z1076⟩,⟨Z1850,Z5676,Z1850,Z1850⟩,⟨Z2640,Z7240,Z2640,Z2640⟩⟩,⟨⟨Z194,Z3817,Z194,Z194⟩,⟨Z1197,(R Z5201 u15 15),Z1197,Z1197⟩,⟨Z2023,Z6008,Z2023,Z2023⟩,⟨Z2815,Z7460,Z2815,Z2815⟩⟩,⟨⟨(R u107 Z545 107),(R Z4224 u15 15),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1369,(R (R Z5314 u22 22) u90 90),Z1369,Z1369⟩,⟨(R u107 Z2227 107),Z6745,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2886,Z7603,Z2886,Z2886⟩⟩,⟨⟨Z957,(R Z4546 u126 126),Z957,Z957⟩,⟨Z1587,(R (R Z5476 u22 22) u48 48),Z1587,Z1587⟩,⟨(R Z2483 u80 80),Z6863,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3180,Z7706,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7847,(R u1 Z37 1)⟩,⟨(R u70 Z1133 70),(R (R (R Z4986 u12 12) u48 48) u90 90),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1878,(R Z5733 u48 48),Z1878,Z1878⟩,⟨(R u124 Z2669 124),Z7277,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3866,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1234,(R (R Z5222 u15 15) u90 90),Z1234,Z1234⟩,⟨(R u8 Z2053 8),Z6356,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2834,Z7492,Z2834,Z2834⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4336 u22 22),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1409 u92 92),(R (R Z5347 u48 48) u90 90),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2270 107),Z6791,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2946,Z7642,Z2946,Z2946⟩⟩,⟨⟨Z986,(R Z4676 u48 48),Z986,Z986⟩,⟨(R Z1623 u96 96),(R Z5495 u22 22),(R Z1623 u96 96),(R Z1623 u96 96)⟩,⟨(R u113 Z2511 113),Z7079,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3255,(R Z7756 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z88,Z3674,Z88,Z88⟩,⟨Z1159,(R Z5008 u12 12),Z1159,Z1159⟩,⟨(R u109 Z1931 109),(R Z5812 u126 126),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2720 113),Z7416,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),(R (R Z4054 u12 12) u15 15),(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1299,(R (R Z5246 u15 15) u90 90),Z1299,Z1299⟩,⟨Z2092,Z6530,Z2092,Z2092⟩,⟨Z2850,(R Z7528 u92 92),Z2850,Z2850⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z4404 u48 48),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨Z1487,(R (R Z5418 u22 22) u90 90),Z1487,Z1487⟩,⟨(R u109 Z2314 109),Z6818,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u107 Z3041 107),Z7659,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z1003,(R (R Z4925 u12 12) u15 15),Z1003,Z1003⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z5567 u48 48),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R u49 Z2528 49),Z7138,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3320,Z7775,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3733,(R u8 Z148 8),(R u8 Z148 8)⟩,⟨Z1181,(R (R Z5040 u12 12) u126 126),Z1181,Z1181⟩,⟨Z1980,(R Z5853 u48 48),Z1980,Z1980⟩,⟨Z2773,Z7443,Z2773,Z2773⟩⟩,⟨⟨(R u65 Z446 65),(R Z4106 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1318,(R Z5284 u15 15),Z1318,Z1318⟩,⟨Z2180,Z6600,Z2180,Z2180⟩,⟨Z2869,Z7563,Z2869,Z2869⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4456 u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1520 32),(R (R Z5442 u22 22) u90 90),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u45 Z2337 45),(R Z6842 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3105,Z7682,Z3105,Z3105⟩⟩,⟨⟨Z1034,(R Z4946 u12 12),Z1034,Z1034⟩,⟨Z1778,(R (R Z5623 u90 90) u126 126),Z1778,Z1778⟩,⟨(R u49 Z2576 49),Z7191,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3488,Z7792,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3555,Z7822,(R u65 Z23 65)⟩,⟨Z1089,(R Z4971 u12 12),Z1089,Z1089⟩,⟨Z1862,Z5689,Z1862,Z1862⟩,⟨Z2651,(R Z7249 u92 92),Z2651,Z2651⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3823,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1201,(R Z5207 u15 15),Z1201,Z1201⟩,⟨Z2032,Z6296,Z2032,Z2032⟩,⟨Z2819,Z7474,Z2819,Z2819⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4236 u15 15) u48 48),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1381,(R Z5320 u22 22),Z1381,Z1381⟩,⟨(R u107 Z2232 107),Z6758,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2890,Z7618,Z2890,Z2890⟩⟩,⟨⟨Z962,Z4620,Z962,Z962⟩,⟨Z1611,(R Z5481 u22 22),Z1611,Z1611⟩,⟨(R u49 Z2490 49),Z6871,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,Z7722,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,Z7851,(R u1 Z44 1)⟩,⟨(R u70 Z1137 70),(R Z4991 u12 12),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1883,(R Z5746 u48 48),Z1883,Z1883⟩,⟨(R u124 Z2674 124),Z7286,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z340,Z3875,Z340,Z340⟩,⟨(R Z1250 u72 72),(R Z5229 u15 15),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u8 Z2062 8),(R Z6454 u92 92),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2838,(R Z7502 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4352 u22 22) u48 48),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u32 Z1414 32),Z5359,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6796 u92 92),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R Z2970 u60 60),(R Z7647 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z991,(R Z4696 u48 48),Z991,Z991⟩,⟨(R u32 Z1630 32),(R (R Z5502 u22 22) u48 48),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u113 Z2515 113),Z7101,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3262,(R Z7760 u92 92),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1163,(R Z5022 u12 12),Z1163,Z1163⟩,⟨Z1955,(R Z5823 u48 48),Z1955,Z1955⟩,⟨Z2734,(R Z7424 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),(R Z4066 u12 12),(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R Z1305 u90 90),(R Z5251 u15 15),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2100 u72 72),(R Z6552 u92 92),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2854,Z7534,Z2854,Z2854⟩⟩,⟨⟨(R Z773 u80 80),Z4420,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1496,(R Z5423 u22 22),Z1496,Z1496⟩,⟨(R u109 Z2319 109),Z6822,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z3079 124),Z7664,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z1007,(R (R Z4930 u12 12) u15 15),Z1007,Z1007⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5579 u48 48) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2532 49),Z7142,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3325,Z7779,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z175,Z3765,Z175,Z175⟩,⟨Z1185,(R (R Z5045 u12 12) u126 126),Z1185,Z1185⟩,⟨(R u70 Z1985 70),(R (R Z5864 u48 48) u126 126),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R Z2782 u126 126),(R Z7448 u92 92),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4115 u12 12) u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1322,(R (R Z5293 u15 15) u48 48),Z1322,Z1322⟩,⟨Z2202,Z6669,Z2202,Z2202⟩,⟨Z2874,Z7571,Z2874,Z2874⟩⟩,⟨⟨(R Z906 u22 22),(R Z4468 u90 90),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1544 u14 14) u22 22),(R Z5447 u22 22),(R (R Z1544 u14 14) u22 22),(R (R Z1544 u14 14) u22 22)⟩,⟨(R u109 Z2360 109),Z6848,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u45 Z3119 45),(R Z7688 u92 92),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z1039 u92 92),(R Z4951 u12 12),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1782,(R Z5631 u90 90),Z1782,Z1782⟩,⟨(R u49 Z2591 49),Z7196,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3495,Z7796,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,Z7837,(R u65 Z27 65)⟩,⟨Z1122,(R Z4975 u12 12),Z1122,Z1122⟩,⟨Z1867,(R (R Z5700 u48 48) u126 126),Z1867,Z1867⟩,⟨(R u124 Z2659 124),Z7258,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3829,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1210 32),(R (R Z5213 u15 15) u22 22),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2043,Z6314,Z2043,Z2043⟩,⟨Z2823,Z7478,Z2823,Z2823⟩⟩,⟨⟨Z559,(R (R Z4248 u15 15) u126 126),Z559,Z559⟩,⟨Z1397,(R (R Z5325 u22 22) u126 126),Z1397,Z1397⟩,⟨(R u107 Z2236 107),Z6781,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u49 Z2902 49),Z7626,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z970,(R Z4632 u48 48),Z970,Z970⟩,⟨Z1615,(R (R Z5486 u22 22) u126 126),Z1615,Z1615⟩,⟨(R u49 Z2496 49),Z6875,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3235,(R Z7735 u92 92),Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3637,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1143,(R (R Z4997 u12 12) u48 48),Z1143,Z1143⟩,⟨Z1887,(R Z5791 u48 48),Z1887,Z1887⟩,⟨(R u49 Z2688 49),(R Z7401 u92 92),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z344,Z3879,Z344,Z344⟩,⟨Z1255,(R Z5234 u15 15),Z1255,Z1255⟩,⟨Z2077,Z6470,Z2077,Z2077⟩,⟨Z2842,Z7507,Z2842,Z2842⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4362 u22 22) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z5392 u48 48),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6801,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7651 u92 92),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z995,(R Z4708 u48 48),Z995,Z995⟩,⟨(R u32 Z1634 32),(R (R Z5516 u48 48) u90 90),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u113 Z2519 113),Z7109,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u32 Z3268 32),(R Z7765 u92 92),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3688,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1167,(R Z5029 u12 12),Z1167,Z1167⟩,⟨(R Z1966 u6 6),(R Z5828 u48 48),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R Z2756 u22 22),Z7429,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4076 u12 12),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1310,(R (R Z5256 u15 15) u126 126),Z1310,Z1310⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6580,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2858,Z7538,Z2858,Z2858⟩⟩,⟨⟨Z830,(R Z4438 u90 90),Z830,Z830⟩,⟨Z1507,(R Z5427 u22 22),Z1507,Z1507⟩,⟨(R u109 Z2323 109),Z6827,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u124 Z3092 124),Z7673,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z1018,(R (R (R Z4935 u12 12) u15 15) u126 126),Z1018,Z1018⟩,⟨Z1754,(R Z5590 u90 90),Z1754,Z1754⟩,⟨(R u113 Z2552 113),Z7159,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3392,Z7784,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z182,Z3795,Z182,Z182⟩,⟨Z1189,(R (R Z5050 u12 12) u48 48),Z1189,Z1189⟩,⟨Z1990,Z5972,Z1990,Z1990⟩,⟨Z2787,(R Z7452 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4196 u15 15) u22 22),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1326,(R (R Z5301 u15 15) u126 126),Z1326,Z1326⟩,⟨(R u43 Z2212 43),Z6674,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,Z7587,Z2878,Z2878⟩⟩,⟨⟨Z922,(R Z4496 u48 48),Z922,Z922⟩,⟨(R u32 Z1573 32),(R Z5453 u22 22),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6852,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u109 Z3147 109),(R Z7696 u92 92),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z1063 u22 22),(R (R Z4957 u12 12) u22 22),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u107 Z1815 107),(R (R Z5643 u48 48) u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2605 113),Z7226,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3501,Z7803,Z3501,Z3501⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30250 ok30250)
