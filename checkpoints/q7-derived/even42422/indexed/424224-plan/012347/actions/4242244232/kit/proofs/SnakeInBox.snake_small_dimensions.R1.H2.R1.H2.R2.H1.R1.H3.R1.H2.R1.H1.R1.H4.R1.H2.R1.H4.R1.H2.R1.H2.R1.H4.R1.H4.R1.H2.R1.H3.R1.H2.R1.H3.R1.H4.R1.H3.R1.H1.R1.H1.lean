import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32108 : Store4 := (node (node (node (node (node (node (lf 5639) (lf 213303) (lf 24742228016) (lf 5639)) (node (lf 21381065870) (lf 14038120553488) (lf 21381065870) (lf 21381065870)) (node (lf 12944407090330) (lf 12804923350060) (lf 12944407090330) (lf 12944407090330)) (node (lf 59093717) (lf 16795907975176) (lf 59093717) (lf 59093717))) (node (node (lf 27017941639) (lf 207209) (lf 8175715625236516) (lf 27017941639)) (node (lf 23800924809) (lf 7048439709847576) (lf 23800924809) (lf 23800924809)) (node (lf 30791799493) (lf 28476205102) (lf 30791799493) (lf 30791799493)) (node (lf 117413) (lf 6203737748031496) (lf 117413) (lf 117413))) (node (node (lf 27821153927) (lf 22562230307) (lf 6627330242932786) (lf 27821153927)) (node (lf 6589012521) (lf 7895888303269912) (lf 6589012521) (lf 6589012521)) (node (lf 5984022775292528652) (lf 16519547359284) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 122479) (lf 6626775386841100) (lf 122479) (lf 122479))) (node (node (lf 8139287) (lf 15420057501768) (lf 8139287) (lf 8139287)) (node (lf 15717386773) (lf 7261745772531742) (lf 15717386773) (lf 15717386773)) (node (lf 30253882057) (lf 7895892866672698) (lf 30253882057) (lf 30253882057)) (node (lf 31769153) (lf 27956125716) (lf 31769153) (lf 31769153)))) (node (node (node (lf 9703941) (lf 198981) (lf 31186800696) (lf 9703941)) (node (lf 30646816933) (lf 7471613176998928) (lf 30646816933) (lf 30646816933)) (node (lf 8740697655) (lf 23116933164) (lf 8740697655) (lf 8740697655)) (node (lf 6237280849675981850) (lf 55402544) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 7048439728771718) (lf 217465) (lf 6627328632320038) (lf 7048439728771718)) (node (lf 7931189803) (lf 14176633773080) (lf 7931189803) (lf 7931189803)) (node (lf 54365831) (lf 14182002491438) (lf 54365831) (lf 54365831)) (node (lf 64868007) (lf 8175711867140104) (lf 64868007) (lf 64868007))) (node (node (lf 10884489743) (lf 23116929059) (lf 8597930777802808) (lf 10884489743)) (node (lf 15183667729) (lf 7259821627168798) (lf 15183667729) (lf 15183667729)) (node (lf 14919441935) (lf 6768205708162102) (lf 14919441935) (lf 14919441935)) (node (lf 29676113) (lf 8597924872222732) (lf 29676113) (lf 29676113))) (node (node (lf 9855475836790792) (lf 6062176698642448) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 25683650199) (lf 8459663699918878) (lf 25683650199) (lf 25683650199)) (node (lf 58963) (lf 14044574554176) (lf 58963) (lf 58963)) (node (lf 203021) (lf 8596688995374100) (lf 203021) (lf 203021)))) (node (node (node (lf 51718789) (lf 215373) (lf 6485353923890212) (lf 51718789)) (node (lf 30917873286) (lf 13213498376208) (lf 30917873286) (lf 30917873286)) (node (lf 50165431) (lf 12804939609132) (lf 50165431) (lf 50165431)) (node (lf 59093200) (lf 14527769911332) (lf 59093200) (lf 59093200))) (node (node (lf 72205) (lf 14594739316752) (lf 6626916852327466) (lf 72205)) (node (lf 6051088909) (lf 7190139271932952) (lf 6051088909) (lf 6051088909)) (node (lf 5912387943877872648) (lf 15421642156078) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 32407669449) (lf 8595176093132812) (lf 32407669449) (lf 32407669449))) (node (node (lf 28089588361) (lf 26862454324) (lf 28089588361) (lf 28089588361)) (node (lf 16518490708136) (lf 12803044304926) (lf 16518490708136) (lf 16518490708136)) (node (lf 16383207115918) (lf 14043232376886) (lf 16383207115918) (lf 16383207115918)) (node (lf 64875251) (lf 31981100046) (lf 64875251) (lf 64875251))) (node (node (lf 14868143221896) (lf 10877018323984) (lf 14868143221896) (lf 14868143221896)) (node (lf 7664325145) (lf 16515252378664) (lf 7664325145) (lf 7664325145)) (node (lf 16796599297172) (lf 7895482428857416) (lf 16796599297172) (lf 16796599297172)) (node (lf 220441) (lf 8597925945964564) (lf 220441) (lf 220441)))) (node (node (node (lf 52240007) (lf 217431) (lf 8597103459721252) (lf 52240007)) (node (lf 14107824677) (lf 14587887921168) (lf 14107824677) (lf 14107824677)) (node (lf 25953925296) (lf 7473266202549292) (lf 25953925296) (lf 25953925296)) (node (lf 120515) (lf 7327988395808776) (lf 120515) (lf 120515))) (node (node (lf 53813901) (lf 16518886776856) (lf 8176266186360874) (lf 53813901)) (node (lf 45435533) (lf 7472301445513240) (lf 45435533) (lf 45435533)) (node (lf 8177645701663880) (lf 14181197182004) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62772907) (lf 6625950753114124) (lf 62772907) (lf 62772907))) (node (node (lf 47001235) (lf 13770116599866) (lf 47001235) (lf 47001235)) (node (lf 15718443571) (lf 12528182651934) (lf 15718443571) (lf 15718443571)) (node (lf 15192072781) (lf 13219135520826) (lf 15192072781) (lf 15192072781)) (node (lf 64868023) (lf 6627325411094542) (lf 64868023) (lf 64868023))) (node (node (lf 49624725) (lf 7892863572529168) (lf 49624725) (lf 49624725)) (node (lf 25818386584) (lf 7471891276133416) (lf 25818386584) (lf 25818386584)) (node (lf 108183) (lf 8458845508642894) (lf 108183) (lf 108183)) (node (lf 207143) (lf 24739606566) (lf 207143) (lf 207143))))) (node (node (node (node (lf 75397) (lf 220471) (lf 27963465776) (lf 75397)) (node (lf 13078081645710) (lf 19358833680) (lf 13078081645710) (lf 13078081645710)) (node (lf 8202775085) (lf 14179318127660) (lf 8202775085) (lf 8202775085)) (node (lf 59093657) (lf 14523468636172) (lf 59093657) (lf 59093657))) (node (node (lf 27015844485) (lf 211313) (lf 8177090014781476) (lf 27015844485)) (node (lf 31317117577) (lf 6415395885439000) (lf 31317117577) (lf 31317117577)) (node (lf 7473132551373956) (lf 12806265531438) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 29151847) (lf 6626087655197704) (lf 29151847) (lf 29151847))) (node (node (lf 10877042234502) (lf 13770111881256) (lf 8597655094587442) (lf 10877042234502)) (node (lf 8737021481) (lf 15413595389976) (lf 8737021481) (lf 8737021481)) (node (lf 11687544482990092) (lf 15420568410164) (lf 11687544482990092) (lf 11687544482990092)) (node (lf 12885122300288046) (lf 8597100238495756) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 14429703) (lf 16520106008652) (lf 14429703) (lf 14429703)) (node (lf 7664854567) (lf 13765133242398) (lf 7664854567) (lf 7664854567)) (node (lf 30253882001) (lf 15418158792762) (lf 30253882001) (lf 30253882001)) (node (lf 203659) (lf 6274108103346196) (lf 203659) (lf 203659)))) (node (node (node (lf 18094597) (lf 206149) (lf 31187849276) (lf 18094597)) (node (lf 85543) (lf 7049675586696208) (lf 85543) (lf 85543)) (node (lf 8740695583) (lf 7190141956287532) (lf 8740695583) (lf 8740695583)) (node (lf 55153818) (lf 49856062) (lf 55153818) (lf 55153818))) (node (node (lf 11279883) (lf 201607) (lf 7331290957248550) (lf 11279883)) (node (lf 5372024291182003210) (lf 12527360043032) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 10890808901) (lf 25801293870) (lf 10890808901) (lf 10890808901)) (node (lf 16267921993) (lf 5217064030575628) (lf 16267921993) (lf 16267921993))) (node (node (lf 10884489737) (lf 26221245486) (lf 8177092699136056) (lf 10884489737)) (node (lf 5480322201191731216) (lf 11840987879454) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 6020685853485730830) (lf 12806281786422) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 63299305) (lf 6202639041701902) (lf 63299305) (lf 63299305))) (node (node (lf 9857679021583368) (lf 6554757911556112) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 94777) (lf 6415398032922664) (lf 94777) (lf 94777)) (node (lf 124627) (lf 14182013508672) (lf 124627) (lf 124627)) (node (lf 216337) (lf 8597101312237588) (lf 216337) (lf 216337)))) (node (node (node (lf 3936775) (lf 213327) (lf 6274522567693348) (lf 3936775)) (node (lf 5513169417) (lf 8458012553416720) (lf 5513169417) (lf 5513169417)) (node (lf 98881) (lf 7472304129867820) (lf 98881) (lf 98881)) (node (lf 52837) (lf 14525088692272) (lf 52837) (lf 52837))) (node (node (lf 9432437527680004) (lf 13421544225816) (lf 6627329169190954) (lf 9432437527680004)) (node (lf 8200149517) (lf 12527377345560) (lf 8200149517) (lf 8200149517)) (node (lf 31327621831) (lf 32243769390) (lf 31327621831) (lf 31327621831)) (node (lf 16524007557320) (lf 24732790796) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 14313150027912) (lf 30089963555) (lf 14313150027912) (lf 14313150027912)) (node (lf 8457467242565776) (lf 14177439082526) (lf 8457467242565776) (lf 8457467242565776)) (node (lf 13040393805) (lf 7895892329801782) (lf 13040393805) (lf 13040393805)) (node (lf 16271059509) (lf 6696457205206030) (lf 16271059509) (lf 16271059509))) (node (node (lf 8140299) (lf 7188488930737168) (lf 8140299) (lf 8140299)) (node (lf 16257413673) (lf 13216704915496) (lf 16257413673) (lf 16257413673)) (node (lf 61017) (lf 14595404113992) (lf 61017) (lf 61017)) (node (lf 217375) (lf 22860026916) (lf 217375) (lf 217375)))) (node (node (node (lf 70153) (lf 212315) (lf 7330603494040612) (lf 70153)) (node (lf 14107824649) (lf 6062590089247768) (lf 14107824649) (lf 14107824649)) (node (lf 101059) (lf 7895890987624492) (lf 101059) (lf 101059)) (node (lf 30724709) (lf 8172550771186696) (lf 30724709) (lf 30724709))) (node (node (lf 53828237) (lf 26213899294) (lf 8175030041076784) (lf 53828237)) (node (lf 14911036971) (lf 7191376222523416) (lf 14911036971) (lf 14911036971)) (node (lf 28088907) (lf 24995984436) (lf 28088907) (lf 28088907)) (node (lf 120525) (lf 6626088192068620) (lf 120525) (lf 120525))) (node (node (lf 11422413333) (lf 15419384053818) (lf 11422413333) (lf 11422413333)) (node (lf 7126927893) (lf 7471889933956126) (lf 7126927893) (lf 7126927893)) (node (lf 13040390673) (lf 7895068232945722) (lf 13040390673) (lf 13040390673)) (node (lf 31773241) (lf 6909075267811342) (lf 31773241) (lf 31773241))) (node (node (lf 49362068) (lf 6556132301101072) (lf 49362068) (lf 49362068)) (node (lf 8202769947) (lf 7894516061208616) (lf 8202769947) (lf 8202769947)) (node (lf 16934037458070) (lf 16520354783310) (lf 16934037458070) (lf 16934037458070)) (node (lf 208171) (lf 31987391526) (lf 208171) (lf 208171))))) (node (node (node (node (lf 99975) (lf 209815) (lf 24742752306) (lf 99975)) (node (lf 26147) (lf 13763241601040) (lf 26147) (lf 26147)) (node (lf 49641133) (lf 23116930092) (lf 49641133) (lf 49641133)) (node (lf 47691) (lf 14523469160462) (lf 47691) (lf 47691))) (node (node (lf 22722978441) (lf 219505) (lf 6626366559638566) (lf 22722978441)) (node (lf 31321313929) (lf 7189452077160472) (lf 31321313929) (lf 31321313929)) (node (lf 101959) (lf 16517131430958) (lf 101959) (lf 101959)) (node (lf 27037223) (lf 6626362533106696) (lf 27037223) (lf 27037223))) (node (node (lf 14177456430726) (lf 13424770706476) (lf 8598067411450930) (lf 14177456430726)) (node (lf 15183667759) (lf 8455815409192990) (lf 15183667759) (lf 15183667759)) (node (lf 27567950477) (lf 16520352668724) (lf 27567950477) (lf 27567950477)) (node (lf 62772943) (lf 6627325142659084) (lf 62772943) (lf 62772943))) (node (node (lf 48050839) (lf 27700031566) (lf 48050839) (lf 48050839)) (node (lf 5588619561984091158) (lf 8458289310373918) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 32401363601) (lf 7472856570040384) (lf 32401363601) (lf 32401363601)) (node (lf 220075) (lf 7329639273875476) (lf 220075) (lf 220075)))) (node (node (node (lf 37032581) (lf 209223) (lf 31188373566) (lf 37032581)) (node (lf 5299825134215644166) (lf 8457050480735248) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 8471207455) (lf 8456779360922668) (lf 8471207455) (lf 8471207455)) (node (lf 49759) (lf 55418960) (lf 49759) (lf 49759))) (node (node (lf 44898955) (lf 13421542128656) (lf 6274935689863210) (lf 44898955)) (node (lf 31452124810) (lf 14039194298392) (lf 31452124810) (lf 31452124810)) (node (lf 10890808841) (lf 16519547359278) (lf 10890808841) (lf 10890808841)) (node (lf 16267907625) (lf 6483701435210764) (lf 16267907625) (lf 16267907625))) (node (node (lf 9575653213214728) (lf 28505319470) (lf 8387374836385852) (lf 9575653213214728)) (node (lf 25950509713) (lf 13215362735134) (lf 25950509713) (lf 25950509713)) (node (lf 32132931271) (lf 13218598649910) (lf 32132931271) (lf 32132931271)) (node (lf 32409232049) (lf 23659569166) (lf 32409232049) (lf 32409232049))) (node (node (lf 24870465161) (lf 7258445358575632) (lf 24870465161) (lf 24870465161)) (node (lf 8739122713) (lf 7189454224644136) (lf 8739122713) (lf 8739122713)) (node (lf 6128983214411523140) (lf 8459668263321664) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 198933) (lf 6908388878345236) (lf 198933) (lf 198933)))) (node (node (node (lf 18619911) (lf 221519) (lf 7330053738222628) (lf 18619911)) (node (lf 14105727527) (lf 8458287431325712) (lf 14105727527) (lf 14105727527)) (node (lf 17068593) (lf 7261747651579948) (lf 17068593) (lf 17068593)) (node (lf 118501) (lf 16795920558136) (lf 118501) (lf 118501))) (node (node (lf 9434640309819908) (lf 13424765463576) (lf 8597654020845610) (lf 9434640309819908)) (node (lf 45438629) (lf 7260782894543896) (lf 45438629) (lf 45438629)) (node (lf 31325522569) (lf 14043220831284) (lf 31325522569) (lf 31325522569)) (node (lf 16524007542952) (lf 27954028556) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 14317311563912) (lf 51179572) (lf 14317311563912) (lf 14317311563912)) (node (lf 25012299410) (lf 21237884958) (lf 25012299410) (lf 25012299410)) (node (lf 15187877449) (lf 15417621921846) (lf 15187877449) (lf 15187877449)) (node (lf 64342741) (lf 8174475721856014) (lf 64342741) (lf 64342741))) (node (node (lf 79499) (lf 8455126335372304) (lf 79499) (lf 79499)) (node (lf 25952611993) (lf 14591099693096) (lf 25952611993) (lf 25952611993)) (node (lf 60951) (lf 7895482965728332) (lf 60951) (lf 60951)) (node (lf 199973) (lf 25275955236) (lf 199973) (lf 199973)))) (node (node (node (lf 9808650761) (lf 215393) (lf 6697697108586532) (lf 9808650761)) (node (lf 31317118629) (lf 7188490004479000) (lf 31317118629) (lf 31317118629)) (node (lf 11428729413) (lf 15416279744556) (lf 11428729413) (lf 11428729413)) (node (lf 30722597) (lf 24731742216) (lf 30722597) (lf 30722597))) (node (node (lf 10607664647) (lf 13426109218846) (lf 8175442357940272) (lf 10607664647)) (node (lf 6319525391) (lf 13764327936024) (lf 6319525391) (lf 6319525391)) (node (lf 54368971) (lf 14594320924724) (lf 54368971) (lf 54368971)) (node (lf 63294125) (lf 6626363069977612) (lf 63294125) (lf 63294125))) (node (node (lf 28628560531) (lf 14044996081728) (lf 28628560531) (lf 28628560531)) (node (lf 8202250773) (lf 7050089782607902) (lf 8202250773) (lf 8202250773)) (node (lf 30253883085) (lf 7473130642643002) (lf 30253883085) (lf 30253883085)) (node (lf 64872127) (lf 8386956345506830) (lf 64872127) (lf 64872127))) (node (node (lf 81439) (lf 7470925982226448) (lf 81439) (lf 81439)) (node (lf 5660817894048289818) (lf 7261747114709032) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 31765077) (lf 16522770702432) (lf 31765077) (lf 31765077)) (node (lf 219439) (lf 25277528106) (lf 219439) (lf 219439))))) (node (node (node (node (lf 13351210519684) (lf 217409) (lf 25281198136) (lf 13351210519684)) (node (lf 5263726380768838660) (lf 15412515334160) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50690733) (lf 13766999697452) (lf 50690733) (lf 50690733)) (node (lf 42523) (lf 55397414) (lf 42523) (lf 42523))) (node (node (lf 5921439234722948) (lf 211321) (lf 6626778876502054) (lf 5921439234722948)) (node (lf 8175441434724488) (lf 8456089481795608) (lf 8175441434724488) (lf 8175441434724488)) (node (lf 54366919) (lf 16517668303918) (lf 54366919) (lf 54366919)) (node (lf 61197991) (lf 6627324605788168) (lf 61197991) (lf 61197991))) (node (node (lf 6581132813) (lf 15416273426467) (lf 6697974670850104) (lf 6581132813)) (node (lf 15183667757) (lf 6556134180149278) (lf 15183667757) (lf 15183667757)) (node (lf 54893197) (lf 28485658676) (lf 54893197) (lf 54893197)) (node (lf 29679209) (lf 6909074999375884) (lf 29679209) (lf 29679209))) (node (node (lf 48053911) (lf 16522790363232) (lf 48053911) (lf 48053911)) (node (lf 25684176551) (lf 8458426749328414) (lf 25684176551) (lf 25684176551)) (node (lf 8458639374389392) (lf 7262025213843520) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 206089) (lf 6274520420209684) (lf 206089) (lf 206089)))) (node (node (node (lf 39131781) (lf 216393) (lf 32004693096) (lf 39131781)) (node (lf 24471752326) (lf 7261194137665552) (lf 24471752326) (lf 24471752326)) (node (lf 50691771) (lf 7260785578898476) (lf 50691771) (lf 50691771)) (node (lf 25475673) (lf 14523474927652) (lf 25475673) (lf 25475673))) (node (node (lf 53288587) (lf 13426105548816) (lf 7330466860392490) (lf 53288587)) (node (lf 6588487205) (lf 16513104898072) (lf 6588487205) (lf 6588487205)) (node (lf 14112033289) (lf 27411912750) (lf 14112033289) (lf 14112033289)) (node (lf 6489413298765205544) (lf 5780426305054732) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 23794622089) (lf 26220194868) (lf 8177094309748804) (lf 23794622089)) (node (lf 32397157033) (lf 15414394379294) (lf 32397157033) (lf 32397157033)) (node (lf 32132402831) (lf 13768354467894) (lf 32132402831) (lf 32132402831)) (node (lf 32407659185) (lf 25538624526) (lf 32407659185) (lf 32407659185))) (node (node (lf 12664958429320) (lf 10464719286288) (lf 12664958429320) (lf 12664958429320)) (node (lf 16255315481) (lf 11842330056744) (lf 16255315481) (lf 16255315481)) (node (lf 32940337813) (lf 7473132521691208) (lf 32940337813) (lf 32940337813)) (node (lf 213273) (lf 7331013663420436) (lf 213273) (lf 213273)))) (node (node (node (lf 43848327) (lf 218453) (lf 6486041118662692) (lf 43848327)) (node (lf 7663276581) (lf 8458424870280208) (lf 7663276581) (lf 7663276581)) (node (lf 25954185905) (lf 13767012290604) (lf 25954185905) (lf 25954185905)) (node (lf 120551) (lf 18826139656) (lf 120551) (lf 120551))) (node (node (lf 38083205) (lf 13764315350552) (lf 8175716430542890) (lf 38083205)) (node (lf 25413638797) (lf 12802255254552) (lf 25413638797) (lf 25413638797)) (node (lf 8177645701663940) (lf 24459111476) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 122603) (lf 5992632050796556) (lf 122603) (lf 122603))) (node (node (lf 39660179) (lf 15419383005238) (lf 39660179) (lf 39660179)) (node (lf 16655125669522) (lf 7190140077239326) (lf 16655125669522) (lf 16655125669522)) (node (lf 15187877393) (lf 7261199774810170) (lf 15187877393) (lf 15187877393)) (node (lf 126707) (lf 7330463102296078) (lf 126707) (lf 126707))) (node (node (lf 49102491) (lf 11564213096464) (lf 49102491) (lf 49102491)) (node (lf 25818393768) (lf 7049403930012712) (lf 25818393768) (lf 25818393768)) (node (lf 126681) (lf 14595940984908) (lf 126681) (lf 126681)) (node (lf 208165) (lf 31181557796) (lf 208165) (lf 208165)))) (node (node (node (lf 20573393543) (lf 221537) (lf 8386546981433380) (lf 20573393543)) (node (lf 24874667657) (lf 10878109891608) (lf 24874667657) (lf 24874667657)) (node (lf 5840189336398889988) (lf 25786607662) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 61196997) (lf 27952979976) (lf 61196997) (lf 61196997))) (node (node (lf 10615537167) (lf 15419376713758) (lf 8175717235849264) (lf 10615537167)) (node (lf 5442533085787212814) (lf 14039205845016) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 8247326714725514) (lf 14045636759604) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 117453) (lf 8174475453420556) (lf 117453) (lf 117453))) (node (node (lf 28628560517) (lf 16518897262656) (lf 28628560517) (lf 28628560517)) (node (lf 15718443541) (lf 7894514719031326) (lf 15718443541) (lf 15718443541)) (node (lf 28105872017) (lf 7473268081597498) (lf 28105872017) (lf 28105872017)) (node (lf 64609470) (lf 23661142036) (lf 64609470) (lf 64609470))) (node (node (lf 10069198377856014) (lf 19341007888) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 25684698795) (lf 15415742873640) (lf 25684698795) (lf 25684698795)) (node (lf 25473561) (lf 35700232) (lf 25473561) (lf 25473561)) (node (lf 203057) (lf 31183130666) (lf 203057) (lf 203057)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 214327) (lf 25279100976) (lf 4650039322884967428)) (node (lf 25543128214) (lf 14587878464528) (lf 25543128214) (lf 25543128214)) (node (lf 96829) (lf 13217241783340) (lf 96829) (lf 96829)) (node (lf 56994505) (lf 55384076) (lf 56994505) (lf 56994505))) (node (node (lf 27022135943) (lf 209257) (lf 8386821859342372) (lf 27022135943)) (node (lf 31319216805) (lf 11565304664088) (lf 31319216805) (lf 31319216805)) (node (lf 28641168005) (lf 30089963566) (lf 28641168005) (lf 28641168005)) (node (lf 64342725) (lf 6625950216243208) (lf 64342725) (lf 64342725))) (node (node (lf 27824824975) (lf 22566168616) (lf 6908805221740594) (lf 27824824975)) (node (lf 8737021485) (lf 8458838260885528) (lf 8737021485) (lf 8737021485)) (node (lf 11686719445829644) (lf 26875039796) (lf 11686719445829644) (lf 11686719445829644)) (node (lf 15195741743) (lf 6908250365648908) (lf 15195741743) (lf 15195741743))) (node (node (lf 14430743) (lf 16519569137736) (lf 14430743) (lf 14430743)) (node (lf 5552520258781471780) (lf 7472852006637598) (lf 5552520258781471780) (lf 5552520258781471780)) (node (lf 32401365705) (lf 8458842824288314) (lf 32401365705) (lf 32401365705)) (node (lf 29672001) (lf 32787982356) (lf 29672001) (lf 29672001)))) (node (node (node (lf 18092549) (lf 200005) (lf 32797419576) (lf 18092549)) (node (lf 15691170269828) (lf 8456775602826256) (lf 15691170269828) (lf 15691170269828)) (node (lf 8740697647) (lf 6556823253969964) (lf 8740697647) (lf 8740697647)) (node (lf 108235) (lf 46186032) (lf 108235) (lf 108235))) (node (node (lf 7048439728771716) (lf 219513) (lf 7331016079339558) (lf 7048439728771716)) (node (lf 7931188747) (lf 15413589072920) (lf 7931188747) (lf 7931188747)) (node (lf 60657287) (lf 14594320924718) (lf 60657287) (lf 60657287)) (node (lf 60657319) (lf 8386818101245960) (lf 60657319) (lf 60657319))) (node (node (lf 6581131785) (lf 23116940844) (lf 7331843128985656) (lf 6581131785)) (node (lf 5478632320136138768) (lf 7470927861274654) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 6020685853485732934) (lf 7471893155181622) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 29676081) (lf 7331837223405580) (lf 29676081) (lf 29676081))) (node (node (lf 9857674860046344) (lf 10464699887632) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25683644055) (lf 15414400696350) (lf 25683644055) (lf 25683644055)) (node (lf 42515) (lf 7473268886903872) (lf 42515) (lf 42515)) (node (lf 211217) (lf 6274932737073172) (lf 211217) (lf 211217)))) (node (node (node (lf 51726981) (lf 216397) (lf 6626091413294116) (lf 51726981)) (node (lf 86569) (lf 7191375148781584) (lf 86569) (lf 86569)) (node (lf 50165407) (lf 7050091661656108) (lf 50165407) (lf 50165407)) (node (lf 115416) (lf 16795915315236) (lf 115416) (lf 115416))) (node (node (lf 10339228171) (lf 15419373043728) (lf 6697285597029418) (lf 10339228171)) (node (lf 8199099917) (lf 7471614250740760) (lf 8199099917) (lf 8199099917)) (node (lf 5912387943877871624) (lf 28485658670) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32407669417) (lf 22048425996) (lf 32407669417) (lf 32407669417))) (node (node (lf 28097979021) (lf 27431573556) (lf 28097979021) (lf 28097979021)) (node (lf 16516476129424) (lf 13215362738206) (lf 16516476129424) (lf 16516476129424)) (node (lf 16383071587470) (lf 7473267544726582) (lf 16383071587470) (lf 16383071587470)) (node (lf 64349875) (lf 32786409486) (lf 64349875) (lf 64349875))) (node (node (lf 14868143220872) (lf 6414432739015696) (lf 14868143220872) (lf 14868143220872)) (node (lf 16255314473) (lf 22580059176) (lf 16255314473) (lf 16255314473)) (node (lf 16796195850388) (lf 8458432386473032) (lf 16796195850388) (lf 16796195850388)) (node (lf 210207) (lf 8598063384919060) (lf 210207) (lf 210207)))) (node (node (node (lf 43855495) (lf 218455) (lf 6486178557617188) (lf 43855495)) (node (lf 14103628297) (lf 8459661820870672) (lf 14103628297) (lf 14103628297)) (node (lf 25953398960) (lf 7895478670761004) (lf 25953398960) (lf 25953398960)) (node (lf 124611) (lf 19094576136) (lf 124611) (lf 124611))) (node (node (lf 27560059533) (lf 26212364312) (lf 8177090820087850) (lf 27560059533)) (node (lf 6626779844921484) (lf 7894513913724952) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 8177645701662856) (lf 14593515615284) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 61707947) (lf 7329638200133644) (lf 61707947) (lf 61707947))) (node (node (lf 7400970914441363) (lf 14044994508858) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 8201201189) (lf 6768202486936606) (lf 8201201189) (lf 8201201189)) (node (lf 13040392721) (lf 7191380785926202) (lf 13040392721) (lf 13040392721)) (node (lf 31780457) (lf 7331012858114062) (lf 31780457) (lf 31780457))) (node (node (lf 49624717) (lf 8455813530144784) (lf 49624717) (lf 49624717)) (node (lf 95803) (lf 7894103744345128) (lf 95803) (lf 95803)) (node (lf 126663) (lf 14596209420366) (lf 126663) (lf 126663)) (node (lf 208167) (lf 25276479526) (lf 208167) (lf 208167))))) (node (node (node (node (lf 99973) (lf 212283) (lf 31184703536) (lf 99973)) (node (lf 18979) (lf 12526286301200) (lf 18979) (lf 18979)) (node (lf 8740170285) (lf 14591636560940) (lf 8740170285) (lf 8740170285)) (node (lf 56988313) (lf 14523737072652) (lf 56988313) (lf 56988313))) (node (node (lf 22722974341) (lf 213361) (lf 8599302482993188) (lf 22722974341)) (node (lf 24876765833) (lf 6556133374842904) (lf 24876765833) (lf 24876765833)) (node (lf 8036082504795268) (lf 13218583964718) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 27577927) (lf 8174200038640648) (lf 27577927) (lf 27577927))) (node (node (lf 7258857692533894) (lf 15419379335208) (lf 7331292567861298) (lf 7258857692533894)) (node (lf 6589010449) (lf 16513107025944) (lf 6589010449) (lf 6589010449)) (node (lf 54893259) (lf 16520084232244) (lf 54893259) (lf 54893259)) (node (lf 63299307) (lf 6486175336391692) (lf 63299307) (lf 63299307))) (node (node (lf 40185491) (lf 27431596108) (lf 40185491) (lf 40185491)) (node (lf 7395364375) (lf 7262020650440734) (lf 7395364375) (lf 7395364375)) (node (lf 32401365649) (lf 16517670428730) (lf 32401365649) (lf 32401365649)) (node (lf 206083) (lf 6485214337452052) (lf 206083) (lf 206083)))) (node (node (node (lf 9710085) (lf 209221) (lf 31993158716) (lf 9710085)) (node (lf 7394316839) (lf 7190413076100112) (lf 7394316839) (lf 7394316839)) (node (lf 8740691487) (lf 7260510700989484) (lf 8740691487) (lf 8740691487)) (node (lf 25475669) (lf 51422788) (lf 25475669) (lf 25475669))) (node (node (lf 4794436536768141323) (lf 213919) (lf 8175715893671974) (lf 4794436536768141323)) (node (lf 25144153739) (lf 12802238998552) (lf 25144153739) (lf 25144153739)) (node (lf 14112034373) (lf 14045636759598) (lf 14112034373) (lf 14112034373)) (node (lf 16270021193) (lf 19095624716) (lf 16270021193) (lf 16270021193))) (node (node (lf 9575649051678728) (lf 26222821422) (lf 8389848200695864) (lf 9575649051678728)) (node (lf 5480322201191206928) (lf 21220056094) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 6020685853350202382) (lf 7190830493237302) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 63299281) (lf 22048950286) (lf 63299281) (lf 63299281))) (node (node (lf 9857679021582344) (lf 6765864145661968) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8739122741) (lf 6556135522326568) (lf 8739122741) (lf 8739122741)) (node (lf 108179) (lf 7895893671979072) (lf 108179) (lf 108179)) (node (lf 218385) (lf 6486176410133524) (lf 218385) (lf 218385)))) (node (node (node (lf 10228231) (lf 215375) (lf 6485628801799204) (lf 10228231)) (node (lf 14103629349) (lf 7262018771392528) (lf 14103629349) (lf 14103629349)) (node (lf 17071677) (lf 7894516598079532) (lf 17071677) (lf 17071677)) (node (lf 58983) (lf 12668296261682) (lf 58983) (lf 58983))) (node (node (lf 9434636550935556) (lf 13423423281176) (lf 6697697913892906) (lf 9434636550935556)) (node (lf 8199096845) (lf 6768201681630232) (lf 8199096845) (lf 8199096845)) (node (lf 29180138181) (lf 12806265531444) (lf 29180138181) (lf 29180138181)) (node (lf 16524007557288) (lf 25269663756) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 7330463521249416) (lf 30089971252) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 91699) (lf 14589757515806) (lf 91699) (lf 91699)) (node (lf 15187877453) (lf 8458842287417398) (lf 15187877453) (lf 15187877453)) (node (lf 13096848487663668) (lf 8385307078052878) (lf 13096848487663668) (lf 13096848487663668))) (node (node (lf 15482395) (lf 7258857675439120) (lf 15482395) (lf 15482395)) (node (lf 16257413657) (lf 13766462826536) (lf 16257413657) (lf 16257413657)) (node (lf 45591) (lf 8459669337063496) (lf 45591) (lf 45591)) (node (lf 218399) (lf 23665336356) (lf 218399) (lf 218399)))) (node (node (node (lf 3359904261) (lf 207763) (lf 8386134664569892) (lf 3359904261)) (node (lf 23800925861) (lf 10878092065816) (lf 23800925861) (lf 23800925861)) (node (lf 102083) (lf 8458840945240108) (lf 102083) (lf 102083)) (node (lf 27576901) (lf 22047377416) (lf 27576901) (lf 27576901))) (node (node (lf 7189451020506244) (lf 26213902366) (lf 8597242509288496) (lf 7189451020506244)) (node (lf 6589009423) (lf 7261744967225368) (lf 6589009423) (lf 6589009423)) (node (lf 20223499) (lf 13769684058164) (lf 20223499) (lf 20223499)) (node (lf 120493) (lf 6204150601765900) (lf 120493) (lf 120493))) (node (node (lf 11422411269) (lf 16518895689786) (lf 11422411269) (lf 11422411269)) (node (lf 15717393957) (lf 7894102402167838) (lf 15717393957) (lf 15717393957)) (node (lf 15187874321) (lf 8458018190561338) (lf 15187874321) (lf 15187874321)) (node (lf 6777679273082794040) (lf 7331287736023054) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 49362060) (lf 6767238535206928) (lf 49362060) (lf 49362060)) (node (lf 16524801579) (lf 8457466018824232) (lf 16524801579) (lf 16524801579)) (node (lf 111193) (lf 8459670947676244) (lf 111193) (lf 111193)) (node (lf 210223) (lf 23666909226) (lf 210223) (lf 210223))))) (node (node (node (node (lf 75403) (lf 211265) (lf 25279625266) (lf 75403)) (node (lf 7125357093) (lf 14038120556560) (lf 7125357093) (lf 7125357093)) (node (lf 49641133) (lf 12530044397612) (lf 49641133) (lf 49641133)) (node (lf 47643) (lf 14525079779342) (lf 47643) (lf 47643))) (node (node (lf 27017945737) (lf 205173) (lf 6696735304340518) (lf 27017945737)) (node (lf 6486041818646664) (lf 7259820821862424) (lf 6486041818646664) (lf 6486041818646664)) (node (lf 20746823) (lf 24459111470) (lf 20746823) (lf 20746823)) (node (lf 62771943) (lf 7330049980126216) (lf 62771943) (lf 62771943))) (node (node (lf 14177456166022) (lf 13425307579436) (lf 8176267260102706) (lf 14177456166022)) (node (lf 15179472401) (lf 11840968480798) (lf 15179472401) (lf 15179472401)) (node (lf 53843597) (lf 27680349236) (lf 53843597) (lf 53843597)) (node (lf 62770895) (lf 7331012589678604) (lf 62770895) (lf 62770895))) (node (node (lf 41758355) (lf 15421668114516) (lf 41758355) (lf 41758355)) (node (lf 5588619149531696150) (lf 14040011151390) (lf 5588619149531696150) (lf 5588619149531696150)) (node (lf 32405562001) (lf 7895069038252096) (lf 32405562001) (lf 32405562001)) (node (lf 222127) (lf 8596276678510612) (lf 222127) (lf 222127)))) (node (node (node (lf 39129733) (lf 211273) (lf 31993683006) (lf 39129733)) (node (lf 24606232199) (lf 12801181512720) (lf 24606232199) (lf 24606232199)) (node (lf 8470158879) (lf 12530061700140) (lf 8470158879) (lf 8470158879)) (node (lf 48719) (lf 60925544) (lf 48719) (lf 48719))) (node (node (lf 53287563) (lf 26210229264) (lf 6486041923969066) (lf 53287563)) (node (lf 16105367230090) (lf 14176633776152) (lf 16105367230090) (lf 16105367230090)) (node (lf 14112034313) (lf 14595931543598) (lf 14112034313) (lf 14112034313)) (node (lf 6489413298765219880) (lf 6624438924614668) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 19499129481) (lf 30115938350) (lf 8177093236006972) (lf 19499129481)) (node (lf 32397157037) (lf 13765120646174) (lf 32397157037) (lf 32397157037)) (node (lf 32132931215) (lf 7472855227863094) (lf 32132931215) (lf 32132931215)) (node (lf 63296209) (lf 23928005646) (lf 63296209) (lf 63296209))) (node (node (lf 24870464137) (lf 7469551592681488) (lf 24870464137) (lf 24870464137)) (node (lf 16257413687) (lf 7470929203451944) (lf 16257413687) (lf 16257413687)) (node (lf 6128138514200037396) (lf 15418964099136) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 199957) (lf 7330601346556948) (lf 199957) (lf 199957)))) (node (node (node (lf 18632199) (lf 211285) (lf 8174478674646052) (lf 18632199)) (node (lf 7661178377) (lf 14038132103184) (lf 7661178377) (lf 7661178377)) (node (lf 11263474171670576) (lf 7472853885685804) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 120549) (lf 14527776202812) (lf 120549) (lf 120549))) (node (node (lf 38083211) (lf 13425302336536) (lf 6697972791801898) (lf 38083211)) (node (lf 45438605) (lf 7471889128649752) (lf 45438605) (lf 45438605)) (node (lf 31329723081) (lf 14592978742324) (lf 31329723081) (lf 31329723081)) (node (lf 16524007018664) (lf 31175266316) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 75283) (lf 13425310200886) (lf 75283) (lf 75283)) (node (lf 32529542323) (lf 6556821374921758) (lf 32529542323) (lf 32529542323)) (node (lf 10892382737) (lf 16517133557814) (lf 10892382737) (lf 10892382737)) (node (lf 32946899156) (lf 8385581955961870) (lf 32946899156) (lf 32946899156))) (node (node (lf 95899) (lf 10877036149776) (lf 95899) (lf 95899)) (node (lf 24878338713) (lf 15415736559656) (lf 24878338713) (lf 24878338713)) (node (lf 6165082517612825622) (lf 8458432923343948) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 202021) (lf 25544391716) (lf 202021) (lf 202021)))) (node (node (node (lf 9808654857) (lf 217441) (lf 6908803342692388) (lf 9808654857)) (node (lf 24876765863) (lf 7258858749180952) (lf 24876765863) (lf 24876765863)) (node (lf 13578312261) (lf 16515791380524) (lf 13578312261) (lf 13578312261)) (node (lf 26511909) (lf 25268615176) (lf 26511909) (lf 26511909))) (node (node (lf 6316368399) (lf 13770109259806) (lf 8597654826151984) (lf 6316368399)) (node (lf 14910510631) (lf 7262019845134360) (lf 14910510631) (lf 14910510631)) (node (lf 53843595) (lf 15418957791284) (lf 53843595) (lf 53843595)) (node (lf 123597) (lf 6696731814679564) (lf 123597) (lf 123597))) (node (node (lf 55913107) (lf 14182435036224) (lf 55913107) (lf 55913107)) (node (lf 15719494197) (lf 7190827272011806) (lf 15719494197) (lf 15719494197)) (node (lf 28105874065) (lf 7895343110854714) (lf 28105874065) (lf 28105874065)) (node (lf 126190) (lf 8176262428264462) (lf 126190) (lf 126190))) (node (node (lf 10069194215795726) (lf 7893138450438160) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 25685227187) (lf 7895065817026600) (lf 25685227187) (lf 25685227187)) (node (lf 23374361) (lf 14519709476872) (lf 23374361) (lf 23374361)) (node (lf 220463) (lf 25545964586) (lf 220463) (lf 220463))))) (node (node (node (node (lf 68101) (lf 219457) (lf 25549634616) (lf 68101)) (node (lf 5263726381305709572) (lf 16512031156240) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 99005) (lf 14179318130732) (lf 99005) (lf 99005)) (node (lf 63051) (lf 44607018) (lf 63051) (lf 63051))) (node (node (lf 7047339141565572) (lf 213369) (lf 8174891259944998) (lf 7047339141565572)) (node (lf 8175442375036040) (lf 11840182573080) (lf 8175442375036040) (lf 8175442375036040)) (node (lf 60658375) (lf 24995984430) (lf 60658375) (lf 60658375)) (node (lf 64872167) (lf 8175436989231112) (lf 64872167) (lf 64872167))) (node (node (lf 10876100109) (lf 15416273438252) (lf 7331293373167672) (lf 10876100109)) (node (lf 15179471377) (lf 6767240414255134) (lf 15179471377) (lf 15179471377)) (node (lf 53840525) (lf 16522768597044) (lf 53840525) (lf 53840525)) (node (lf 15195755057) (lf 7331287467587596) (lf 15195755057) (lf 15195755057))) (node (node (lf 48049799) (lf 30115950688) (lf 48049799) (lf 48049799)) (node (lf 25684176535) (lf 14177450105886) (lf 25684176535) (lf 25684176535)) (node (lf 8459670569719952) (lf 7473131447949376) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 212235) (lf 6485626654315540) (lf 212235) (lf 212235)))) (node (node (node (lf 43326085) (lf 221513) (lf 32810002536) (lf 43326085)) (node (lf 30917873831) (lf 7472300371771408) (lf 30917873831) (lf 30917873831)) (node (lf 50691767) (lf 7471891813004332) (lf 50691767) (lf 50691767)) (node (lf 25475665) (lf 14523743364132) (lf 25475665) (lf 25475665))) (node (node (lf 44906123) (lf 13770105589776) (lf 8174891796815914) (lf 44906123)) (node (lf 8200149547) (lf 20432578584) (lf 8200149547) (lf 8200149547)) (node (lf 14114132489) (lf 15420836846638) (lf 14114132489) (lf 14114132489)) (node (lf 6489413298764681256) (lf 6202638773266444) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 28089589385) (lf 26221245492) (lf 8600957656027216) (lf 28089589385)) (node (lf 32392958609) (lf 16513910201374) (lf 32392958609) (lf 32392958609)) (node (lf 16383207118022) (lf 7473130105772086) (lf 16383207118022) (lf 16383207118022)) (node (lf 16593398636720) (lf 26343933966) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 14863981684872) (lf 5921851526102032) (lf 14863981684872) (lf 14863981684872)) (node (lf 8739121705) (lf 22562233384) (lf 8739121705) (lf 8739121705)) (node (lf 32939281045) (lf 7895344989902920) (lf 32939281045) (lf 32939281045)) (node (lf 214297) (lf 8597651068055572) (lf 214297) (lf 214297)))) (node (node (node (lf 52236935) (lf 221525) (lf 6626778608066596) (lf 52236935)) (node (lf 6587435529) (lf 14175571057680) (lf 6587435529) (lf 6587435529)) (node (lf 25953661617) (lf 7895341231806508) (lf 25953661617) (lf 25953661617)) (node (lf 124647) (lf 5990982246471688) (lf 124647) (lf 124647))) (node (node (lf 23257750149) (lf 14044985595928) (lf 8386822664648746) (lf 23257750149)) (node (lf 49636013) (lf 7050088977301528) (lf 49636013) (lf 49636013)) (node (lf 7614145052117128) (lf 13219120837684) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 120523) (lf 6203738284902412) (lf 120523) (lf 120523))) (node (node (lf 40708755) (lf 16518894641206) (lf 40708755) (lf 40708755)) (node (lf 8202250803) (lf 7471615056047134) (lf 8202250803) (lf 8202250803)) (node (lf 13040392777) (lf 7472306008916026) (lf 13040392777) (lf 13040392777)) (node (lf 64874167) (lf 8385994272825358) (lf 64874167) (lf 64874167))) (node (node (lf 49100435) (lf 6766963657297936) (lf 49100435) (lf 49100435)) (node (lf 25818393752) (lf 8456778824051752) (lf 25818393752) (lf 25818393752)) (node (lf 111255) (lf 8459669873934412) (lf 111255) (lf 111255)) (node (lf 197927) (lf 32792176676) (lf 197927) (lf 197927)))) (node (node (node (lf 22720877191) (lf 200035) (lf 8597653215539236) (lf 22720877191)) (node (lf 31321313959) (lf 6063277284020248) (lf 31321313959) (lf 31321313959)) (node (lf 5840189336935760900) (lf 26862446638) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196965) (lf 31174217736) (lf 61196965) (lf 61196965))) (node (node (lf 21378702987) (lf 16518888349726) (lf 8386823469955120) (lf 21378702987)) (node (lf 5444222897855681550) (lf 7473263518194712) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 105037) (lf 14183076237364) (lf 105037) (lf 105037)) (node (lf 117421) (lf 8596687921632268) (lf 117421) (lf 117421))) (node (node (lf 55913093) (lf 26222850112) (lf 55913093) (lf 55913093)) (node (lf 8201194005) (lf 8457464676646942) (lf 8201194005) (lf 8201194005)) (node (lf 32405562063) (lf 7895480549809210) (lf 32405562063) (lf 32405562063)) (node (lf 64609470) (lf 23929578516) (lf 64609470) (lf 64609470))) (node (node (lf 5155429569463331854) (lf 12526286298128) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 25684694683) (lf 16515254509608) (lf 25684694683) (lf 25684694683)) (node (lf 31765065) (lf 14521856968712) (lf 31765065) (lf 31765065)) (node (lf 212277) (lf 31988440106) (lf 212277) (lf 212277)))))) (node (node (node (node (node (lf 69253) (lf 217399) (lf 25547537456) (lf 69253)) (node (lf 25543128206) (lf 15412515331088) (lf 25543128206) (lf 25543128206)) (node (lf 8740173365) (lf 13766999694380) (lf 8740173365) (lf 8740173365)) (node (lf 56994457) (lf 14521858017292) (lf 56994457) (lf 56994457))) (node (node (lf 20573393541) (lf 205711) (lf 8597928093448228) (lf 20573393541)) (node (lf 24874666633) (lf 11840163174424) (lf 24874666633) (lf 24874666633)) (node (lf 28642216581) (lf 32241641518) (lf 28642216581) (lf 28642216581)) (node (lf 64342693) (lf 8174062599686152) (lf 64342693) (lf 64342693))) (node (node (lf 27824823947) (lf 26216523816) (lf 7331017689952306) (lf 27824823947)) (node (lf 6589012497) (lf 14588961663000) (lf 6589012497) (lf 6589012497)) (node (lf 11687544482993164) (lf 14183613110324) (lf 11687544482993164) (lf 11687544482993164)) (node (lf 12885191691914286) (lf 7330462833860620) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 14429715) (lf 26894725192) (lf 14429715) (lf 14429715)) (node (lf 5552520258781471764) (lf 7895064474849310) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 28105347729) (lf 14593525065786) (lf 28105347729) (lf 28105347729)) (node (lf 197891) (lf 5992633124538388) (lf 197891) (lf 197891)))) (node (node (node (lf 5511685) (lf 202053) (lf 26355992636) (lf 5511685)) (node (lf 30645766788) (lf 12526303603728) (lf 30645766788) (lf 30645766788)) (node (lf 8740697631) (lf 6767929488075820) (lf 8740697631) (lf 8740697631)) (node (lf 108187) (lf 55408700) (lf 108187) (lf 108187))) (node (node (lf 3938827) (lf 221561) (lf 8175441015762982) (lf 3938827)) (node (lf 14376787499) (lf 16513104895000) (lf 14376787499) (lf 14376787499)) (node (lf 8106588688450694) (lf 15418957791278) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8671741968485542) (lf 8176261622958088) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 10876099081) (lf 26217607212) (lf 8176268065409080) (lf 10876099081)) (node (lf 5480322201191733288) (lf 7893140329486366) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 6020121941324106766) (lf 7894105623393334) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 29663793) (lf 8177086793555980) (lf 29663793) (lf 29663793))) (node (node (lf 9857679021583380) (lf 10464701460496) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 8668024526163094) (lf 16513912332318) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 109267) (lf 7895481355115584) (lf 109267) (lf 109267)) (node (lf 213265) (lf 6486038971179028) (lf 213265) (lf 213265)))) (node (node (node (lf 6907426824589445) (lf 221517) (lf 8174203796737060) (lf 6907426824589445)) (node (lf 6587436581) (lf 7472850127589392) (lf 6587436581) (lf 6587436581)) (node (lf 50163359) (lf 7190829151060012) (lf 50163359) (lf 50163359)) (node (lf 115408) (lf 14525086070822) (lf 115408) (lf 115408))) (node (node (lf 10339228165) (lf 16518884679696) (lf 8175029235770410) (lf 10339228165)) (node (lf 8200149541) (lf 7893826718952472) (lf 8200149541) (lf 8200149541)) (node (lf 31325523653) (lf 16522768597038) (lf 31325523653) (lf 31325523653)) (node (lf 31332864681) (lf 22853735436) (lf 31332864681) (lf 31332864681))) (node (node (lf 28097979017) (lf 27700010036) (lf 28097979017) (lf 28097979017)) (node (lf 16518490708112) (lf 13765120649246) (lf 16518490708112) (lf 16518490708112)) (node (lf 107089) (lf 7895480012938294) (lf 107089) (lf 107089)) (node (lf 16937804211378) (lf 6625951021549582) (lf 16937804211378) (lf 16937804211378))) (node (node (lf 79387) (lf 6766276462525456) (lf 79387) (lf 79387)) (node (lf 16255314457) (lf 12529507526696) (lf 16255314457) (lf 16255314457)) (node (lf 48729) (lf 14183087250504) (lf 48729) (lf 48729)) (node (lf 213279) (lf 8599300335509524) (lf 213279) (lf 213279)))) (node (node (node (lf 52252295) (lf 221527) (lf 6626916047021092) (lf 52252295)) (node (lf 14107828777) (lf 15412521648144) (lf 14107828777) (lf 14107828777)) (node (lf 35395) (lf 8458428628376620) (lf 35395) (lf 35395)) (node (lf 16661580728514) (lf 6202225919532040) (lf 16661580728514) (lf 16661580728514))) (node (node (lf 45423237) (lf 13422887981086) (lf 6486180168229936) (lf 45423237)) (node (lf 6589011495) (lf 8457463871340568) (lf 6589011495) (lf 6589011495)) (node (lf 104011) (lf 15418152481844) (lf 104011) (lf 104011)) (node (lf 123627) (lf 8174063136557068) (lf 123627) (lf 123627))) (node (node (lf 76309) (lf 14182433463354) (lf 76309) (lf 76309)) (node (lf 8201201173) (lf 7049677465744414) (lf 8201201173) (lf 8201201173)) (node (lf 15187876369) (lf 7261749530628154) (lf 15187876369) (lf 15187876369)) (node (lf 31779433) (lf 8175437794537486) (lf 31779433) (lf 31779433))) (node (node (lf 49621645) (lf 11839089432592) (lf 49621645) (lf 49621645)) (node (lf 8471737907) (lf 8457053701960744) (lf 8471737907) (lf 8471737907)) (node (lf 102039) (lf 8459670142369870) (lf 102039) (lf 102039)) (node (lf 197931) (lf 25544916006) (lf 197931) (lf 197931))))) (node (node (node (node (lf 71303) (lf 215355) (lf 31990012976) (lf 71303)) (node (lf 20003) (lf 12801165256720) (lf 20003) (lf 20003)) (node (lf 50690747) (lf 15416273427500) (lf 50690747) (lf 50690747)) (node (lf 15422343712920) (lf 14525079255052) (lf 15422343712920) (lf 15422343712920))) (node (node (lf 27017941637) (lf 216433) (lf 8600951750447140) (lf 27017941637)) (node (lf 31321318057) (lf 6767239608948760) (lf 31321318057) (lf 31321318057)) (node (lf 8036632260609156) (lf 14592978742318) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27577895) (lf 6204150064894984) (lf 27577895) (lf 27577895))) (node (node (lf 14175577117830) (lf 16518890971176) (lf 8386823738390578) (lf 14175577117830)) (node (lf 15179472425) (lf 6063278089326622) (lf 15179472425) (lf 15179472425)) (node (lf 28105348749) (lf 27411912756) (lf 28105348749) (lf 28105348749)) (node (lf 63299303) (lf 6626912825795596) (lf 63299303) (lf 63299303))) (node (node (lf 41759383) (lf 15420862808142) (lf 41759383) (lf 41759383)) (node (lf 5586648824694721558) (lf 7473126884546590) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32405562057) (lf 7191381591232576) (lf 32405562057) (lf 32405562057)) (node (lf 207763) (lf 6625951826855956) (lf 207763) (lf 207763)))) (node (node (node (lf 18098693) (lf 197959) (lf 32798468156) (lf 18098693)) (node (lf 7394315783) (lf 7471888054907920) (lf 7394315783) (lf 7394315783)) (node (lf 8471211567) (lf 7471616935095340) (lf 8471211567) (lf 8471211567)) (node (lf 25475661) (lf 55412804) (lf 25475661) (lf 25475661))) (node (node (lf 37558923) (lf 211867) (lf 8386822127777830) (lf 37558923)) (node (lf 25009673866) (lf 13214557431832) (lf 25009673866) (lf 25009673866)) (node (lf 9816541705) (lf 14183076237358) (lf 9816541705) (lf 9816541705)) (node (lf 16270021161) (lf 5991120222297100) (lf 16270021161) (lf 16270021161))) (node (node (lf 9575653213215756) (lf 26894700590) (lf 7331843665856572) (lf 9575653213215756)) (node (lf 25950509737) (lf 12528165346334) (lf 25950509737) (lf 25950509737)) (node (lf 32132931275) (lf 7894517940256822) (lf 32132931275) (lf 32132931275)) (node (lf 63299249) (lf 22317386766) (lf 63299249) (lf 63299249))) (node (node (lf 20574972553) (lf 7047339124469776) (lf 20574972553) (lf 20574972553)) (node (lf 7664855577) (lf 6767241756432424) (lf 7664855577) (lf 7664855577)) (node (lf 109141) (lf 8458843629594688) (lf 109141) (lf 109141)) (node (lf 220433) (lf 6626913899537428) (lf 220433) (lf 220433)))) (node (node (node (lf 18616839) (lf 216399) (lf 6626366291203108) (lf 18616839)) (node (lf 7663276583) (lf 7473125005498384) (lf 7663276583) (lf 7663276583)) (node (lf 17070649) (lf 8457466555695148) (lf 17070649) (lf 17070649)) (node (lf 58915) (lf 14524552343602) (lf 58915) (lf 58915))) (node (node (lf 4830535838627795972) (lf 26212326424) (lf 6908804147998762) (lf 4830535838627795972)) (node (lf 23801976461) (lf 7049676660438040) (lf 23801976461) (lf 23801976461)) (node (lf 28104297097) (lf 13218583964724) (lf 28104297097) (lf 28104297097)) (node (lf 8460291869348008) (lf 25538100236) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 14317311564940) (lf 30115938356) (lf 14317311564940) (lf 14317311564940)) (node (lf 7933291059) (lf 15414394382366) (lf 7933291059) (lf 7933291059)) (node (lf 10892384785) (lf 14592988194870) (lf 10892384785) (lf 10892384785)) (node (lf 13096641922902068) (lf 6626363338413070) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 81563) (lf 7469963909544976) (lf 81563) (lf 81563)) (node (lf 16255308313) (lf 14041341782056) (lf 16255308313) (lf 16255308313)) (node (lf 60999) (lf 15420037840968) (lf 60999) (lf 60999)) (node (lf 220447) (lf 23933772836) (lf 220447) (lf 220447)))) (node (node (node (lf 5509489161) (lf 211297) (lf 8597240898675748) (lf 5509489161)) (node (lf 24874667685) (lf 6766277536267288) (lf 24874667685) (lf 24874667685)) (node (lf 104131) (lf 14591646017580) (lf 104131) (lf 104131)) (node (lf 27576869) (lf 22852686856) (lf 27576869) (lf 27576869))) (node (node (lf 73231) (lf 13424767036446) (lf 6627329974497328) (lf 73231)) (node (lf 14911036967) (lf 7472851201331224) (lf 14911036967) (lf 14911036967)) (node (lf 28089931) (lf 14044563013684) (lf 28089931) (lf 28089931)) (node (lf 123621) (lf 6274519346467852) (lf 123621) (lf 123621))) (node (node (lf 9716666117399556) (lf 26221277242) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 15717393941) (lf 8457052359783454) (lf 15717393941) (lf 15717393941)) (node (lf 15192072721) (lf 13768891338810) (lf 15192072721) (lf 15192072721)) (node (lf 125629) (lf 8175712672446478) (lf 125629) (lf 125629))) (node (node (lf 25273378956) (lf 7189451003418640) (lf 25273378956) (lf 25273378956)) (node (lf 5658706694147429402) (lf 13216719601704) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 25473621) (lf 15421648453716) (lf 25473621) (lf 25473621)) (node (lf 213295) (lf 23935345706) (lf 213295) (lf 213295))))) (node (node (node (node (lf 99979) (lf 213313) (lf 27963990066) (lf 99979)) (node (lf 13569907237) (lf 14175560034320) (lf 13569907237) (lf 13569907237)) (node (lf 96955) (lf 12804923353132) (lf 96955) (lf 96955)) (node (lf 48715) (lf 14521860114452) (lf 48715) (lf 48715))) (node (node (lf 27022140041) (lf 207221) (lf 6274935152992294) (lf 27022140041)) (node (lf 8175442375036068) (lf 7470927055968280) (lf 8175442375036068) (lf 8175442375036068)) (node (lf 20745735) (lf 13219120837678) (lf 20745735) (lf 20745735)) (node (lf 64869095) (lf 6626774849970184) (lf 64869095) (lf 64869095))) (node (node (lf 74257) (lf 13426112888876) (lf 8177091893829682) (lf 74257)) (node (lf 8737020457) (lf 11840970053662) (lf 8737020457) (lf 8737020457)) (node (lf 54893253) (lf 15421642156084) (lf 54893253) (lf 54893253)) (node (lf 16524813913294) (lf 8175437526102028) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 48049811) (lf 16521179750484) (lf 48049811) (lf 48049811)) (node (lf 5588619561984085014) (lf 7473264323501086) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 8459670569720008) (lf 8458018995867712) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 198921) (lf 6203876797598740) (lf 198921) (lf 198921)))) (node (node (node (lf 43324037) (lf 213321) (lf 31189946436) (lf 43324037)) (node (lf 31052354215) (lf 7050087903559696) (lf 31052354215) (lf 31052354215)) (node (lf 25954186935) (lf 6768204365984812) (lf 25954186935) (lf 25954186935)) (node (lf 48671) (lf 62498414) (lf 48671) (lf 48671))) (node (node (lf 40705675) (lf 26210232336) (lf 6626779413372970) (lf 40705675)) (node (lf 31455794826) (lf 14588952209432) (lf 31455794826) (lf 31455794826)) (node (lf 14114132549) (lf 15420568410158) (lf 14114132549) (lf 14114132549)) (node (lf 6489131342348980264) (lf 7328126371634188) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 23794622093) (lf 32263430190) (lf 8388199470112828) (lf 23794622093)) (node (lf 32392960657) (lf 14039999601694) (lf 32392960657) (lf 32392960657)) (node (lf 27836386959) (lf 7895067696074806) (lf 27836386959) (lf 27836386959)) (node (lf 63296177) (lf 24733315086) (lf 63296177) (lf 63296177))) (node (node (lf 29173822101) (lf 7891764060893200) (lf 29173822101) (lf 29173822101)) (node (lf 7664849433) (lf 7893141671663656) (lf 7664849433) (lf 7664849433)) (node (lf 6128983214411523092) (lf 16518475735104) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 206101) (lf 8597238751192084) (lf 206101) (lf 206101)))) (node (node (node (lf 37556871) (lf 212309) (lf 8596691142857764) (lf 37556871)) (node (lf 14107824679) (lf 7473262444452880) (lf 14107824679) (lf 14107824679)) (node (lf 25954187961) (lf 7895066353897516) (lf 25954187961) (lf 25954187961)) (node (lf 124645) (lf 15971289976900) (lf 124645) (lf 124645))) (node (node (lf 45423243) (lf 13426107645976) (lf 6909079025907754) (lf 45423243)) (node (lf 25413638821) (lf 7894101596861464) (lf 25413638821) (lf 25413638821)) (node (lf 29180138121) (lf 15417615608884) (lf 29180138121) (lf 29180138121)) (node (lf 120427) (lf 31980575756) (lf 120427) (lf 120427))) (node (node (lf 13380115) (lf 13426115510326) (lf 13380115) (lf 13380115)) (node (lf 32528492178) (lf 6767927609027614) (lf 32528492178) (lf 32528492178)) (node (lf 15192072783) (lf 7050093540704314) (lf 15192072783) (lf 15192072783)) (node (lf 126583) (lf 6486038165872654) (lf 126583) (lf 126583))) (node (node (lf 41760403) (lf 6063276210278416) (lf 41760403) (lf 41760403)) (node (lf 25952604825) (lf 16515252381736) (lf 25952604825) (lf 25952604825)) (node (lf 111315) (lf 7895895282591820) (lf 111315) (lf 111315)) (node (lf 204069) (lf 26349701156) (lf 204069) (lf 204069)))) (node (node (node (lf 4758336132710927364) (lf 218465) (lf 7331015810904100) (lf 4758336132710927364)) (node (lf 23800925833) (lf 7469964983286808) (lf 23800925833) (lf 23800925833)) (node (lf 11428727301) (lf 24441808942) (lf 11428727301) (lf 11428727301)) (node (lf 119525) (lf 25537051656) (lf 119525) (lf 119525))) (node (node (lf 10611335695) (lf 14044987168798) (lf 6909079831214128) (lf 10611335695)) (node (lf 14910510607) (lf 7473126079240216) (lf 14910510607) (lf 14910510607)) (node (lf 54367883) (lf 16518473613364) (lf 54367883) (lf 54367883)) (node (lf 123565) (lf 6907838048785420) (lf 123565) (lf 123565))) (node (node (lf 40184453) (lf 14594751899712) (lf 40184453) (lf 40184453)) (node (lf 7664323093) (lf 7261196016713758) (lf 7664323093) (lf 7664323093)) (node (lf 30253883081) (lf 8458293068470330) (lf 30253883081) (lf 30253883081)) (node (lf 126142) (lf 22050523156) (lf 126142) (lf 126142))) (node (node (lf 10069198377858070) (lf 8456088408053776) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 25685227179) (lf 8458290652551208) (lf 25685227179) (lf 25685227179)) (node (lf 25473609) (lf 35694088) (lf 25473609) (lf 25473609)) (node (lf 198961) (lf 26351274026) (lf 198961) (lf 198961))))) (node (node (node (node (lf 3412485) (lf 220481) (lf 26354944056) (lf 3412485)) (node (lf 23264053893) (lf 19358836752) (lf 23264053893) (lf 23264053893)) (node (lf 96941) (lf 15416273430572) (lf 96941) (lf 96941)) (node (lf 38427) (lf 55399466) (lf 38427) (lf 38427))) (node (node (lf 7048438653193348) (lf 214393) (lf 8597103728156710) (lf 7048438653193348)) (node (lf 8175442375035016) (lf 20414749720) (lf 8175442375035016) (lf 8175442375035016)) (node (lf 52792967) (lf 13769684058158) (lf 52792967) (lf 52792967)) (node (lf 62770887) (lf 6909074462504968) (lf 62770887) (lf 62770887))) (node (node (lf 6581132809) (lf 15419380383788) (lf 8175718309591096) (lf 6581132809)) (node (lf 8737018385) (lf 7048715393062942) (lf 8737018385) (lf 8737018385)) (node (lf 14321218848908) (lf 30096277556) (lf 14321218848908) (lf 14321218848908)) (node (lf 29679185) (lf 8175712404011020) (lf 29679185) (lf 29679185))) (node (node (lf 6414433838244998) (lf 32263434352) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 33201943223) (lf 8458839066191902) (lf 33201943223) (lf 33201943223)) (node (lf 8459670569193616) (lf 7895343916161088) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 198925) (lf 6907839122527252) (lf 198925) (lf 198925)))) (node (node (node (lf 51714693) (lf 211277) (lf 5992772710976548) (lf 51714693)) (node (lf 30914203270) (lf 7894512839983120) (lf 30914203270) (lf 30914203270)) (node (lf 50691743) (lf 7894104281216044) (lf 50691743) (lf 50691743)) (node (lf 12391577405141072) (lf 14524548673572) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 53302923) (lf 14044983498768) (lf 8597104265027626) (lf 53302923)) (node (lf 6588487181) (lf 6767926803721240) (lf 6588487181) (lf 6588487181)) (node (lf 5912387943877872708) (lf 16520352668718) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 32407670473) (lf 6273007517968396) (lf 32407670473) (lf 32407670473))) (node (node (lf 28097979023) (lf 26222821428) (lf 28097979023) (lf 28097979023)) (node (lf 32397157009) (lf 21237881886) (lf 32397157009) (lf 32397157009)) (node (lf 14321487285390) (lf 7895342573983798) (lf 14321487285390) (lf 14321487285390)) (node (lf 124531) (lf 27954552846) (lf 124531) (lf 124531))) (node (node (lf 14868143221908) (lf 6062589015505936) (lf 14868143221908) (lf 14868143221908)) (node (lf 8739121689) (lf 14178781256744) (lf 8739121689) (lf 8739121689)) (node (lf 16796599297220) (lf 8458294947518536) (lf 16796599297220) (lf 16796599297220)) (node (lf 217369) (lf 6909076073117716) (lf 217369) (lf 217369)))) (node (node (node (lf 39657095) (lf 210263) (lf 7330466055086116) (lf 39657095)) (node (lf 14105727525) (lf 7895887229528080) (lf 14105727525) (lf 14105727525)) (node (lf 13288409755824) (lf 8458291189422124) (lf 13288409755824) (lf 13288409755824)) (node (lf 118467) (lf 6202088480577544) (lf 118467) (lf 118467))) (node (node (lf 27552717445) (lf 14182424550424) (lf 8598066337709098) (lf 27552717445)) (node (lf 46488205) (lf 7190826466705432) (lf 46488205) (lf 46488205)) (node (lf 8177095005538440) (lf 13768878748724) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 120491) (lf 6274107029604364) (lf 120491) (lf 120491))) (node (node (lf 47000211) (lf 26220228662) (lf 47000211) (lf 47000211)) (node (lf 7664330277) (lf 7893827524258846) (lf 7664330277) (lf 7664330277)) (node (lf 15187876425) (lf 7894518477127738) (lf 15187876425) (lf 15187876425)) (node (lf 126695) (lf 7330600541250574) (lf 126695) (lf 126695))) (node (node (lf 49100427) (lf 7189176125509648) (lf 49100427) (lf 49100427)) (node (lf 24878076056) (lf 7049678807921704) (lf 24878076056) (lf 24878076056)) (node (lf 108231) (lf 15420574711884) (lf 108231) (lf 108231)) (node (lf 200999) (lf 23665860646) (lf 200999) (lf 200999)))) (node (node (node (lf 27015844487) (lf 207203) (lf 6909078220601380) (lf 27015844487)) (node (lf 31317118601) (lf 11565286838296) (lf 31317118601) (lf 31317118601)) (node (lf 28642218693) (lf 27400366126) (lf 28642218693) (lf 28642218693)) (node (lf 125669) (lf 5851894024521736) (lf 125669) (lf 125669))) (node (node (lf 27821153931) (lf 26213937182) (lf 8597929704060976) (lf 27821153931)) (node (lf 5444222897855679502) (lf 8458425944022040) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 10891856397) (lf 14595394670644) (lf 10891856397) (lf 10891856397)) (node (lf 105133) (lf 6274931663331340) (lf 105133) (lf 105133))) (node (node (lf 14588969297028) (lf 14045667956808) (lf 14588969297028) (lf 14588969297028)) (node (lf 15719492133) (lf 13215377424414) (lf 15719492133) (lf 15719492133)) (node (lf 30253883025) (lf 8458430507424826) (lf 30253883025) (lf 30253883025)) (node (lf 31777377) (lf 24734887956) (lf 31777377) (lf 31777377))) (node (node (lf 25677346447) (lf 13213483686928) (lf 25677346447) (lf 25677346447)) (node (lf 13081982624938) (lf 23099104300) (lf 13081982624938) (lf 13081982624938)) (node (lf 23368217) (lf 14525078206472) (lf 23368217) (lf 23368217)) (node (lf 219445) (lf 32793749546) (lf 219445) (lf 219445)))))) (node (node (node (node (node (lf 71301) (lf 219447) (lf 26352846896) (lf 71301)) (node (lf 25543126158) (lf 16512031153168) (lf 25543126158) (lf 25543126158)) (node (lf 8740173357) (lf 14041878649900) (lf 8740173357) (lf 8740173357)) (node (lf 59093705) (lf 14522663326732) (lf 59093705) (lf 59093705))) (node (node (lf 22720877189) (lf 209263) (lf 8598065532402724) (lf 22720877189)) (node (lf 31321313957) (lf 11840164747288) (lf 31321313957) (lf 31321313957)) (node (lf 8036632798268098) (lf 31483950) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 60132005) (lf 6203875186985992) (lf 60132005) (lf 60132005))) (node (node (lf 27824823943) (lf 13426111840296) (lf 8386548860481586) (lf 27824823943)) (node (lf 15179472429) (lf 8459662894612504) (lf 15179472429) (lf 15179472429)) (node (lf 11687544079550476) (lf 14595931543604) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 6597218146260130862) (lf 8174887770284044) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 14433815) (lf 15420594372684) (lf 14433815) (lf 14433815)) (node (lf 93751) (lf 8458014432464926) (lf 93751) (lf 93751)) (node (lf 32405562061) (lf 8459667458015290) (lf 32405562061) (lf 32405562061)) (node (lf 199939) (lf 6203739358644244) (lf 199939) (lf 199939)))) (node (node (node (lf 9705989) (lf 204101) (lf 27966611516) (lf 9705989)) (node (lf 30646815364) (lf 6768200607888400) (lf 30646815364) (lf 30646815364)) (node (lf 8740695599) (lf 7049404466883628) (lf 8740695599) (lf 8740695599)) (node (lf 104091) (lf 49849918) (lf 104091) (lf 104091))) (node (node (lf 11278859) (lf 199555) (lf 6909078489036838) (lf 11278859)) (node (lf 5372023466279846922) (lf 20432575512) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 102985) (lf 16518473613358) (lf 102985) (lf 102985)) (node (lf 119401) (lf 8599298724896776) (lf 119401) (lf 119401))) (node (node (lf 10884489741) (lf 51144750) (lf 8598480533620792) (lf 10884489741)) (node (lf 5480321169996402704) (lf 8456090287101982) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 6020685853485732878) (lf 8457055581008950) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12955629020815408) (lf 19901458446) (lf 12955629020815408) (lf 12955629020815408))) (node (node (lf 5047131659050690568) (lf 6414020422152208) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8668436978551958) (lf 11842312230952) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 108227) (lf 8458431312731200) (lf 108227) (lf 108227)) (node (lf 215313) (lf 6626776460582932) (lf 215313) (lf 215313)))) (node (node (node (lf 69127) (lf 210255) (lf 6204153822991396) (lf 69127)) (node (lf 7661178405) (lf 7895062595801104) (lf 7661178405) (lf 7661178405)) (node (lf 13219823971486) (lf 7261197895761964) (lf 13219823971486) (lf 13219823971486)) (node (lf 59093200) (lf 14524551819312) (lf 59093200) (lf 59093200))) (node (node (lf 10346570253) (lf 26210267152) (lf 8597241703982122) (lf 10346570253)) (node (lf 6588484109) (lf 8456776676568088) (lf 6588484109) (lf 6588484109)) (node (lf 27030030985) (lf 30096277550) (lf 27030030985) (lf 27030030985)) (node (lf 32407655081) (lf 23659044876) (lf 32407655081) (lf 32407655081))) (node (node (lf 12114126772360) (lf 28505319476) (lf 12114126772360) (lf 12114126772360)) (node (lf 16518490706064) (lf 14039999604766) (lf 16518490706064) (lf 16518490706064)) (node (lf 10892384841) (lf 8458429970553910) (lf 10892384841) (lf 10892384841)) (node (lf 125557) (lf 6626088460504078) (lf 125557) (lf 125557))) (node (node (lf 8140307) (lf 7047751441333264) (lf 8140307) (lf 8140307)) (node (lf 8739115545) (lf 12804386482216) (lf 8739115545) (lf 8739115545)) (node (lf 45639) (lf 8458844703336520) (lf 45639) (lf 45639)) (node (lf 215327) (lf 22323153956) (lf 215327) (lf 215327)))) (node (node (node (lf 6977933276680327) (lf 210267) (lf 6697284791723044) (lf 6977933276680327)) (node (lf 14105727497) (lf 16512033284112) (lf 14105727497) (lf 14105727497)) (node (lf 36419) (lf 14179329154092) (lf 36419) (lf 36419)) (node (lf 117349) (lf 6624438387743752) (lf 117349) (lf 117349))) (node (node (lf 53811845) (lf 13423424854046) (lf 7330605104653360) (lf 53811845)) (node (lf 6589011471) (lf 13214572118040) (lf 6589011471) (lf 6589011471)) (node (lf 20748875) (lf 16517668303924) (lf 20748875) (lf 20748875)) (node (lf 63297197) (lf 8596275604768780) (lf 63297197) (lf 63297197))) (node (node (lf 11422411283) (lf 14594750326842) (lf 11422411283) (lf 11422411283)) (node (lf 15719492147) (lf 7190414955148318) (lf 15719492147) (lf 15719492147)) (node (lf 15192072777) (lf 7472855764734010) (lf 15192072777) (lf 15192072777)) (node (lf 31779385) (lf 8386544028643342) (lf 31779385) (lf 31779385))) (node (node (lf 40446092) (lf 11839091005456) (lf 40446092) (lf 40446092)) (node (lf 8202774059) (lf 7050091124785192) (lf 8202774059) (lf 8202774059)) (node (lf 126615) (lf 15420843147342) (lf 126615) (lf 126615)) (node (lf 199979) (lf 31182082086) (lf 199979) (lf 199979))))) (node (node (node (node (lf 75399) (lf 217403) (lf 32795322416) (lf 75399)) (node (lf 22051) (lf 13213483690000) (lf 22051) (lf 22051)) (node (lf 50690747) (lf 16515789249580) (lf 50690747) (lf 50690747)) (node (lf 48733) (lf 16795909023756) (lf 48733) (lf 48733))) (node (node (lf 27022135941) (lf 218023) (lf 6204154091426854) (lf 27022135941)) (node (lf 31319216777) (lf 7048714587756568) (lf 31319216777) (lf 31319216777)) (node (lf 8036632797480068) (lf 15417615608878) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 6485625043702792) (lf 29150759) (lf 29150759))) (node (node (lf 14177456430730) (lf 26217572396) (lf 8597929972496434) (lf 14177456430730)) (node (lf 8737021457) (lf 11566092144670) (lf 8737021457) (lf 8737021457)) (node (lf 53843653) (lf 15420836846644) (lf 53843653) (lf 53843653)) (node (lf 63299279) (lf 8597237677450252) (lf 63299279) (lf 63299279))) (node (node (lf 40185479) (lf 16520374444110) (lf 40185479) (lf 40185479)) (node (lf 5588619561984091174) (lf 7895339352758302) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 30253879953) (lf 7261750335934528) (lf 30253879953) (lf 30253879953)) (node (lf 218023) (lf 6696320571557908) (lf 218023) (lf 218023)))) (node (node (node (lf 18106885) (lf 206151) (lf 27967135806) (lf 18106885)) (node (lf 13838868007) (lf 7894100523119632) (lf 13838868007) (lf 13838868007)) (node (lf 8471211551) (lf 7893829403307052) (lf 8471211551) (lf 8471211551)) (node (lf 24422989) (lf 51428932) (lf 24422989) (lf 24422989))) (node (node (lf 40704651) (lf 13420736819216) (lf 8177090283216934) (lf 40704651)) (node (lf 31455795371) (lf 13764315342872) (lf 31455795371) (lf 31455795371)) (node (lf 14114132551) (lf 15420031537198) (lf 14114132551) (lf 14114132551)) (node (lf 15194165801) (lf 6202226456402956) (lf 15194165801) (lf 15194165801))) (node (node (lf 9575653213215752) (lf 27431573550) (lf 8176268602279996) (lf 9575653213215752)) (node (lf 23801975441) (lf 12803044301854) (lf 23801975441) (lf 23801975441)) (node (lf 28105873039) (lf 8457467897872438) (lf 28105873039) (lf 28105873039)) (node (lf 32409244337) (lf 22854259726) (lf 32409244337) (lf 32409244337))) (node (node (lf 24870465173) (lf 7188076613873680) (lf 24870465173) (lf 24870465173)) (node (lf 16255315509) (lf 7048716735240232) (lf 16255315509) (lf 16255315509)) (node (lf 15725791765) (lf 14594330372160) (lf 15725791765) (lf 15725791765)) (node (lf 212243) (lf 6697282644239380) (lf 212243) (lf 212243)))) (node (node (node (lf 10231303) (lf 218447) (lf 6696735035905060) (lf 10231303)) (node (lf 6587436553) (lf 7895337473710096) (lf 6587436553) (lf 6587436553)) (node (lf 17070641) (lf 13217256472620) (lf 17070641) (lf 17070641)) (node (lf 6381115388755739682) (lf 16795918985266) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 9434640309031940) (lf 26212329496) (lf 8175441552633898) (lf 9434640309031940)) (node (lf 46488235) (lf 7190414149841944) (lf 46488235) (lf 46488235)) (node (lf 31329718981) (lf 13768341875764) (lf 31329718981) (lf 31329718981)) (node (lf 16042568028328) (lf 26343409676) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 14317311564936) (lf 32263430196) (lf 14317311564936) (lf 14317311564936)) (node (lf 7933290003) (lf 16513910204446) (lf 7933290003) (lf 7933290003)) (node (lf 13040393801) (lf 8459666921144374) (lf 13040393801) (lf 13040393801)) (node (lf 64349909) (lf 7330050785432590) (lf 64349909) (lf 64349909))) (node (node (lf 79507) (lf 7892176377756688) (lf 79507) (lf 79507)) (node (lf 25952612009) (lf 14178781259816) (lf 25952612009) (lf 25952612009)) (node (lf 36375) (lf 16519549476936) (lf 36375) (lf 36375)) (node (lf 198949) (lf 24739082276) (lf 198949) (lf 198949)))) (node (node (node (lf 9804456457) (lf 213345) (lf 6627328363884580) (lf 9804456457)) (node (lf 22726658697) (lf 7047752515075096) (lf 22726658697) (lf 22726658697)) (node (lf 100933) (lf 8459665578967084) (lf 100933) (lf 100933)) (node (lf 30722629) (lf 23657996296) (lf 30722629) (lf 30722629))) (node (node (lf 4165213703) (lf 13425303909406) (lf 7331017421516848) (lf 4165213703)) (node (lf 14911036943) (lf 8458013627158552) (lf 14911036943) (lf 14911036943)) (node (lf 20747787) (lf 14182002491444) (lf 20747787) (lf 20747787)) (node (lf 63294157) (lf 6485625580573708) (lf 63294157) (lf 63294157))) (node (node (lf 40184467) (lf 13770118172736) (lf 40184467) (lf 40184467)) (node (lf 8202250789) (lf 12803060560926) (lf 8202250789) (lf 8202250789)) (node (lf 28105874121) (lf 7262024408537146) (lf 28105874121) (lf 28105874121)) (node (lf 125116) (lf 8386818906552334) (lf 125116) (lf 125116))) (node (node (lf 49358988) (lf 7259819748120592) (lf 49358988) (lf 49358988)) (node (lf 5660817894048293930) (lf 7191378370007080) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 23374409) (lf 16521160089684) (lf 23374409) (lf 23374409)) (node (lf 216367) (lf 24740655146) (lf 216367) (lf 216367))))) (node (node (node (node (lf 99987) (lf 215361) (lf 32795846706) (lf 99987)) (node (lf 5263725831013024772) (lf 14587878467600) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 50690733) (lf 13217241786412) (lf 50690733) (lf 50690733)) (node (lf 42571) (lf 55396388) (lf 42571) (lf 42571))) (node (node (lf 27022144137) (lf 203659) (lf 6486041387098150) (lf 27022144137)) (node (lf 8174891678910600) (lf 7893139524179992) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5876288089845695494) (lf 15418152481838) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61198023) (lf 8174887233413128) (lf 61198023) (lf 61198023))) (node (node (lf 2285640201) (lf 14594746656812) (lf 8599304362041394) (lf 2285640201)) (node (lf 8737020433) (lf 6415396690745374) (lf 8737020433) (lf 8737020433)) (node (lf 28105345677) (lf 16521157978164) (lf 28105345677) (lf 28105345677)) (node (lf 123505) (lf 8597649994313740) (lf 123505) (lf 123505))) (node (node (lf 41758343) (lf 28505337940) (lf 41758343) (lf 41758343)) (node (lf 25684176563) (lf 7895476791712798) (lf 25684176563) (lf 25684176563)) (node (lf 7895689420968080) (lf 13769696645184) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 200969) (lf 6204151675507732) (lf 200969) (lf 200969)))) (node (node (node (lf 51712645) (lf 214345) (lf 31193092176) (lf 51712645)) (node (lf 31048683143) (lf 7190825392963600) (lf 31048683143) (lf 31048683143)) (node (lf 25954186911) (lf 7049679344792620) (lf 25954186911) (lf 25954186911)) (node (lf 115297) (lf 14522132745252) (lf 115297) (lf 115297))) (node (node (lf 44899979) (lf 13425300239376) (lf 6908254392180778) (lf 44899979)) (node (lf 88621) (lf 15413589075992) (lf 88621) (lf 88621)) (node (lf 10890807817) (lf 16520084232238) (lf 10890807817) (lf 10890807817)) (node (lf 6489412817325690920) (lf 19900934156) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 28089589389) (lf 51179566) (lf 8389848737566780) (lf 28089589389)) (node (lf 25950507665) (lf 14589757512734) (lf 25950507665) (lf 25950507665)) (node (lf 32132404879) (lf 8458017653690422) (lf 32132404879) (lf 32132404879)) (node (lf 63283889) (lf 25270188046) (lf 63283889) (lf 63283889))) (node (node (lf 29173822089) (lf 8454714018508816) (lf 29173822089) (lf 29173822089)) (node (lf 16255315497) (lf 8456091629279272) (lf 16255315497) (lf 16255315497)) (node (lf 6128982939130169364) (lf 7262026287585352) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 211225) (lf 6627326216400916) (lf 211225) (lf 211225)))) (node (node (node (lf 39654023) (lf 217429) (lf 6274934884556836) (lf 39654023)) (node (lf 14103629321) (lf 7895474912664592) (lf 14103629321) (lf 14103629321)) (node (lf 25954187953) (lf 8458016311513132) (lf 25954187953) (lf 25954187953)) (node (lf 117443) (lf 5005819820644360) (lf 117443) (lf 117443))) (node (node (lf 53811851) (lf 13764315334168) (lf 7331291494119466) (lf 53811851)) (node (lf 46488229) (lf 8457051554477080) (lf 46488229) (lf 46488229)) (node (lf 31327621769) (lf 16517131430964) (lf 31327621769) (lf 31327621769)) (node (lf 29152811) (lf 32785885196) (lf 29152811) (lf 29152811))) (node (node (lf 4938833749578622995) (lf 14182432414774) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 32529540754) (lf 7049402587835422) (lf 32529540754) (lf 32529540754)) (node (lf 13040393745) (lf 7190831030108218) (lf 13040393745) (lf 13040393745)) (node (lf 31780407) (lf 6626775655276558) (lf 31780407) (lf 31780407))) (node (node (lf 41760395) (lf 11564211523600) (lf 41760395) (lf 41760395)) (node (lf 13219017609368) (lf 22580062248) (lf 13219017609368) (lf 13219017609368)) (node (lf 111303) (lf 8458845240207436) (lf 111303) (lf 111303)) (node (lf 207141) (lf 27960320036) (lf 207141) (lf 207141)))) (node (node (node (lf 4758337232222555140) (lf 220075) (lf 8175440747327524) (lf 4758337232222555140)) (node (lf 31319216807) (lf 8455127409114136) (lf 31319216807) (lf 31319216807)) (node (lf 5840188786643076100) (lf 24979728430) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64344805) (lf 26342361096) (lf 64344805) (lf 64344805))) (node (node (lf 10615529999) (lf 14182426123294) (lf 7331292299425840) (lf 10615529999)) (node (lf 14910508559) (lf 8458288505067544) (lf 14910508559) (lf 14910508559)) (node (lf 61707915) (lf 25801293876) (lf 61707915) (lf 61707915)) (node (lf 63281837) (lf 7330050516997132) (lf 63281837) (lf 63281837))) (node (node (lf 55915157) (lf 15419385626688) (lf 55915157) (lf 55915157)) (node (lf 15718443557) (lf 7472302250819614) (lf 15718443557) (lf 15718443557)) (node (lf 32401366729) (lf 14043769247802) (lf 32401366729) (lf 32401366729)) (node (lf 122046) (lf 22855832596) (lf 122046) (lf 122046))) (node (node (lf 10069198377858062) (lf 11839108831248) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 25685227163) (lf 8459665042096168) (lf 25685227163) (lf 25685227163)) (node (lf 31769177) (lf 55382024) (lf 31769177) (lf 31769177)) (node (lf 201009) (lf 27961892906) (lf 201009) (lf 201009))))) (node (node (node (node (lf 5509637) (lf 222127) (lf 27965562936) (lf 5509637)) (node (lf 23129574020) (lf 6767925729979408) (lf 23129574020) (lf 23129574020)) (node (lf 97855) (lf 16515789252652) (lf 97855) (lf 97855)) (node (lf 63003) (lf 46179888) (lf 63003) (lf 63003))) (node (node (lf 7048439726935172) (lf 215971) (lf 7330603762476070) (lf 7048439726935172)) (node (lf 87595) (lf 13214557428760) (lf 87595) (lf 87595)) (node (lf 60661447) (lf 14044563013678) (lf 60661447) (lf 60661447)) (node (lf 62770855) (lf 7331286930716680) (lf 62770855) (lf 62770855))) (node (node (lf 10876100105) (lf 16518892019756) (lf 8386824543696952) (lf 10876100105)) (node (lf 15179469329) (lf 7189452882466846) (lf 15179469329) (lf 15179469329)) (node (lf 106063) (lf 32243769396) (lf 106063) (lf 106063)) (node (lf 29679153) (lf 8386818638116876) (lf 29679153) (lf 29679153))) (node (node (lf 78361) (lf 5569595485728784) (lf 78361) (lf 78361)) (node (lf 25683650215) (lf 14589766969374) (lf 25683650215) (lf 25683650215)) (node (lf 43603) (lf 8458293873776704) (lf 43603) (lf 43603)) (node (lf 199949) (lf 8174476527162388) (lf 199949) (lf 199949)))) (node (node (node (lf 43330181) (lf 212301) (lf 6203878945082404) (lf 43330181)) (node (lf 15829951401606) (lf 8457462797598736) (lf 15829951401606) (lf 15829951401606)) (node (lf 25684700831) (lf 8457054238831660) (lf 25684700831) (lf 25684700831)) (node (lf 59093200) (lf 14525085546532) (lf 59093200) (lf 59093200))) (node (node (lf 7118946179815563) (lf 14182422453264) (lf 6486179362923562) (lf 7118946179815563)) (node (lf 8199099941) (lf 7049401782529048) (lf 8199099941) (lf 8199099941)) (node (lf 5911824443228325896) (lf 27680349230) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 31333388969) (lf 6484113752074252) (lf 31333388969) (lf 31333388969))) (node (node (lf 23794621065) (lf 26862446627) (lf 23794621065) (lf 23794621065)) (node (lf 13217941246096) (lf 12528165349406) (lf 13217941246096) (lf 13217941246096)) (node (lf 16383207117966) (lf 8458292531599414) (lf 16383207117966) (lf 16383207117966)) (node (lf 30729779) (lf 31175790606) (lf 30729779) (lf 30729779))) (node (node (lf 7612489329617032) (lf 10877016751120) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 16257413685) (lf 15415736556584) (lf 16257413685) (lf 16257413685)) (node (lf 14872050501780) (lf 7473269960645704) (lf 14872050501780) (lf 14872050501780)) (node (lf 218393) (lf 7331288541329428) (lf 218393) (lf 218393)))) (node (node (node (lf 43851399) (lf 214359) (lf 8174890991509540) (lf 43851399)) (node (lf 7661177353) (lf 8458837187143696) (lf 7661177353) (lf 7661177353)) (node (lf 25953925304) (lf 14041890199596) (lf 25953925304) (lf 25953925304)) (node (lf 124651) (lf 6624300948789256) (lf 124651) (lf 124651))) (node (node (lf 45425293) (lf 15419375140888) (lf 7331841249937450) (lf 45425293)) (node (lf 49633957) (lf 7261195211407384) (lf 49633957) (lf 49633957)) (node (lf 8177644761352328) (lf 14043757704244) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62772939) (lf 6485213263710220) (lf 62772939) (lf 62772939))) (node (node (lf 40709779) (lf 13426116558906) (lf 40709779) (lf 40709779)) (node (lf 7664330261) (lf 8456777481874462) (lf 7664330261) (lf 7664330261)) (node (lf 10891858449) (lf 8457468434743354) (lf 10891858449) (lf 10891858449)) (node (lf 126647) (lf 8386131711779854) (lf 126647) (lf 126647))) (node (node (lf 40708749) (lf 7259544870211600) (lf 40708749) (lf 40708749)) (node (lf 13219017609368) (lf 7190416297325608) (lf 13219017609368) (lf 13219017609368)) (node (lf 126675) (lf 16520086347852) (lf 126675) (lf 126675)) (node (lf 202023) (lf 23934297126) (lf 202023) (lf 202023)))) (node (node (node (lf 22722974343) (lf 201065) (lf 7331290688813092) (lf 22722974343)) (node (lf 24876765861) (lf 6766964731039768) (lf 24876765861) (lf 24876765861)) (node (lf 30789702341) (lf 27669325870) (lf 30789702341) (lf 30789702341)) (node (lf 117445) (lf 5992631513925640) (lf 117445) (lf 117445))) (node (node (lf 21378702983) (lf 13423427475496) (lf 7331842055243824) (lf 21378702983)) (node (lf 90673) (lf 14176644799512) (lf 90673) (lf 90673)) (node (lf 11687544482993220) (lf 15420031537204) (lf 11687544482993220) (lf 11687544482993220)) (node (lf 16524141238444) (lf 6486037897437196) (lf 16524141238444) (lf 16524141238444))) (node (node (lf 77335) (lf 14183106911304) (lf 77335) (lf 77335)) (node (lf 15719492117) (lf 7191377027829790) (lf 15719492117) (lf 15719492117)) (node (lf 32401366673) (lf 14181208202298) (lf 32401366673) (lf 32401366673)) (node (lf 31777345) (lf 25271760916) (lf 31777345) (lf 31777345))) (node (node (lf 25677344399) (lf 13763241597968) (lf 25677344399) (lf 25677344399)) (node (lf 13081982620826) (lf 12530044394540) (lf 13081982620826) (lf 13081982620826)) (node (lf 31765017) (lf 15971274248200) (lf 31765017) (lf 31765017)) (node (lf 210231) (lf 23936918576) (lf 210231) (lf 210231)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40ed03e40e509b4479099962d7525dc975a1d98efe3c0976e5da8c863228c0e3048b265d7814253d87be4ea80de738574f0378351401c30e31a97723ba883e21ca2865d58f8e44f90068a6974d961ce1e24c89e229d629b3ab875e8a6658321c881e230657f5dba57b2c98c89954e5523ba62a3221a2a195dcb523146573057803195bc06603ca2da930a56b06983d5959cafe2a065632c38c7d957cdca332655b2078edd955c0de0d165532f3a54f21ba2a13e6d03e3e6654b80ca05a1bb9fa1951d13e40165434388f7744f8f7594fc82a3b7653b2e98f6e45690b994dce1e29d65330c1885e94a64db318839631e90da4568302218a4d994bc87a8a364df9378f8594acbf2318839693e83e93a2cb523a2652717aa1f5948c8863bd651f2d28b81946c8fa2de6517070a5132b989e228e650f40da49a0fb650b2d28b7943ad0ee43a65073948ee5940cdb2394a46593fc2ba1a864fb8ac834993dc30292f414724e8bd1050c142002814593cc0de25f64ef2cf82d22da64eb21e8ee9939ce163868cc9938c75a1c864df45690d9936cf860fa4da70cb8da50ebc3ae07d8401933c77a93364b32f98b3e92c501340f9011935d0ea934d0ee40d64cf2cf8be60c082d20d28f6e3dc915a4558f8642a83ea3098b69932c2ee0f4487f21f83328a864c7220a479930c2ea0b7803192fcc6a21283960fa64bb261a4b742a906b455906992ccb6a0d2a4af42a91563dc64ab21c8ee9929d0aa4558f89928cd263b9649f07a825d926d0ee3e564971a6a021924cf864569025923cbf231e442f017842d922cc062df648723e8b7d920c7962ff83513edc0ee3ed914e3ca647f3518d422f4647b3af8ee991de3ea3a1802e332647302c847991bd0ee3df646b33a8d95919ccea37f63ff36e816216985653e8e3fe3e8641b34ca419918c176314645f05885598decd3e370a37a120645b36e855d915cdc2157645336b85ea054854d913cd3213ba401912c01a120644705b8561910ccfa3b763eb3a186a9414d0d6414630f36ea30e1584f9f8fa8f9d90fca26314643b2888c5190dc93a00c419f053819d90cc8ca2d788f190bcc062f462e3020a2e190ace8689f64271cfa4231a886a60078cb6120635b1cfa3590edc3ba0ed8031907cd3e906c0be1204f3f4548f3d905d15a44c4f0b3c28005904e3a68f8c5a28f84f0f3c380058fccd028fc640f0ff821144ae3c6194491f2348a362474f831cb86a13c9c3523c6cf263e04e9b3a682da3c69129902cd021125127234891d23dc8ca23d8e9a413910b4429125901c076170843d900c0be11e63ff4548fed8fec16e8b063f734284418fcc44e003a38d8fbc2ba8db63eb4538fb58f9c56e8da4fbf0218d0e1124f133c48fbd8f8c00e8df63df01fa3db342844d8f5c8d60308a7234e89498f4cdb631463cf05a8c518f2c64a8f1cfb64538fe98f0c8da31463bf1ab802615963bb3428e8611380121aa63b701da37d3f3d1523f363b313585ae8da63af3d882d98eacd0a003844d8e9cdba15863a315785621fda30d8e7c076113639b3a38edd8e5c8d20218d0e2456393234808634389198e3cdba1594f6b0218d0e1134f1b3c68f698e2ccf61104fcb4538fc98e1cdba37f638301fa37f340844d8dec01a15863778b683d98dccc062e0512f3d0904b44b90498dbce861ab636b34084418d9c08634384453e9d12e3e96363371817a159635f05b8dc2158635b1f986a21a9801232a844d320cc023206357107809e17884618d4cdfa1a2634f349a3158d2cbb23b963473d1a3434568f858cfc3f2088cba63e3913e42f421f087801a088633b3a18ea58cdc72e1ed63330e783a61ab632f50e95760379a058cac09634684618c9e2da00c82ba0f363236cb95e21de9a058c7ce4225d9b9d8c6c5361498cf6364631733a8d918c4cbaa0e8a30f05e8c518c2c17231463072be8c898c0cdb22368a263328e2627c62ff05ba2fb36e8569450cbaa3144f2354297fa0b498153c7d1424518f1e3c890723df89822e7834d8bdd11e41c62f33038b1e3204da707fa079368cda63288da18bbc64218795498bacb4a3008bd18b9c4a21229d0981ec39a100499f1068416107a079262c99e2628bd1271c3ae00c49bb2718bae26e62e32348b76341891d8b7cdbe31462db0e783a200c62d7305838135dd0de35cd15642a4c9335d8c9235c4a032738a01427cf2242762d33038aea31f62cf24c89e22b78a798b2c9322a062c72c08c7d8b0cdc215a62bf20e83dd8aecc6a2ff83021e583f28adc3528accf864568f6d0e1c55a15883a63718c510dcc3862ed837133bccee36462af07081be37f62ab3748df233262a73758df633262a30ec84058a7c756210a29b1a687218a5c12e26f470b1a6880a1c262934a88cc9307c3760de81221ec4b8b2cf8b8a3078b698a3c39a101628b8a3a28a698875a67b628f57395921d595758a2c77a1d899b18a1c30e0fa415f0578166314628301f844d89fc2ba1aa627b105842d) (ReplayFast.packedGroup 6 0x294cc662944a473198a45293cc6629344331058431416d0ee4164f5743b8f55430d1524304f0f4548f0d411d1524114f674548f65421d11e4214f534478f51417d13e41750bf44f913941fd15642f42af45582ad055d1560555023455907d3fdd1563fd4c434568c413f5d15a3f54f374088f35432d02244350c74089105415d0224154f5f4358f5d3ccd0d63cc492f453892d3c2d14e3c24c9f43e8c9d430d0f63274c434338c4142fd0d23104ba74308ba5418d0ca2e9505f42f8ba5416d0c62e9492f416892d3d7d05e24b4f37418892d0abcf5e0ab41573cd81559a3c30e0facc6a0fa668b2fc8c7b3188c79921cc0692166830e6a57f0c68405922cb4a9226453107a4518cecd0a8ce490f234890d246c8d224642c72d582c52e1cb4a2e14b7f2d28b7d27cc8da27c49132348911245c8d2245494b23589498b1ceb23a2508f303a2c52dec1b2069814300ca4c20c58375038d0062de989e050a596621a57a4f58c863228bb62a280e22bd8b0e95f9066623988a58d915a3198926273a07a42381da2924143546989e2ff90066268d5a9a093d61a480da18f81429a1cc0e32166838bc8c8632298862ec8c022a28afa2c480e63b99892623988a38088e231989262738a4697e8985050c1423689d2d99fc06e28e667b07083d599dcc5692c4f7f0c083063df667324d8bd199bc2d260b666b36981a6099a66700ca6630c9a07998fc1c20f365430f98c3a292652b24c8af2270648f27389fd5dac01e0be50732fc8c620d4a542923506f0c0a5292dec7c26258b7a2ec906e5469006621989e358879a9938ee6387988e2a78e52395a25141bd89e6258c066248c56401906e5464b7b54698962de989e41c9769928c3061ca49032d28ea224064973aea4a141cd072624900660b879a48aa63e3b98ebe3ac984a998882a61a86a692566633b78ea2995663f48a8e1e623a5f6921988a3958a9280f65f73a88e9e939507341c9005977c45685150ab0b4a5f541ccc5641bc79a60b82d23a4a4b298f83023dfd84a97096352ded89642a98925469006621989e993906e3aa8b4a0398d621e68bf23af984a0c183523de8f7e44790ee41c91469778ed62de898541bd006546989e993906e621665f06c82f60f3665b0f483d60bd82e6992506f0398d622fc8c623b98e02387988e2a78926260906641b915a44f908e4388a46308a48d42ad51a4019886039989e358879a2fc8b3e315982e0b48e922da90aa45591363dc8ed62e8834d995cdca968665334a8d9d993d76a627664b0698031991c9322f466431bc870283742e30de83820b8a5a998fc76a98ec30692c66372498a0225f906b41a907d98ce4b625e4b7b2378e8e2de65af96b8ed598bc1f607f803198ac31a8a866272c881260dd8bca270662331a83020fa661f3dd8351957d13e41b64d3376a55d3e5cf9693488a5986c612943cc6694365d797e8979943c1f29434f87456a6123e1988e31aa5d66128ebe3ba883e0fba61707c9805984ce1e983cee63bb8ebe223660b185a6071159fb9980c18228265ff3878206959cee62f1a56597ec3564194b672cf8b6597dce9292c65f336ca5a1943e50e22965ef249898197ac3563d1657f2a28c6a9658af62c380e2621988e622906607a8926273915a95f40e39658af662180e262365e707a988d3c5cf8e9518729001c0064358f15978c3020d24b832d28b81977cab6976cde662265872a28aae2b1988e9619889975e28660165d30dca5cf0dd83221ec628731a88668a165cb2fb8c7a2a4988e971c93294d50b38bd8f7940fd0ee42c4f5b40f8f5996ec342962cf763d3657f4238a490d5d15a42343430d58b960d0651b3dd902d921cb4a94657732d2a485038cd622fd80e22498aa6260576b3be9899446d11e44657673148dca37989f1240c9022de57633ff90d93f9d03e3f9575f11587293f7d11e3f7575b2788c515d5c2e200c561b0c0a4b1401e58a40154f70bb93ab0c88c0a0de500796e94f65dc8bfe401961a0c0975a1e597625d5a4be3e1915a3db83525daa5c6303975e037a57e4ea57635daa5c63009766303975e2ea83a6401961a96e94f60c0975a5dc879620a83d20f58c520b2a5ca31797622868c89972d7722ff834a3dc915642a8b3e2d988e290f9761971cc865da5007401a5c30cc888a8a3657f5d697723bfa57d96fca6608765bb304976b5d697723c0976996dc1268b565b38b683cd96bcd7244d65ab04280f200c65a719e88c5962d006905cebe21d8ee98dccb4a8dc5cf7400901745590155dbcb3e2388b613ffd15a3ff4c133048c855d4c32e056803147fe4163ff5007962977220d90065da8c8a3218bb23038c125d794f63b78ee633e8e5636c976e3688dfe3558b124ea81420379cf542ed15a42e8ba5401e58a20d97525dc91fe3be976e3b78cfa372a59a586a5a24018eea0e588725d565a33ac8eba332659f3b78db233e8dfd966e52e21e8bce3ba4b833028b81965cb1a964cc0e31f658f1b19f9d)) (q (ReplayFast.packedGroup 6 0x3b9988e380a03f2a4a4d9753d88a0388c1627089ba24ca2e26238a92753a116131a275601c0e2305a5d1456cac62f68c5631e90da0d590de408a3424568aee62389ce07a8a4a2e783e60e2839661a882a98083d9456cac62f68c5631e90da0d5915a43780e230589b6237a6e6627515b24ca5e6456551b21783969a351538c2a4c1050c31e0504f7f30e83e5291c9322cd41a336c8dfd038c1a24f5951a4548a46038a59662798863218c8a0378c022a28b0e624988a317a32a9a940e34548a4606893d6546989680f80e230198862b4980662581a24f5a03e0388c066218ad254680de2ec9152291922a2d28ee63879766395801a003813673c40e380f951a625915229180e23df98070e683a658d986a9769805038c1a24f580e22a28ad22b18aae621988a6238d8e453c8fa4534f7f54681a24f58f7e62180de627a03e60b878a6259152291a5860b283423dd90e2976a689961cb4a3148b7e0f3807a288a6dd3dfd152291951a627a03e60b878a068989696182ca379988a3168c7a4388f763df65872d297729cc603f625989206893d64548a469ab8ad29619885626e32a62751535468bfe6274a47989a616624989a989989e9a19886355951a06893d6037a03e291988a99ba4b9291d51a291839a58d83020e2989a989989e9a1988635581a24f580de80f8c862ec8c8a2b88eea623883e24983ea260a2f63e44a47626a626627a6866218d5654681a24f580de80f915292e988a3218baa2ec8c8a2b88ee66238c523808926272898297e8a4592ec8e2317a4ba2d9673392283ce241a6dd9cbe43e0f5672b01e891580fca8a06893d62b68ad680f98959c9c30207a83469c8cf769b3671f083a0799c6c15a07566a72c38af6622988e23889269a98b619c5c92607aa6ce95789819c4c0820f365db316a5d99c3cb9e0d4670b3af8ee59c1c3a620aa6e99c0c0aa04d66ff0c0911f07a911d9bec8863ba66430e9a6419bdceea3b9883e38083f2293a6f34268f91051c0ba05166ef0b4a4b19bacede3148cfa36d8dfd9b9cd728ca8b619b8e4ae0d066df05781d52e9cba68bd89819b6c06604d66d7261a6d392d8b619b3cf8e425911d9b2cb9e25f66c701881d60068135961c1a296193d59b0e2de29b89f19a7c3061d68351456c92224c9159972c3061dc835194ac926292515b9ac988d068c1a22a28c8a456432b0cd8329456c1a2625a69e6228ab66218a8a038812a9898d8e2a4988e19d989e5468bf226e88de94a8c06624988a3168c629b0915a9728a6e39d515b4378d7245666c30a5807a9afccfe449669f379a6259a4c8e22d989fe999d08642b66433b98a5a3146633114852d455cda609b81a606ca665068d89e546a6420684f7b31788e298c8b65068d51a06891562c798862fea69e2c4988a2c9989a2be988e6278d563de8f7f3df83493dec9263dea2f625e88e29a4669f99ba693624a6173008c8581bc1b20f7506b25e906a27f5157068951a625989e9a490da0d591560bf8b9e0c1830261296362228ebe10381da081988e81b8ef5455d51a62798962fc81a29a490e23dd91569908349455d51a3df82ca068922a45498924559636369839a99783ce09b81a699964cf0c98031455c2ca5469896068989e9a490da0d5a342455988a316a6ba601986981bce0229451572c28ae6621988e249915580fe59262141a354681a2990989d7c0cd062454fa33818a51068cc8a62581a29859636627922a80f9f02933a69e62441a3068989e038822a121a03e73c8522142851604aa06e7eba0126218d520158d5689e8fa219566b32738a49068d896068a61658da6b2624922a80fa69e7c066b730e8a499a7cda60bd82e600c87b60cc83ad985d51a2fc830280fa6160d241a39ac989248a82ca80f81a258d839a369a65e0f381a61ed80320cc82c61cb8405068e03e00f82ca034989608a80e2121a6ba61aa6b6316988a0709da20a881a213f851a3d09fae9a7a06d9aec3a620a83d19add51a601d0f660166b3625a6af6279152933cc565468bf231e90de35ca4cd9aac3260b166a792d897d9a8e2de38a669f3368fa689e602b1a6a0299a6c0063274f5f3d78c9d9a5cd8e26e66939a28c5a3be988a2c59899993cf0a3d866431e2982d989e64e625661754683023db8f768d090e29a28c261ed83ea984c83e91e65c72e68979950ce1e3b964db2738a45933cb6a8cace9260b630392b8b658b9cbaa2858c51456e66e2d95157985911d454e66e546514f24c89b144fc06601b8b7d0cac32a00c513b27f8a460d59079447cc6695042e330282e1443e5fe98448f733788f5441c1668c04f1f2fe8f1d43ecc1698950f72fca4d943bcc6a933470b1d58709435c6fe99050d32bba5c510bcce610b50cf127a2e5153c4ae8ca43ef31a83ed118c41a118441f107854d154c41e15448ef23288ed23cc8ca23c4b6f2cf8b6d10dc41610d4a4b3198a492dacb3e2da4b632cf8b610fdcc6a0fd43e731a83e50fccc6a0fc4a573198a55) (ReplayFast.packedGroup 6 0x60f43430d0a639999c00e00982f998ee75e3ba8e829d664b320d88c1586cc5658656032fb9601255cb3e25590a642d8d7242e8f1a44d834e2598ed52e2c30293ea621256cc5e273a691255cb3e2e28b6e256834e3db8f1a42e914a255495b256897242e91323b5602b037a7257efc30e0c194f1580cbe22ff9601269cc5e2da499326989922f44d2f34b8d2a2f45a933428ea569acc5e282a6662da434322c88369f5879e0d0800a003806601c808201f83d63138ede33e8ea632d8cbe3a0848215a8ee614b85c63948dfe38a8cee2b78a3931dcde637a81d5283cd026a443431ea88360be839e0f58b56009801e1e7a7d622ca4fe0b287523b78e8e33ea3fe3a98cb632f8e82120a7f6314a72e272a6766a4834231d9a6a2f68a0d69adb0a6a69a6a6614a0f3188b3e3158b6a4298d72437a7767ef8ac22b18ab6283944a6a99a72363812a14b4a0f2cf8a0e98e95b17efdaee2839a8131dd6126a89bdaa019bb9310cc5e92c43431d4879e1ea82ca9f582fa0098b560e7a4fe99d88363b78cfa3a98e82314a72e32f89f29fca2e2272a7f60078cb612083d68ff8e8e06088b220f83423108c563168c766b8a02a69d4c431e787aa0b2a7d693f82fa1d4883e22c88360e783d60608ede3a3a3fe0078cfa3a98cb612080262d58cbe3a0a7f69cb8c52272a2e227ca7f299d83423be8bee6a49fbe03485223108dfe9f2ce1e39d4c4331888368ff8ede3a3883e06f8dea21ea7fe9f296062cf8b6a31090a59f2c30641ca4b29f267ff56396be41b9a4d7efcbee14b8d4e7ef81be37aa7fe9d28ed66a5958e2e8a4b19ffd1364518d7243a8b6a31ea7cb6eb8ac652f5fbf9418dfd6a4c5c21134c433108a0e950958d310e54256b4a0f1a6a0267f687d61f48c410d0da922838c5e0d095aa5629a6a5514a0f28396016a4dae669e996a69ac69a7ff9fda1729fbd283cbfe6a49b029ff83069f243432ff8b6a92c90ae42d8d722e883064218f1a44d8ed669e8a0e0d08d4e25c80d226e9a6999dc8369cb8ede33e8ea632f8c5227c8e829fd8e8e99da80268a9a1266a956ea01cc5e98e68033bea806315a8029509571a00e80292c68079509a2da00c3020c1887a59f667755d99b268c9a3a0c1a6759ffd6026a4a7fb0c1a2999fdcc8a314a72e27ca7f32968ee59fbc8e22d967eb00385619f9c3025b067d71eaa7d59f8c8e28ca67df9f688012bdcaf632267db169a3a59f5c3a620683d601c82fa0aea7d616988019f5c3a620683d601c82fa0ae80268e988019f4c0720be67cf2c38c899f2d00e91b83499f1cc8622a8bb61014fef3f38fed755dd56731824679867c324c8aee27067bf04b87a60c8a2d59eecb0a07082959edc9060bda4899ecca9243d67af937a7759eac9ce07ca6f59e9c0063eba2799e8e5ca8ac95199e7c87297ca5599e6c00e04d67972f7a6919e4c626097678f9bc8a519e2cde662d678705885619e0c75a41b677f3168ac643d677b9d78cfa0e988723bb8eea36c8bbe8f0a5a1255c9563b567773158c799dcc626079825d9dbcbce104676b219a76707983f1362c8620fb4d7f35f8d8a33267639d7a5f333e8eea97c8eed9d7c8363b7675b33e8ea59d5ccfa414cdb23324c9f327905223b4f7f07a8f7e293505707a83e5377d0563ec40e33778c1203867533898e22332674f33f89159d2ceae1d78ed589dcee63ba8e0220fa276294494b2528bd19cec1ea94a66572d8a6279998a118cacc5e280a6662d862774288f9a0fb589f89d83e5626e3420fb5897302989548ad0da31e4ddf0388dde9898c0a48a82ee625e51e624e5f6623d3d63b9588b3798dda245588724c8a7561ac0fe60bc31e0dd4f870498371377d82e9898f8637798954f5cdda9954ddf6248c560b28bda6268b6a35c90de31e98860388ad22a78ab64f5988e377988960be6263e1982e625584b2ec8bce0dd582f62198923158bda038a6ba61a8de66228ab6238989e8ca8b6242990ae3ff83568bda73a3b98eee2ec8bce3af883e0dd982e61280d29b2a299626d89a624674701e89119d0cbce0de673f34189199cece02387988e9cdc92693667330808031377c2ea9458dde24666e733f89199abe2da0f4511f249911d9a9c96a25c9cf199be4de31e66034468e4d979c1220dc65db0c683ae369a4c1456cd0e4494f8798998966248c562f680e2456811a04981024f5989e3e182ca60b8e922da8d724378de662296372b18c793e1d22a8b693d603883ce9ae8de662281d62b1815a601986a3158bda58d839631e8f8643658070c6a079456d8923158bda6018d8e45682ca60ba5da038980636398924568de60ba89ba3769125456c0e2305837643e8bca0c693d627096362c1915a6225d4f42690e5601c0e26248c562f6900637998060b282ea60b843e753a5db2a2989e3a4a30b8c28b69974cb668c2cd724378c7989dcb9e2925d4f0b2988a0388c166248c562f6989e1e18e922da90a635c835644d9d4e3538d823b591263aa8b9a26d8932))) (q (q (ReplayFast.packedGroup 6 0x686943a9459a2543ae75a43a957e5a5879e6698eae4a38bf20d087523be9a2e19c88369aea63a671883e54693d60f78f8e3b98a0e394a63155fc3427de50eb69990e93cac92e3ca80ed451c9420808a7943ae63a22c88aa20f957e0c18eae3158b3e2fc8c629d683421d4887a960a6963538ed644c9136451a34242e8d7243aa7c62d8a7762548efa5a28d8e5a766973ab8bf21d4a7e69dd8a8a9a58efa5a783de9f18a0e98c8f8d9f9d0e298c8a0e0f766973798bf239d8dda37a8dca387855e9a5a04e9dd9fee80490da15da34258a951a60a66972fc87529a5a7c63e3a632113a7e301d83dd9f1e68e0e283d19a5d68e2a4969198cc3063dda5460d4872a034a63155fcc562fca75a0d0879e1d4a6ba7de999655f967e0e5a63a20fa62263a8f8a3e390f635c8f762a28b620d488de25b80d23be999e9a599ad9e8c66e230678f32f8ea5775c12a77562bf06fa2bd9d6c3421e7a63a22a88720f483de9c9c39e28386a29aae6aa9fd86d21b29fa19aadef680986f67e64a0f01d8a0d992c1b2992669f2c882a10eac3aa9aa65af1a98e863b764eb217830e0b38396403a49a0fd64cf0c9a54d8e6c3268a35f7b20d9f630e683d16a1cd6a03b91033cc9101646ca662cd55db2738a4d574c2ce6a69519560e5a23ba557f0c1830259f52830c1a7e549fceea3aca75a3b751b30cba4cd46bcbe22fd95d9420c8aa3b74f5f3218bb293a4a03280a32a4208c439578eca25e4ba731989262e94c2b2f8a5ae2da49d73b788aa3ba48eb2c48c89239c0d226d41df1d487aa0d0a39a55f95823ab991a2f88c2a07788ea3178b3e20d83de322a6860608a8a3b78cfa3a3a6563a9968a4a0927e39e8c6a0c3885e5468f8a3e39022951905e2848a0a1ca80a634888e627389d23d748eb30a8be28e688367d883de322a68628c99f255894266a1968d077c79e1ea834255f95826468c2a1a681de0b4a62620d83d20e786a27bd41df30aa39a07742cf0c3a7f1077ce922f88b3e3ab88367d883d20f78c8a9a1838a0608a8a3b78cfa28c8ea639e8c4253791ae46c935a5748c6a0c3885e317a29a400900e3ff902235ca49a41691322848a0a26983f69d288ea23989d227582ce0778d169a64c433228a8a3a48be22cf8eae99594e231a830e217a29a4038ffe4169132249a74a5798d562bd95ed30acbe28e6a6261d488367d883de322a6860608a8a3b78a323a39f7a30a959a995959d30acbe23ab82d20c18c425b296ce2558c2a69a4c432f88c6a2558c426b15f7b2f8941a55599ba66f80de31788e2972a4ae2d8591b0d0991a7d8e57a20d83de06f81c23b79f3b33e8ea6691ccbe37f59fb0e789f2314591b560957e0d0a39a989879e64696965b4939a1a68c8a9a18c862ec970698988369d7a63a0f48ee622c839e395966e1a8973a9c98626355a1d1646d57e0c395823ab834298987529a19a466b3991a67e5a9b926900d691cc862f5958255f834298987aa691942e671956a6a1c0de9e85a473218bd63228a8a55f830e560834298987aa69195a651680de9728f6e3c6a3420d5914a4479af22bd9b06355a74a699ce8e9d75a4755f830e5608eae1d4991b1a683962178722403a49a9a3558355f83428e6a6261ea958268c9b0a582973e9a18c866e48bd664694c254680de3e38f769a7591b56087aa0d0a39a55fa6266c28c862eca6866e48c8a2a2973e2179fbe2be9bc6249a6266c283963b99986380985b07c9585560cc8a1ea879e0d0957e56095762f9a626674a39a1d48a8a20d83de9a18182681985a3b78b122be8e8e686a7e2689585b5a895767efa32e8ad9519561e78e0fd5583989883632183d20f78c8a9a18bd60e781822a28ede1a88a323a39582578a65657c558306082d25619aee5609ad9561c2d21a69ef555fc34298987aa1e7957e69495926a699b20b4a63a22a83d20f78c8a9a1839e69c86a23b78cfa28c890e6a088e27de9f628ff87ce7ce557f1e787aa0d0a39a55f95862ff96b69899a460e599a61d48c8a9a18c866998bb220d83de3ba883e22c991a9f1a57a06f826e2be9a966169a86204860e9ffc1f27ab67c7561830251083ea037a2b58e6c39a9f183d155fc342989879e55f88369a183de667a39a3228a8a0608be228ca65666866270e9881a0f4557f3a48be20d087aa1e7875220d83d20f78c8a9a1839e0608a8a1a88a3255f82d29ff96ae5ac958331788e298989a555fd57e560a65731788e299567ff0f48ede0f78c8a28c83a23a482d2a00a80695e8c7601da7fda01c3023109a7da00c2d233e8ea632f8e2e37f85c29ffdef69fddefe1b19ee99fcc85e8a664fb0c3a4fa9a3602b249a0299f5de12160a1798e3cfa63d05dd73638b2226e5db78e39db376ca7d676da16a1659dd59f5c572163858a7785dc337a8dda1135db715f85827805db376ca0b676d85868235db37709db2164a099770c57a15d9dc177dc5721639df59cbc2b20ce672733a8d929a4ccb63a9576b002976999dd90a6738542) (ReplayFast.packedGroup 6 0x68e8bfe037a5ca3db80d78d080a79da8155028c09a50c87aa55b879e66a830668e8eae2ff80a27139c5202999fe037a5ca73a8f6e14584f214890ba8029fca818892617685d62579a1e8199e72299a05d029c0a202694321ea956e1e799aa0c19a3a3ab8bfe4a681de1d480a68e680d68a3839a9f1a7b60cb82ca00c834a056816e3db83d67f98ffe22d872a172a009035c9c679c840e241811e4a39cea146823a80240a72539c5271394320c192962d6969a079a76a79c8f8e0878f76951905e28f834a0d4872a1c880a60aa80d6117892e8eb4bcb2f2832e29e8b4327a803123dca52293892627388f5254ca9a2a988f768499fe06dcc065dc40a31e799aa219a5525a6409b1e799aa4a681b6254809a219a62e5a6409b254809a06d866e1ea956e1e799aa0c19a3a3ab8bfe4a5929a0778b5a1d4848698ba00a7139c525a688f61ca9fca40384da13d84f2926905a7e9a06273a83f202880423368432345896607c8f363ec48f717685d68199e720fc826e09d8a663e49d9a73a9a1e426803a23d89ce9fc495306d866e1ea956e1e799aa0c19a3a3ab8bfe077875220f88aa21e969a21c99ca5468f8e42f8f7695183521ca872203484524a68ede33e98923a39a363b58d4e391852e801844e1f385a27f541ff1148e02176a809026c1fe026815721e9699026c1fe22a809a06d866e68e879e1ea956e4a681de055829e03da659055c83e66a83063ab8bfe1d481da0fc8f8a3e38f76951834a0d4872a1c8803e034845a17282aa0a88952080887268781824a592922d699ca0e582da0708f626848f0a2738155258e43e36d89f1254c8aa4a6a65907fc1b61e799aa4a6a62e5a6886602687aa55b879e66a830668e8eae2ff875207f834a3dba3423ff83f2175872907fc7521ea956e1e799aa68e8bfe3ab866e02681fe0b2a62507fc306672951a3e38f7695183521ca80d217685ca0a782a28199fe6056a2c106ecc06270409b19b87aa55b9a3a1e799aa02682a206ea011026c1b61e799aa4a6809a20f8866216969a672a4ce9539752271409b06d866e08a87aa55b879e66a9a3a3ab8bfe4a581de1d484868029c4670fa01206e829e737815a25499fe30181fe248809a27089b613d850e36388fa7ee9f9668d9a1211780422a58f2907fc1da0c1929a41790623e38f1a40483f20d287225a682ca1a581fe0ff83fa0b18031254c94e25b8976803a01633c8a3624541bb70f9c460c18eae2ff80d2148812a972a01667f8f6e25790b906dc10e00d800e19b87aa55b879e66a830668e8eae2ff81de2d684862d081ba01d81b601e9a1260e9e760a781da7fd860e68d9dd667fa0722a39a1e08189525a69c5e73b9c5621989628cf49530c18eae2ff896e254a5ca6fc9bea94e60737eb85729f69fed7fddcde8049f96803896e33988f2377843179dc1b606e807a01d8072043800e002826ea01a48a67f8b2a399852e1208d3e81c8cb21589e767fd9cde25ca00d79ddcc625c9e757fdc5ce1779ff581cde7e80585de81c5fd31759fd1a02de627ee85ee806680760e9a3a2bc8afe67f9a36355860e8058cea37f8cb23644b43003800a0c18eae2ff87520a382a20768b425a682262198af22bf83f267f9a363e38d5642f8f763b5834a3a382ca2758bb29474b430a381da0a880360c18eae2ff8b5a1d4820668788f6273a7f24258f760d282ca2d08c062418b7d2d0cc660c18eae2ff99fe9fd892622a905e9549c4d23dcc662a29a122c58b0a68d99fe3818d562498a5242590be957905e3b5897a2d088f5a00c07201e8b7d9fdc2f681b67f32a28a4e2928e062499a362c899fd9f9c39a0f5662f8e6a62d9f2ccea14b665b8b6a65998be62e271e39a103840a0cb89c5954c85a95499c99f1e28e8e6839a2ed832e10283ce2df815a01e80319d6c3a20e7a69704380f600c666b056821998eca8a98e9a062a78ab66899a1a38789e229d8bc63b9663b2a2866e04a9dd6363a63a6898a926868a360a8663b2bba7c9580ccaa1a9556b0a6829e06ca66943ad0c63ec4a0323889263158a010d0ca8a2a48ab6559955e3878d8e39d41df1ea81de9d690ea55d96021e7955255a956e0d088369ae9f7a55594d698ea6960f7818207081b25588ede3a38cfa2479dd65578ab699566974d2951a8d090da379a7762b1956198ed57655fcefa55c50eb9d681de0d0879e43a88369ae957e0f783d20e786a298e81c206fa68f7cea75d98eda36672883650ca63a22c99068ff8626669dffe80187ce7f5557f1e7a75a07790ea66a83427de969a9ae99ca68a99a655f8c5e3799a11669cf8a546557f1d483429d681de43a879e66a87aa68e96023ab88369ae99ca7de969a19c8ede3a3885e68a8d722d883de2838de668488e267f8d8e98c8f8e546528f2ed8bca26f50eb0d0a75a43a879e66c9a3231583062fc87529ae9f7a67496a221783969a38f8a3e3a34235c8f7643683529dd928e6998b614a3ca8a03488de25b9a0626e8d8e68f8ac22b68aaa)) (q (ReplayFast.packedGroup 6 0x824a0ca1619db970fcbc62ec8af226c5c3770da0fe1609e3570dc58615f9dc56fce1ae77b85968285beb09a828629e59bf12584a282d599f394a4693cacf2a694524f370924e15957534cd8d564c05297008a5a1493c02a9684b772f6a30922dced278847fb2f6a7ad1f2ceee1f2a4b2167a77a91547cb20d927e1f286963ba8bb290587fa9d888d22df82ee22f88c21ee809a19692261a692211f2c8363ba8eba2f18bb23bb856e49f8ede2338db21f288c23968dfe38a8ae62788a7a09a8a3a2dd83dd1f2e7623ba8eee20d99be15b8bbe9de8bb249f88ce4a08db222d999e66887ca6fa8de64a5a4164938c86467524f1a697524935beb3bb8db2159802a9d847cb15b87ca1f39bea165a4567795beb15ba45682759bf15b8eee3ba8bbe20da77a2ec927e233928236c88b66678de64a599be3be8c864b4a76166fd2d69d859a320d927e3ba8bbe2ec8a3690f83be2df599f36c856e37f8e5a915a6de76c5773762857e76157532168542869529790592964aea7614a5e77a4a5869a4b6a76155fc1de1ee52974a8a7614a4c09a1ee528f610869a6205287217885a595528336c8d0249dc8b6113527315c857a8318a0e785519f4ac8efa4ad514f1508f6144cd0823bea675420d90615099c9416c11603f8031404cdda9394f6712ba07d3d8c60282340a30e582ce21780a13cdc5427f64f2b6938efa6924d176178efa61849c72718d1683686f27c44d171bb86ea7da49c78849f561c0a0c5257c95e76e857277e495f160857a82b4907776a162163a09122dc01696840a340090161f6409b028815602681de22d96a24758efa5a78dda25748b7055809a24192a23be929e21e88b5261ca4e259cc2231e490721e81de3ba8bb23bb8db296888cf3a88cfe94248b719ca4b11c9d3d63ba442330b905d0e4c20e08280310e3c07e0218b7d0d0ccba3308e290b6ce1e2bf8e75028c15602688b62598efa0d081de1c988b6055809a12180a227182da95689d649d93d50b6c156026834231687260c388b63ab8bee31881de2d687523a889869a2907243690e28d08ffe3dd842207f82da20f88663ba8eee49389050b6c03e98883f230c83920e3809241782da233a64d261c1de3a88e9e3a3815602683421c98b4a2a28a922618f8e345a6220e28c522369891345c83e2198d163bb498722d87263ab81560268bee1d490be3b58d4e2614d1738798fd271d29e9e799cd028cc5a0c38eae2fb8b5a1d4a532217951a3e3a3423dda54643683521ca872231e803e025869e2b18ab603b80a23cb498719c8e76387928a9394343055809a316872622d8bee1ea919e9e79556546a3424368c7a3be957219c8341259c8b6055809a1ea89665588de655f496722d81560268efa055809a07787260c388b63ab8752261929e685a79e673a53254682ca3e3896606d9a01259cbee1d48f760d490be4a7a79e31888363b78dfa3748e8e3b5896699d855e70d905d261cde62618672055809a07788b61c98eae2fb87524a1a79e66fa532217951a0b28f8e42f89c63538d863b589523a39081271e6328e598922e149870778c062408de64a1895f25488aa23dd8923b7472722d815602681de1ea879e554927223d999e1c999a29218efa62499ad1c9d99e3168c0649c89029e799961c988aa3b798ea62490f62b099ad1c9cc5a49c895266b8ac21c949533ba892f3bb8907385a5a123dc79e49c87aa55488b6055809a3be99ae9e7999637999a23168ab61c9d0f663a442310684221c948b7055809a1ea95761e799b2077875222d88f624182ca254883e22aa6228d090da257898624b9a3d261c95222d815602687aa55d87521e788f620fa62266c89060b288aa8d090da98e895f2fc8c7a3169a1a07083dd254c0a622d492f2b38ac268181b668649072fca4fa219990d23dc8b60e599d220688729e848b7055809a1ea95761e783e24a099b2077875250e890623d88b63018bf23e3a3423dd90da0d2a68a0b28c5a5dc9a1923dc3e223d49072a28ac62b68ad22ab9a1a68f9a066898d8e301914d23dd43a5a89576681a32e2fe83523dba34222de76a643440f3e4909a3e38c6a103486f2ff8d56037835242c8985103c1ea249905e30b8a4907fcbfe0d2415798581dd035c3a60f540a720da7a1026c09a64140a33d982d9026c7aa55b879e66a830668e8eae2ff81de1d4809a50c80a205599fe30181fe1899a3636380d63db834a0d482ca03480a69f09a1d029c1ee20f8952103900e1ca85da23d90a23e680a5103e49a02941ff028883e02694321ea956e1e799aa0c19a3a3ab8bfe1d481fe1ca900e91ba49a0d2a76a0b29f7a5a641ff02888b2077815667f8c0602687aa55b879e66a830668e8eae2ff875210391323db834a0d482ca03481fe3538ed63a3a51d07fd43207fa01a7de969a0799e62087893229989c107fe01638c85e607f9a367f5a7c2087886e8bf440f028809a50c87aa55b879e66a83060354157028809a50c87aa55b879e66a8306) (ReplayFast.packedGroup 6 0x305924e0bb899a0dd68572b28ac22a594ad9b4e6d225e5d0b493a84a7429f01a14c32204887a60e051db4768031a13c31e0408375a12c2ee947576731488da5d9678f329a78da11c83a3b767ef3af8eb21aa4f7b0b48f799e8cc5e9fb676b0cb82b200c5fcb1289fc9028c69a02864bb2f7a4b93decbde3de62af2ffa2ad972cdba9e85e137869e1179dcaaa79d4b773158b751c7c6f21c7599f0c3a7692d1cbfe97242af2d182ad46bcd26667474703187450d6c0ae0d6442f2ff91ad105c41610b681b167a4599e4c2d22fc8c562da90a68d0a621974cbda315a5d12d0cc022df490330189012a0ca8229f89422d0642f2d2a42d9b0cc52933c1729b0513b27391398abceae1dc8ed58a4c0de9e460d72739f7174bc83a93351d720da81a0f7a83e005802e0bea6162348836a068016a0f802e3319d2e1ab83d60e2a7e69698cc232e8cae90587caa05a29220f844e38aa2aea1191d647d91ee4748e0683568473308cc632e8cae9888f8e9519d9a4b5929e4ce82ce4ad684304a8b29a06c836a065d2f20da5a674b80d5a0fc8d24938cc632b8ea69d7683b0efa6e9a0dccba32b8d9e7458d95a06e81a231683306083dda0bcc02942682b23488d632e8cae3038b1e26c89b604a8d95a09cb0a28e68232719f761ae9f25a07c50211162af47191be3be91c174bccc232ba2ad745cb229f650cf3d99d2e433a08a12d9d1570dc8d22358c1626f5bf370d9bf1a06c5ba3308cae070867a37f681720c866223150730369071a04c67223147f71fd8c518a5cc1623488d6363a295a03cb4e235a7833afa781a02e1ea7b485ce86a524f302924da01c8da2d3a7f30e68c519f6c8d2235812630589b59d8cafe94dc8da235a53574bcf6674ba0be124a1358a4e516231866237f5d9b9d88f06332927e4bda2927de8e2e23488da235802a00888369d783de76682129f6834229e8a322cea48a3a967db3b98ea62ec8b7d9f0ca0e9aa5d9b8af9d998a4e29233267830c88bd18a4c2ca90587ca9d7a77a20f887a8a491fa4ae92da3a982ee9e091c51fec7fa0fa67af2368b4e9e767a31678dfd9e7c3a6314677705888019d8ccca49f9335886c33a2f461077bd86d67ba60f31f986ad835e0d6841a0f21b1a23d841c6ba1ada105835e0d688386de886575320d88c549fcefe3be92ee1f2887a47c926649fa7629dd527f3be8efe4bb87ca4998022905848221e91f238b919e23688d60d0a77607681e629e91862bc8d924c097529e788b219b927d9e7cbf63ab87ca21c92d221e91f220da75e2318e8e1d4929a3b591fe0b367773be8efe4bb87ca21c92d221e91f238ba416467a4ea4a6676323688d607681f22a1931930fd2e223892e91f7c79607f47db1f78c3e1f6672f9cb981207993dd9cbc1f207a93c9995c00a00681d5247c07a33f891d993c00a003822598ec1ea65d4163058a7d9153c41a153663332c8561956ccf601d8445954c3969884a032fd8a01144ccf6144806a1114faf3cc8fad953ccb237f464f15e864d94ed1f64b5906e4cc64fb5bb88e25b864df34f8475933c1be0f564b302f8471650d94207a93f9921c0b211c640308b81913e7cf9e8cb63c7025a1a58ebcd3e11e633f36b841d8cbc09e17ba1a58c2c0b200c507f41f90dd869cd1e11860eb0568215823cbda9dd60734318fc5819ca924ee4fef05485ce191cfee191606334fa4011c7c6e21baa1091c6c71e2e887190d6c35a9cb512f01488ee44b8195817c0ca02f8a79805cdba167a445193c14e193600b36c8d3e3958a6638a5ff7013a279193cdae174864e3fbcfee1075fcb0278d1a175864e8f184617d5dfca7d586f68315fcb1b286c67c55fa706f83dd7dcc9262a78a49035c82a03547472f38ee63ba8d3e1d184817dadf6a7dca0ea1b4a209784de126de8a9e6e95f6b7da9f661baa0d17dac6ba1af9f21786cac27865e772a58aa26dd5e1b2aa8ace6db5e132a48ab66e15de729d8a8609d8b39772cbde99542b70ad816a00c5dc72e38b9e31ea4de0fa5dbb07483d9742cc0a04282f20dd5c470bb8c0a2dfa51e341a65e0f3a63e069891604981420dd49a301b8cf22688915668cdba34085a237f527f4cc93364ac92164998d5a1db845685247cb9d888d220d8eea2ec87ca49f924f0bb8b7d1f2c7ca9d88cc232b88363bba41692c8e5a22f8dfe19687b948fd23e83ba08a1299d0948fd23e12384be745523f74d849285247cb9d88eea32b8eee37e87ca9de924d1f2cdfa9d8801632b844e37e99a220d8de69d88eea00b87ca3aca41648f9c469de86b148fe76248fa7624928eea2ec8c863be9239766c1c237f5d0f19e88c173ec94e3644a032ad8a0173ad7aa35597953d9cf6612e84a21339cf93d9cf6613184967434f673d99d01717e0c21659e11715dc5686ca10215ca1f1715dc5615d858a8295c5782f857e85d5c53714a10278e858e87c5c537149e0e1629dc9714c596164a0bd713c06604f5c477119c4e86085967765c4f15f85827865c47)))) (q (q (q (ReplayFast.packedGroup 6 0x2df6adb28c8a2629d6ad78b38d9143fd04643f6ad307a8f7f3df8b9e2946acf079a29199fe67e0f64d8b0e58d892b7c9e22b79885ab2c9e2389aab9ab1cb4aab0cb523a96aab037825d259cf928d0909a43689662926a63218aaa9624c3a620aa53e931a7ae3798dea9da989237299faaa7a3ea2d4aa61aafc3ee17d8fde3e45d4f3b98eea380883e26183ee3098c3a31e9d4e2936aaf2ab8c5a31e90da8d08356aab56373169635aaee5763326ab73098c79aaccebe21d8ef1aabc9ce627c1ea6276aab182aaa715085f5261cf928d0909a4368985362c1e636250d327890d1aa8dabe57499e9aa7cede3768ea5a65e99628e6a9b24983966166a9737999d9586c2d25866a936c8830242ac78a42a6a772b3aa75aa3caaa6c765732f0831e95c6a8b24f8bd1aa1cdda97daa838b1a4e5a28e8a264e6a7f2b38ac26c66a7b37992f1a9dca9e6d35793380a70953fe7629da47875e494fe1e195595e4c78a1e69791a9ae2f2a9a6a73925a315a9bc7661e59589a9ac1c22c4a67a313a6e5a75c82a0e9a67aa756a673a490ed644c8526446a638c38801a97d0ca3f15f032df9f029476a5b01f843d1e4c77e1e4879653e6a570c388520fc6a53127a3c5a93c65e0a76837119a835a92c83aa226a471cc8ee9451d1460ed62872498a8e25f506b35589ce41a575f0c388665d74f170c388668a184563c550b30d390b297b43e74288f9a0f955872a8892607c9585a90cd5635897d5206c3a62066a3f048aa3d206c81a99e6a3f19d82a199fcc4e99fa2d9a8ecc4e0f555872188e065614fa32498fa18adc3028ad83e5a8dca926ac6a3302a8031a8bcf8a3e490163f787da17c86961148749a8ac04210c66e79b98a39a89cb123206a238d1825da69e9a60fb6a1f187825d644c85664444373368435a86c12a0a86a0702f82119cdc8e2a81a5ab2a3a7358bbe2ee4d186224db48fb23e924d60bdc4630282ee49383a20e7890a00ca5aa60b6a171e58b89a84c6221879435a83c1d20f5589b6269025a82ca622f455531d9877e1e595515f3cd5a35597cda81e986a7d6a03238a9f5a7fda5e1d799e9a7ed7ba3569ad5a7dcbe23178b6165dd98a387997599ccec299c69cb07a89cea7269f315ba6dda7bd13e0df482320883d9a77cc160bba7b6a13924e234a9dda7ac88e3ba69e724c8af2a1969e30e9882a0f665e71e9a5e5a77e2da71169db07ca275a75e57aa29a9c5a6ad0ce401508b2b2818e422a9a9a72c3f29bca9c9a74cdc627c69cf187825941ac92641a69cb2a68a499cecabe273a739a71e53e33e8dfe9c18db2a70cbbe3b969bf3288e2990dc8d690d42632af8261422c25a3d69089a6ec78a1dc9999a6dcf4609665b399981a696c69b333f8cea26c69af3cf8f2da6acaca0638a09a69e34609669a304aa3153edc54e0258fb5a67e99e1888632606699f6628606637699b5df860640140cf03380313bdceba3bd699731383d9624d89294f40070018fc1a28ca9607ca8a1033c32a11980f6080894203369932a581f20fda6f2a28698f3b78e9e8a9698b8b0a93a0e88c51a61d09a42b69830a88a660a3697f215884a64b697b89086f683d5f577d5a0de88086d27db697732b8cba364697323689ea930641b149a41a14e696f056a96b02a82119a7c1269a75753077866e5d46967077865a231515b0219159a58c9129d180820f7695f3958ee5a56ccfe2436957925a469a54e58a097694f3298cb2365694b01f8449a51c12a14d69430568211a4fc2ba1ab40c711c8476031a47da4ec17a15a4a1324ea42d281ca063088a11a4de7c20f7693321ca8d3a348c85a4bc17227c692b38b8d5a73a6927079862609669232978c51a47c93a04189bda46d43218f97a5a45c30241569138dba6a9a43ccfa33f8b85a42e2da0f55d0f20688727436907080829d9ccc1fa9cc69032e78a55a3fcd0a11268fb0578c75a31e372a3168f724ca42da3cc8723bb68ef20b9fa5a3ac86295468e720da5a5a38c2d23a489a5373cdce332676b387988d9d9c3029d9440b0e6a28e102815a9da68df9ef8f85291c9be29189b9a36c1ea89d68d72968b35a34cbb23ba68cf29f8a8624c8b39a32c77297868c78e58b85a30cab6524684b302a849a2fc1e60fb4b6b3a48b69a2ec93aa1968b715087e1a2ce27e691ccaa69168afa2b87721e299ada2bd5721d7958da2ad13e0dd68a70e981be20883d5557c77e1e5955da28ce06576689f002800e084689b27381ea0f9a8979bc8a4942acc5e42a68930b982f600c688f2128302954a2b292067d30f4a7d20f5688b0e881aa0f568872358b4e2f459fb0098b5667e688305783d5a1fcb4a057687b91a8cea95368774938c0a7c0a849050cbb605068732508b29307cbb22f38ebe307686f2ea8bc20dd43170c582c5a1acbaa2f083799d0cbb29d065cf0c780cd3e1cc16049a5ce3e1417f0e889ea05f683724e80cd70dc126a0d9c35a19c9c226d8cf2449686302a806204e685f30583760de812e1ec685b) (ReplayFast.packedGroup 6 0x32293ca2a28ae203798226048d56249a5ee419a3420d5a6fe5898f5e3bf80e152ae7ce10bc42e3c8cc863228bb2a57442f6038c12542981e608842e4f28aca985a686605980a35580de3c8a4b9526e4c69158ee5522c26a1005477663887a21c992e21d991e59c95d2641437b30282ee493a4ca0dc837a0f7806e95c44a712f84a682150d760090d6a5e545b1bea0c5510c6ce836542f50b86c21bba0c950be0de1b5a20121ac5068e242bb0aea27e21a86ad501c8e29b5494b03c81260d8894900fc03e33489722d788f243f8d6d418c3a68c34ba72498bfe2e990623b48f1a5d353f70e6abd5102c072102422308894769de93654f8ceae3c5539b24998594d9d366088a41651d536751693664e6944250b95d25305367088a59a51d51834f58c2f3968ee5088c22252e8f025304223530abda4e682222128c124d9a5523e4909a4f8949a3bf94be9658af652294aa321a5aa2ecaad1088d45a08894be3bf94c1088ebda4e6a4c62bd944252a94064fd81f2530a5965228af652a8926af6939a0c38c6a2fd8eae975918230e8c2e0885183965948a2bd94aa2498a4a2958a8e380918252665d731a9096428905e3e6a5d5af6c39a4f8abd73218baa2ec8bb6ae8a079af4cb522f441030c781028b56bcf0c187720d253e34f894c1af1d76a08653e3af19406966a77a905939a516944237e93e215094c250b80a320480a1460d182af2cdd2af267f33b98eee2ef8ebe9fc888daf2cdf2aeb6bc751d8efe37994bdaf0c1f2aaf6bbf1d488c544fd13e7c04c9f2328c9daeee90e2e1a51e28d8c069ca46ff1bf9efe81686f280c46ff1bf9efa1b99f051bfc6e21bfa045806c56e37f4e7339c89923685fd31b486da7ed4f9f39aa46910ccf9e10c5fbb7eea01a7f49e817eeebba17785ee7ee6bbb79885da7966bb7338870201584313ebc0463eb80ed000c462000841daecce1eaebe5a23b9574f2fe974d0adc2a20a683d60f7811203e82b5aeacc5a2b1a689a9ac82e074a7e5a61e7a2a618a49a89ea26a9a69b702aa669a25defa93fa021104c39a1045cef27d8b5a238a96273b4f7f07a8f7ea6d66e39b8a7a1771c1f221583ee771a895ae9cc0aa77982e7426ba39b08ee5ae7c93626f6b9b00a80160754d07341a729ae5e5c21a886aa2218eb23ba6b9300780260866817a2981bea3ba8161ea8662049828e20b82ea8bfab11a05c1268b5a8160d7a8ed3ebcfae10569072bca905ae3cefa5c84fbf3ef844a33d89bda66c53a14a80b21204613a66861218a9819ae2c8860ec8eea3bb8bce8d78411ae1c02a006a659ae0cbe22fb9a29adfd9aa641ab7b11597a5addd0161f6692b05b855973ae92a73a8d626806b730638a01a2acc0a0bca8a9adbce861a96b6b0e6ab4215683ae2f0a30d9dbc3960c3885e0fd5047335854e23b90463ee62437e885727f8621f02a81360038219884e6c29db4b972e58b9e26057fb60698225fe9625836e242836a21e1b7a211890eb6a84286ba8906b6b1ad86c683d6ae70dc83820ba8bc20c7aae5ad9d29e860c542204869a860606f0baa06dad8c7a253d65730e7a571ad7ca7629f89420846b5b0528199ad5c09e1758461ad4c0b2137813dad3e0b283b84a28205f177c586da83d6b4b7ed9eea2d79fa9ad1c892554a289ad0c39a74b589f0d5a34262762932b5a291aaacad2aaa6b3f2b1a66e6676b3b3ab876e5d752934a487b5ac8c7a296d65d730c83f5088c2220fd613b2abab2226190daaad5f2b1bd86fa1b19f2a84ea42a84a5f7725c88ed7dbc5a28df58037db9f761be9f1510bd81e6038c12321a6168bc842e2ec8c8a605980a3b98a8a2be8d562388e02604a5aa249a5d55ffce029cd4dc737185615fed7faacf98015fed7faacea4165ff6b3f9deab3b3c080e15ffd5d25ff6b370e5884a0fb6b331d588a5ab4ce023b96ab70fc83ee2e5aab53dfc3568d0aad1261cf92261909a2e38a513bcc1ea8d083569ad883e3bc8e023df6b2f079aa6155fd57e1ed527f32b927d933cc4e93367a32f7a7a1a18c266a18684f305a84da4ecdc6a4e513315b9131255cbfa255486f2b5886d256caa2256440f2a9840d996e7f69964bcb0c98bc9447caa644766d72f7a6d598dca8e98d527f32e927d259cbea2b481ea2596b2b5208f065335bd36d48f066f46b2707a81e665f43e707a83e629353f721488564fd49672498965ac8caae9ad6b1f07c9d4dac6c75a5866b170b48b75ac4e40a1715d6b75a82467ac6b0f2d58b521aa6af307caaf1aa3caaa07c8e0626183f1a9dea8ea9d9b29aa3caceaa36b0b2b982951dac0da1da8351ac1c02200a88d60848a799adc3568d081ea0fc83ee2e7a6b5ac0c3020fc6aff992a3752dacbee2da69bba6e955a1d79579abec77e1e59561a73c1e6a736af7305a80d35ecd8235e6af321583f1abbc1be2085a432189a4135ecd7a33263c32d3a3c1abac62e0966ae78b68c51ab8ccae3318ea52dacc562da48230e988211f7c3021f76adf36389b1242c90a)) (q (ReplayFast.packedGroup 6 0xbb80526a399e1014c0520ab8f0250e92a297685b10abc5b249ea5da5074053014841a3c18f02380a62a0ab9a3d106c052380989698a98f238199ea0abda6e0c6a07a9fc8dca379a92d014d89661a85b20b2831a81e81da10698f22ab8f022dda5d282390da43790f20d58f5a2948a4e5768b9e24a8c3a27782ae014804609542af2328cde23b9042413910a3a58c9a39f82ad106d8962ab986a16c82ca0c6a07a076a68220f9a4e1878b76974a08e33788ca43690de43c8fd60d58f5a17e85f62948a4e576aa1e096841a34880960538b9e30e89da00e8c9e23b8e7e41082af0ab8f09693d8962ab831a81e81da9a0883e98a99b667b8efa67a8dea038860a15085f63f8909e576aa95625da6e625a68161ada6e9a0986a625c87a6778f02689586b2a7894e61a8f063c085b20bb82ca69b831a81e81da6939a1a3799a3d61ae8069a0887a16c82ee678a5da50799ee3be99ea37a80e2adcaa9539ccdea379a71a0f545b37de8c1216c99e667b8bee69b99de0c6a07a076a68220f839a98a99b6970a85e66698f2675986a424909642890163f98efa67a83d20f3880620e80e215087da6258e7250758972498eae319927a62599e22cf860a41787171c585f161aca9e2499f7229498032728e029fc45b316c98023c0831a681a5c2a1758030e683ce16c9a6e0c6a07a076a6820e683d2600822a2b4a66a02a83766128c0a98a986a6a3cf0268c586b20fa08e3c090da3b9883a64398426748fd6380861eaa9580316c8e723c0943939cc39a0c6a07a98f82662cbd84aa1baba116cda6e304839a4a6a62a97083ce16c943298f8da69928a230c599fa32f86a516cc39a3049a3a0c6a5c2a1799fe66a87660f4a07a0f3815a98a990669b9a1e08a861e2a98e726a3a66a00280aa61a8c0aa1b839a0f385b26008b2d16cc39a0f399fe672990616c81d260e855a3148542288a172749851a87145b368a99fe68481d69d188e216ca1fd6a3da6e08a831a81e839a6a3837139ce85e67f9a3a1eca4b25e9ab7ea1aa7428518d6284b8e728525a8f02a9a7f99a83cd69be8060b1e5c298aa68221e831a81e820a645a4c20e683ce0b18baa2ec975aae85a5fa1883cd693da326899a0624989cea6159af0f7a2be0709a45044c0fa044aafd648d0a60d5a5a9618c06a0dc57b7563a346a7356bf3628ac699b558f215a8bd511c8a6924a4f54adc3a68f4432f0cb8bb24ad8c866a74dbf037974e228825d0cbc32e6978dbe8e29a9d454c31a81e839a45452b70cba38a69750731de90370b48b8936fd9ae36f96be3ba883e304958e0cb9a5e9859aa6a999a9536fc32e69799ae304958e1de87b64fd8c864238c8a23a8bb669b8ae2511a07a037a21e7384b6b36f89f12b7cf5640d432f0cb96be2da8ade511a2f26a99a6e23aa61669fa95a6a5975223897b63688d6281a4adf20d92b641c9a9e0cb96be961958e1f2883e21c9a4e9548f923d48f8e3dd992207983028e68ade69b52b7961958e0cb96be1f2883e21c9a4e954a34243690726a7abaa69f992207992b66a3a13a380abc92b7e586563832e5af87ca20f8872693a5528d090da41c9a9eaea9a7e3e48fde64881e62b78e02a988dfa618639baaa974e17fabbd41ce586563832e5af87ca20f8872693a5523e38f760c09aa69a19a6ea2b974d0cbc83621ea28e0cba39a4ad9072511a64a9f950734ad887a97588be07797b63d79a9e6a58c561d488c28a382fe961958e08a90722b19a7ea9a8685975e7c6102a7e5961e5865af8c122dacb6a6a765870c6a52d95bc1420e04b6b9de8b6992ec1c20e6a5da0f34b6b693839666b9aa62fba586511a4ba20d8b6a563a8ae97b4b6b6a9a4ba20d92b681b8b6a60bd82ea77a8752dadaa692ea75e3a388360e599ae4ad9a961f2883e33e8ea62d48e86a4d82ca95b8b6a2dd90a62a2a3420fb81da0a481c206fa839961e4ba693a6d666b8836961a5d69c983d19b5c39666b8bee563a8ae3c09a5e20da5ef9d787ca3a3883e5868b8a6a582ca3a783de0f4a3329f065d796188360f7658766b82ca0bb9a962da90a68d0a77a6938d8a648657332d8e2992ecf02697638b3c09aa57ddcd0aa52597b3359f751ffc3b222187fd000cd1e36b85e6000595b6568aba2a39979656d9622a5995986fc46281c8d65749e1be25c9d253bdc4769378ef58b7dfd6801857e7e562d72ada08d108cf924268f8e31a892607c842229560c704ba2d50b1c37601880322d582c61a9a85e3ac8bd28f58ee5645c31e9c759138d88dba9188565616c8522129a51607c2ee961581b5a288e25a558172d486ad604d4826da8626654580f664861e533580b0ba81b20f358032868c515a9c172086565f763822e737565b6cb8d5e6da550b542965e5a98846596565f210884e59756270e691e28b6550b2129911530df967f5858276354bf338aa2952ed92a598885e64554ab8b78a5a27c53cb0fea92110bc42e6065067037a88d10bcc12542842e423980a2fe94aa60788ea) (ReplayFast.packedGroup 6 0xab8752304983a6378ebe931a5c2950987a3ba842e184964a631880a20f83969434d5362688a52cbc2ae401875290580e22cb953630498426388ebe9318f063b998829708eea6398e1e202965220f98ce0e5a61a6084b2f0aba4160cf87c10d3e4ae0d340db036873b0e5a2b50abc73a0aba4791cec73a3048b2d2dbcbe63264b2f1cea61655f473b0ab873a0388b2e6388efe3ba98de48e93d52cbc2ae3ba873a0388f063c098e62c3d24a4f5473b1f282af0ab809a1ea879e077815622a875222c873a21c887a22088f62c0d1ce48995d2488488349288f51cec8829608739220d53654b8efa54c473b3b78e9e1a9a59a1c198e26199652620a5320b2a9351c1e59a4408efa0cb964e574987d0c2c0dea54974d0abc2ae0c28c121ed430b0ab80e252f87a61cb87361ce830a3bf8706543919654ca5969508ee65479526380aa8654a8e929cda7ce54847071c18c028baa88620f88822228ee62c0aa865934b033208a622488a8a0c08b0e2c0a5962c798ba632a9ca4fa4b0f380aa8661f98aeaa698c91c1c83e1c198d6220888a3b9a59695098765918e0262998c20e583024e6870b2a28c891c1c0e220f8c8a2a287060b4aa662228ee65938e02387a5962c3964258e89da58f470720f983e220888a3b9a596950982a58a8e0260c98360e583024e6430b038984254d830a6368be6220888a6208c9a594430b320830a8ba431397a825d0c2c9222a288822228ee662096522988396a7698cd0abc0e220f82ae1e9872e220a5c29c282c64929842638953662096523c18bf232698e6aa198d90b1cefe3c098de60e952e48e964aaa1aa6663442af03894be20f87521ed82ae3c08f0649298426399892620888e607880a0b198da6338b2e4fb861e2ab82d7229a4d682342af1ed80e252f883e638923a3bf98de693888661e981e63498e260e8e922f887b60c6985e48e80e281e82c60e682ae62a8b2e63181da48c923612187524f982d60d980fe69f42af0c68d8ea1782ca0ab870a2378ffa40f8b6d0b5cc663a48be22cf869a2028eae2498aa66128ee63808a5242490963fd901642f905e1c287061f6a74a0c283120b58546354a7a5612cbbe6128c520b289ca1c28a4a4278ff92cbc39a0c6a07a048a5da92e8b2d607cc0a0e69c466075a4f624888d671c0de9b8592320a888d625cc5a31e54bf10b982231b8f02038a59a5fe5103617964a5749879324c09225c80ee4408c91442c7ee90f50c736c8e5a37f4fb3ad7821d3eacd1a35aa0728d54e9701ea43a9b7405b016a43135bc56e3da40af02b836204c4c97338897213194be3ea8fb244290c63a58c9635b512701e89168dc912561ace6a9195803346a1bd49ec06aa075153a4fa3320f3406f01ba74d43cd0f27e485967f850f316185827e850dfa5283dd413e3820f74e7f15ba3812d7dff2161a0510aac2aa8118ed281d42ab3b38eca810403f15b82aa39f904e41c8d023f5a282021806a00f857a7bb9fea73682463b69ffa2d7a8c6088403f0aa8e7e413803e3b69dad00fc2aa39f90723f5806a72c8086767856e340a28275b8b5e8da8486437822218b86360949da200f9b5a68b81de1bc9d9100fce563999daa7698d123b2803d437ce8e340a282a31507341c9d8a15c9d8541cc58e15e9f91413cfe6164904315e9fe13f9dd9615d9d893f5c56e8df4e7f0aa8e7e7f54f0b43f8c9139fdd8e1609f96161a00615b8d028a083ce0e8839a7bc8eda113a8c6807800a021806a8038b5e088965e0849e610aac56e2838e7e3f990420f283c60aa8f0a8f48dfe20a815e3b681d65d98c52aee806201e8fd6413a01e7e587022d799c61509901413c572ad29cd6088823a0949e562979fad410e2de15da2410aac2aa3f9dc4215c9c2d0aac56e0f28f0a33f8fd633e8cce32a882a05781d600486ae3f9857280782aa7ff4fe77ed82aa7e64fd77ea85728034f0b7bc85727ba4e9b253813539fca0e7f59f9215b858a7f883ca7bb9c3a20d815e3b681d67feabba01e87027fa8b5e088862e67842ab2d7805a0aa8e7e1b68e9939cc62e2294d23369a649337e51a2294c9f203a8b5326c84a0e590712e5cce623c8dde10549df9b6813601883cd276d9229e847172b5a7720798f463d3a3429578b960fc437f0bb8c0a0df441b21287663e59519014c31a3048052106a52e67945fb2498aa6294441b304805210685b368d8efe68e441b304805297099aa98a85b2672929a97694320c6a07a0ba990618788920bb9a2a2cf9a6e6878c66076a68220f839a37a8e7260e880668e9082ae08eae17e99fe2498aa6106909242590a2405905e3f987161f645fb30480524a6831a81e85b20baa62a37a983a420839a9768e720f2a92a970889250c9a6e30585fa00680aa04080c21ec8d8e2708b0668497660639c0d17ecc12014929a0c6a07a16c82ea98a8dea60e90820e6a5da39c83caa4a94324548de6703818e684441b294980229242af305812ea4789be2ee9151014c31a94b85b2))) (q (q (ReplayFast.packedGroup 6 0x7e348830b2a8311c9dce29219fc11c1e022963a0310b8e3468a441ff1c980e20b881fe9d78b5aab8811a1c141ff1c980e290581fe2208efa61981fe0b8872603888823be88fa237982123ecefa9669651237c30e1f2883e9de8bdaaa398829d78e8e0c387ca20f8c562f6839654687fa3e28ac22b68d722d888de63398be94593ed220c72663980e29de987e966964e9058f160cb472707f8f061c98f02639472707f82e21c998923c0982238798ce2f688823afa5c2594ab1e2a48de662f48833c0924a2248882a7a8dda9398b523c09866387811a0e698424a3875680886a20099765220cf026199822620884638798ce4928e022ec8bce2f18eaa3b8892e8a396522f68396546830e10887fa62c8a8a2a48d8226c88fe62f472707f8f022c38ee50b8c1fe04687260b898da48b8f023be80e2635870720d918223142e33a88e9e3108882966a4165fea77a07f82e23be870660f42e31f2883e966a416492986659498e60c382e23168c72aa398be633a752af242e39de988296696520e5a416619830e63987ca20f88fa0688dfe62f82e23b98db6a648bea2fc8bce2f198ce62c9536a168a7523ee77a620a59a594839690598660c3924a1f2883eaf28e029d498ce2aa939a43d98b223e95350b8d8e69de98829669652905986649288362d2811a068a6ea62f8ee60e88ac2acf8bce43d93ee0b89535220cc422c088362204b039dea59a90588362c088f5400cc5aacf4b032c0921d310c1fe0388f02610924a3a78f066398ea2939a70a619875623d811a20aab6e4a3a0211c9c1fe3108ede9d780e23c08f0649298e64f58de61c98dca3b9a54262f9822aa198ce31687e62a49882a1299fa54dab9643d96513c5d5d260f4c4307f98da3c0951107fc1fe63842c7310909507fc2c696680e2970985e1d994be48e811a60e81fe54b981e6348e92617987a60e869a811ab6e80841ff0b1a5c261794be61e983a1a6a59a038880a3bf98de10b8eae1d9884248e811a0c1a29e400900e3ff901691b90261f681fe22982ca0b4861e17285ce174839a63493e65d78b4aaa1a63e9b0a42279642c752f983a63882c690591010b1d0123ac8eea20f82c63a19826380983a63891fe54b878a2ff964a0c094be61e83960388efe3c598de92f8b8a3878de63e482ca63198b6426a37296a98a9404c2c660998e252f923a1a9a4160388efe40498dd0b1c2c6038a41660a42c760991fe638964a52f987a21282c560ad83a63894be440582760e98e252fa70a44051ff638983a52f91fe440575f3b9a20e3ac86a547fd8e290580e23bf98de9e28ebe638a4160388efe637a542631964a10b91fe9c28e0252f987a273975e2d498265918a55609c922249a78230598a95d7d8e290580e23bf98de9c2923a40456474288f9aacd563fa648a962e7a27554ac04665e55139d780e1543c66ea5154bf9de80e262498de3bf98e14f8c02200b833aa215237037892607b8aa6097a5ea29452331d88cdf337974d489e14a12ea12d488c4a6744519793d951a54450fb84c9eae178a16940fe11e84c87ce84a4ffb2d58b4a312a7d13d9c3962e24f1760e987a5928c9a63447331cca4dd3bdc0660be4adf2b788a5353c2d29b84b2f0c6a07a0e69a5e0dd42af2fc83061da411b0468ffa0ab900640f98e235698de2cb985e48d842e1158d4e592ab3a219900e9268ef5353c2ae2cb919648d4d175d79a9a667411b48d8ffa2cb82ae40187520469222966a77a48997f9046d23640f8ffa2cb82ae40187524f88efa3b1a59a9de97fa353811a3458f1661f411b35392369668b2e3fe97fa9de903e4f88ec60ab90063588752046984e61b8f170e58f15046d2362cb82ae40f811a4014d4f48da59a40f93e20ab90063588efa2cb964e58e811b1f288aa23d88b242f8d4e9d7a36a48c87baaa78f660f790fa2d4811aa3e53e348d8b2e0ab93e261990061f290be60888aa1158de662f88f69dea75e9daaa9e4a393d66338e86a578a9284f53e32cb986648d903e0ab90066398e461f290be60888b298152372cb82ae1ec503f2cb82ae40f87b148cc7ba8da82ea0da82ee0d982de0d79232433847632daa9d48cccea3a98cb62d48e823678bd224ea4368b6a88140fd03e3fe8b2e0ab87ca22a8de648c9222617985223da75e9daa3f6aa798264f598563a18ee6a578a9246ba26684486c688a52332cb8ffa96697fa0ab90be9de903e401875248c9227473922649283964f8523340184564f58ee646b9fcd3bdd1fe9db987aa3c9d0e21c8ef6387821e7a451ff07681e607c93e66318e1e95951970e6887a95f87b940fcb2e3fe8d160ab90061f2a59a22c97faa5590be115a136186903e6374d17345986542fc4769378eba3b9503f3fea75e3a382ae1f2a9562cba59a5fe88b29de900640f8efa2fb832e593983eace91fe9d2503f61998e64a38456186a136908a1d13fecb2e0ab8c121ee4b2f9058b2d3fdc83698983d20e7a9123b74b2f0ab87c22cb80e23bf8f02) (ReplayFast.packedGroup 6 0x1db81f249947bf4ac95d24a6476f47c905e5918a4911fd33647e930a0e58a9e37993162738c5a771926d036e806036413304c89b5036d1e20e5847e45c92f64178cc23318cba32b80da4bb9d9a2fb92f2aab90e1036d2f6259920e11f917241781ea4188bfe1e680d911fc96611f92ee48392f6234801632e8cae0088c128bc88ea98591aa4b78d9e04f8c3e35880e6752447f4bd8c6e259905e4a292f611f91e21db92de2498bee37992e241990da8d08356546a03e5e492a91dbc47e4789c3646a8de64b88c5a2a4924911fd20e4bd8cba008876e4b79c362c891aa1e68de697092e24aa847e1ef92562a4a5dd1dbccae32e894e367920e4bd8d62008a5c24aa847e49584561db87b285249674bd905e234896645c922e46a8c124bb8bee4a39dd64b78a9e37992e2316922a37992e22349dd64b7892619d87c60d5a03e8358e029c28cc200a8cba008925615a848217b85de17aa11d4a3d2f648b91aa304928b49f92f148bc96645c905e48b92f24a2a57a4bb528b23492f277592de2a7aa7a4b88c5aa0191e2492d0f6495522f25991722348cc23318cba32b8e2e48b9d9aa0aa9764b7a61623a8c3e81a52472d0a3dea0b52430e5958548bce2e25991724bd8d564b7a82a49f49674bd905e25992f248b8c1246a88da2d38c522ac801600896261daa6864b7522f25992f249f92f5418cc1246a4b0723488d641849672598b064bb50633038b1aab74a4f0e58a4d2c1d05e00588da2d380229658de631492de4b8838a2498aa6304962646a8a4f0c0a899259d05e293a2964b789262ab88da2d3a80631491e20e281ea259a2769db8ebe4aa4a4f48b905e2ab88d223591aa9a2906243680d203783564b78d8e26f89ba2ec8b064b889ce3b9925638081ee293522f31690e337992e1418d1aa4178aae4bda68a43690e23dd8b464aa8ebe4178ef297091e1271d06227186c21b59f15487c8d2236a82547fd0da41951ef7b89ea647b9e9622c85ca7ad51ef7af9ece1c49e9546ee0da46e945a50b51bb83686e650b517f0f08c51440c21a81e50672a49895326cc9a4a64dbf0c081ea36f505f41792e641991fe4c6506744091ba41792e64c88efe4c7a7aea01a57a96592ca47b917e41992fd440d10241792e647fcf024c8505f9de905d465e7e681e826e99a505f4a292ca4179322574a59a47b51033049319418c9c6a0886be1b4a0f5417e4164ab50570cca885404ccc632b8cc232e9d993c5cdba9114dcf20e9061360c302353c78a9bb411b0c0811931ccde2373405b33489720164c4304aaa4d30ccb5e769434f2f7834e9e84ba708c9cb12e3ddfe76f85727774b6324988e2273a28697e8a492c3d6021124b03741849e821469f037869d294c48e8784a1b0c1869a93849b3238a4f124ac20681e476b0378bf60c0a7163b482e1103c40e4178c32415469f1de8d4d10bc77a0b4a5e10d4cbfa955434342e90a6a8042e307a8aa624983029c8974d07fc30207982e20fd418b36ca9be06841870e3a3d9046cbfa037a715001c1fe00180e2321a6169d78bb2322a95e3b98db233e81a22b8a69238a400707f811a2248006321a57a2ea8bb2a3488ea9c18ee64fd888e3218bb22eda30695e834223a8baa9858c120618b6a314818a0c2cdb238a418b32d8d3e8cc8749061c01a003a5b1001c1fe304800632193f60e68baa2ed8c023148c8a81e975a28689e6af183cd001c1fe304835254d93ee594842e63381ea00198b22fe830a2948b0e639400710b98ce07a81fe30495360c09242491908e96598be63989ce2a686429bd8bbe3aa8ebe9c1986661698821d8aa569ada9ca0e58f8e3db8b8e24aa9a6a6483e6951876a06281861ca8722869869e001442f07f8af6639830a8b498b10c2c64207f8c1254d8c6e2b5830a620a4f63e48f52ab3842d0c2c1fe30495360c08c6e93198661d8830a079842d0d4c1fe3048c6e3bf89b22c08bf62d895324fa964e1e580de0c0a88e0d4987e3dba4c68d0832e667842d2d8cefe26c8b0207f8c122bd93de549964262480dea2398712c0c1fe2c0a5962bd98a12c0c1fe62ba2d263249b33bf81fe26c8b622c08ba662b908e4fa8efe62e89ce07f8c1254c83022a6a6f62ef8ebe9c1832e61fa4ea60f4ba707f8c12965951e6248bfe60c986e326a6166294b0328f81ea2c04b63593a59658e49b328f81fe31b89b22c081ee10b4b039cb937926cc9262fd8efe07f8c1226c93ea4d0937a62493ce4f48c9a93d93663e48c024268b0126ccbf63bf8a522d8832e5938eae26caa552d8ca522a98bf631981fe30488920468b0e534962e62487960378eae0c1a9ea58c962a2e98eb21a686a67254b0f2a9892607f8c122c38f92426a73a2928c3a89d8bb23aaa56210383025484b0fa9591966249845294caa624981fe3048c6e931a70a10b8e0229490a23e68f5aa8780de534ab365454b0307f8c7e9588a8a9ac93d926cc30e103492f2f788e22a389269b448ff26b8b3923ee73229f48df7f384c2)) (q (ReplayFast.packedGroup 6 0x388aac9417cbfa42c5057370a98940dcbfea854d9f18d9089207c81e9dd495b2f78959356cc5e9e54793ac180d91e1c7921e14c9b041a83531ede62a4a9fd5294cf463d4a342439aab5132c0b28eb41bb01e891e28d81ba9d344b383b8eca83d449b12c8a52ad3849a12aa0bd12cc4ca48984b2130a135132e08281f84ca8224a5312284962944c3f2a494b11e6dd7e76086c275e46038a88bce948434307c88560fb413f2f88b3e31989260d041332a9a029036e7ae1e68132036905e04f92be18092d23bf92d6965a57a30f4603036813e4af8f0204c413f1e683e2036905e330802a32e802204f8c7a4b48d5a085916e2ab81ea79e8c9a494856a19c8e6211e8601356c13e19e80da31e92d24178de64b18a92326c1320368c7a4b48bee1e683e24178cc2331802e00a8cba0088226494856a1f2a41607cab1e797883e3b892a61ac848279885d247b4c7b04fa57a04fa5961e68132036905e30fcc124b0916e2a9876a469413f1e683e204c80da417802a00892d630f82ca31e92c2a5d8d5604f8c9a085916e07a9e7d326d2c22fd92d698588ea4b3895a4b14c7b03692d604ca68649f4c3f03692d604c927e03692d61e6813241788d20058b424b38c1232191a63038c8a4b0a9762a28d5681a876a238916e4b18836a89479ba0187992facbce9be48e73ab830642e479b03687991efcbea96a835647f479b9eb91dd04fc0da3308cc632e8cae76692d504cc0da9eb92d9036c132036813e96691f904fc13204f933a417879a4cd8c129a191c64c28302490926d1e6c13204f933a3308cc632e8cae31b9d9904fc13241780da1ef879a471813e4cd8de64c5926e316a7b11e6cc124cd879a239a4164ae48e730493360e588d2217830e1fe924e4cb47bf04c91fa96680d904fc132417813e95ea5969f38d9e4c2479b2ab8a9e4639d164c246037969e5e1799e8104cc13203686021e6a4163c887bd180c79a18081320f887c64178cc200a80222fb8dea159800630f8226239919930fc0da1f18cc200a905e37a85660e583e200887ca379883e089a6228d090da419925e239c1f21509e5d1e6c79a18081320f880da4178cc200a8cba008927e470a4161f2832e38a822649a84821dc81f27ee88b279a479b036a68604c86021e68ed2239815630f8d56358921930fd3063569211239c3e241788d2005802a00891d680e821604d9e6a73881ea25c91751e6c0da985a686a5d9a663318cae3a9a075180e83e0364133a01813203687c641780163308b4e00a802218091620858de637a91ea9b7856a47491ce06381ee1509d59180c67a1f18cc2331802e00a8cba00888369058dea47588e61ac848215a91d2473854218091ca8608099180c456180a11d11fe1ae85c858a828413f036802211f4133036802204c813e11fc8363218c8a2ed919504fd1f60368132985905e005802a0088c12464a686479a976355813e5d4916208581360379cd207b91d104fe6864798d5630491920058022472813e1e680e674da4161ee4133a0191f23be91f5036cc7a04c847e036a6864cc40db0368efe30f48e7005802e00a8022a0191d918ec1c248741330368c3e3c0863a30f847e03688e604c91be32688d22c88ebe97091f2a2380d294189b9326c47e239813218ea5c211f9036301932603691be30f8bfe32691f140dc0da46f918630f8796417802a0088ebe415a88647c821621281ea79a873679c48e718eaaf611f463b30f847e036905e31e88e6965a29674592b2485918618e903647c841a2038dea48e503700a80220c69101239c1324ac91bea9b90364618b221f188d2235a80647ca9eaa238bb22395037210a80637a91f248e839607a880e18b8d5104ce2f204c4b07a01919104cc8d200588d60088c0e2c18b1a04c4c7b30f8f020364c57305a78130fc0da45a905e11f933630f90364cb93363158bda30590124ce9d164638aae31e90da8d0a80ea0192ba54691f945ae68611f503740d93363018c85438c84a418c39607a8d5140dd036234924d40dcc6e30fd1c62fc8dbe3799316419a80643691fa8d0a4f511fcc3e11f80da36fd0124ce8f024cc4c3f11f80da30f930a3bf930530fc0da11f8c3e32b8c8698588ea2ec8ee6068aae2a114c3f00a80224388c124178c3e4718efe4704c3f30fa4f63e38f923dd8f5236f918e3bf918936fcaa636f4c3f47e8efe47d447f036905e00588da2d3802a008847e30fa57a304813645e8de637a81d60018c520e291b636787964188a8e40d9162037862e0639cba39b9cc140dca8e1e58bfa2368b4e314838a24987c6234884a293aa160b28b424d9903645a51b7457919246d8aa618b884a07a818ea69517b00a8022438cc862ed9101418d17a0b891e9367c9264c5918e47e8a8e2934c9f37a800530fc47e30fa57a45d4c3f11f80da4178de64fd8dea4be91e60018a4b2a68967212839607a818e18ba9a51dbc846327447fa0180da417847e41780da3c0930247c8de6249930e2738a8e) (ReplayFast.packedGroup 6 0x4828379152e61630482f9151cad62b68aca5e591965e9445f7999e6a79b87ce116c71217c40574ec97765e3961e21d978a079920648087061a886a6908ab6e00980120a991da32f8e7a15a9e5e7a19e5a7938546152845a11780562c39e55015cce2015a6991c1c87693f46ff1b386fe1bea3ee47546ff1bf86cf1b3870680992c61b786e67e69f7680b47071ae86c21ad86be8169fa27dd9efd1b3e03280887061b286ce7be9f7681152cb21e88bd4b1e02280986e27bd525f5d8aba9475d1d680c9fa21ba9efd475d1d67e786f67be51d71b786e27ba46fb95291d61be86e67e751d781186de7ed51bf46f93c62b093b946fcada2b197e91bfd1be1bfa36e004a8fd46fc07ea4f8caa1125197423979922fd05a20b88bd416c8b21f24fb70e6a65d0dcc7aa41683713cfc562371855e0ee8c513cbe77a1574c2f542919630b885a21996c530bda425aa497f031a9a9244e1a23b2a19d107cbbe884419b066841e87586ba830441f1bb86c282b419b879a0b21b5a1c9065cbfa9578f769c3897d03ac0ea090825273140eb737823e798404b2f48fb630b8bd209e826a09c8c4a2d292c627da01670e819a0128082244894e27091d60cf80ea16d83d503ae44e09c822a03a9bf6160800503ac14e00e80ea3cb8f3e06540eb00e80ea02580061609c6d012cb4a09e8272012819b16ba3928d98506270404b8059c3a27d827208a841e913819a012814e7199c2e160925e10dccda131a279066c04a0539bf66f99bfe160819a3d08fa610d86f61c09bfa3b69c01107c2726fb827a8059c3a08a841e012a01670e814e27d922a70c80967189c2e4b29c661248976066a9ae46f441f27d92ca70c804a053819a3ce8fca1079c694b1cbd24b18c2d4b2dc2e160a01670e52c7312826a09e82729c48b4aa198911107cdae179841d30bc27a2f48c2e71852bf328a54d487db962389bd530bcbd230b8fb609a827a3118a3a09c89b6323921e6fb9c5a25b89fa6de9b1a3c19b75487cbd230b8fb609a827a3118a3a09c89b6323866e6fb9c5a25b89fa6de97de6dd9e1a29da06270c84ae48a9c653edc26a7014e5f00e8fb529cca723498a664854cf30af833929cca7233c8e5e3498d9648792be29c8cf2397865e43188ea4aed2ca4ae521f3978a72349921629b921e3498ee24b0a3ce4ab52c333c898a36452bf29c8cf23978d2621e8d96364866e0878a6e4878c523b8816a4ab898929cca724b3866e3978d2691a52af02ea40d29cd2be4ab8a7229b8e5e34992c24b392fe3e792fa14792c626d8baa28ea43e0ef8ff64b952ff33d850636552fb4b3887a47688b222b92c24af92ae29c8e5e3498db28058f9e141851e196887621c800626d986a6fc8baa90f83be1a89f6a4bbd90a3be990d4b9d90a2b693f14b3d2be39792cb4b2994e3c099914b2cefa3c199514b1d2c62b08ada50052c75038ac665b52c3397a34d4afd2be32294754afce5e32292bb652998a3bf998d4abcd2648545bf34085be8a052874a1967e217886263a525f8e38199472c46a1d350b323580da42c91c91d6c75a49752ab0c8ab2119ac66a00152a7a8493f219099094a6c09e34685d686f528f17885ea856528b171927f76c800549bcd029f2526b3c1832d499dd2a12ba1f1498cb56605525f1a6a201496ce3e228832e57287726da52572d48b4e36e8d0233252531289239492c01a8b0449b14a849a401404b013804a70a4fd334f848138dcb522d3a755344cdae4928e363448fd24328e09492c5d28cf43832f08baa0e0523b346ab5535accda1258d1a35a522f176aa5148acd2648752272d28b563bdc3663bd504725c9045487cb522d38cea414521b1718005485ce5a0c24093024823a03b52132d48b5683c49133118b4a9b98911483c0622d38b56056aa31383cd1e8cbaa5e383478f1e397ad47fe3469dc51f72b48ada6de51ef2d28c51084c02200a821147ac71e1f989c5479cbde5db51e36c890aa67551df4778aca2b0948d477d4862b69b75474c77a1df9615435cefe5c44a6b2ee8a6a314471f43591d21c79f1a1bb9f812b7cadea8751bb46e942e83651db007802608451d72d58b4a0be51bb51091b9474d0d61c786de1b99f25473e70a22351bf00e824a03b44cb13a84c92e3cb8e46fa0b215ea09546fc58e160a16541cd072530516716d8689404d26e45992664048f02495501396680da40491be2bf88da23591cb00a80220848e1e2a151bf42e9011459c0da2bd90130369012459925e466cae23225167404926a03688d200580223218c1249ba2d2300aa72322919a49692622be8d56238916604d91b70379d49404d01249a48f325c88f1398ce62646519754294b9411c04641151932ffa8c945ecc0a74251772ffabcd24bcc5e24b41332fe81312e5c05e2e5516f3af949903ec0faa41516b07aa139458c266a5b510301aab511e4c8da1e44c9b0cd8c99439cc46933417b05ea9d1371c17a37150bb94d80d942ce762036508b187860a0384e23))))) (q (q (ReplayFast.packedGroup 5 0x7e5451317585111cac72a4b282e67e4472b00182e615d9fa1144d12a48e42e74b280060b985721629fe10b9c51219e92ca9058d4a0b980067158cda37681823798e2e08a8ff63ea846e01092022a28b262c88afe395a72a23188c21d4883e28289724a68729282e1ea15fa16d1cad7e65f895025f797b22738c5a0c18a0a41e8ffe1ca8eaa3b9520319e92ca905851235282e60018faa11b80427158ff63368dda3798e2e08a8e764de929a93792014dec94e25d89729caa1fd4a6c0963469a853eae4164b2867a7158ff63768de638b828209988c62308e761cc92027f58cda15f9eae4bf8faa253896a9caa1e93fdc67a12584c6480a48611bdd2a15f9d190b9cd4a144a5a60778ff60b9a41696981de481ab864a6937a934846e996529b19e852e09991929a54cd33348eca4a64ff79698ff6026527f7a2a0b6173a099352d2ca19e927e4e68d0a113806a005a36a144867a37288c60a881de1368e5648181863328bae2ec8d49177e1b61779e994e6cf6a8e09399324c046324539b8da8b86077a8e54dec0224d9ccba120519323691914d0e176783858687c533787a9e06161a16d4c9ced286452fb15e859286c451319e8e6614492f94c8dd2286d931f48ba1214c6dcbe78f922e774451314488c64b382a14c3c47e15da0b94bfe1ae15ca1ed4bec67a4b280064b980064bf867a4b292f94bfc67a4b292fd4c0d2e64be92ff15f858a7f552fb7e585767e452e77e89fe215ca00529dc8d62368a7603652cf143a5594b2c83637a8dca05892c715881760f551e731791e5482d20a837a19215ca1d9482d20a859858a825520b15f857682c52073a78edd480d202848857284c5203162857e8475193235919203651db175a121465c6f27ed514f109914d464cafe29e4ce33028185281caba2388a052c3dfde3b38eda7fe48df4508c8522fc55aa4a817610041873da818522bc57a7d19f521b09f491fec7fa7cda1a21b6a17d1fec7fa7d086be86347fb1bc86c27cc4187061a5091c4ddce15ea0a91c1caae5e746671b09c7517ce362157855a9e3817647b454717f825208e9d6912ac4aa2379fc112ac4aa810848e7ec44ab12584aa7e7453f8d28c85117c53e17d437b0c3a991015c8be21c92ca22f88ae4168662199865a17f883e1bf97aa4ec97765e3961e0e58d8a0798f8e3e48f763f788765e28056117a89e4768546a6981820f782ca152837a53e91925eb437b1bf961e5e2830e5e3839620f97a61fe97a2) (ReplayFast.packedGroup 3 0x3a98a023028b4a2528f3e76c897d280cc0a0d9913d252cd06493447f11f8eaa15f92fd0b6c67a0b68dea37282e620da5a61ea87a242fa59a376a4763798a0a304894a3b98bce3a0917a3a9494b19e88c23b88a020d9836e252913eab04a0319e88c23b88e561eaa36a0a782a2433815a8f58182089831e45e8e362f4836a9aa97a65e597a25e6979e28097ad3aad30e83f494b0db8949352c7028754b7b70a9c761b69c85282cde60b9867a257dd162c8a69e241c1b20498c162dea9dea2e42e737a82e51cac95e241419b2e3819a1ae86c21c442e720d8d4a8ed872a0b9867a)) (q (ReplayFast.packedGroup 1 0x25f858a1639e4125fdc5e87e494b842a0c21649dcd19eea82aeb42db20d8ede37a82e620da5a61ea867a8da8dca3768de61e88a0a0b68cb6) (ReplayFast.packedGroup 0 0x2db20d82e60b68a0a96987aa3768e529948ee5252c94a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,5378642594998538279),(1,88108),(15,14042440212525),(18,4439155487956083343),(20,41759284),(21,25950509608),(22,11407790846519817),(27,27432946313),(36,4758337853920645636),(38,25952604724),(40,2181821884297139231),(41,25953915537),(43,6520674013221508),(49,14871640494247),(51,1912739255313095791748),(53,95884),(54,105667),(56,25814925356),(58,12113722515985),(62,14251955659399),(64,27026076295),(68,3627732807755309705),(70,1876317633397928465),(76,2784586084132881),(79,1118157802722487996950),(80,6836302568296580),(81,8670227179314823),(85,30249677481),(87,55122571),(88,87693),(94,27702433451),(95,14247785994379),(97,29046954149),(98,16524806559916),(101,7586881547922321928),(102,590826360341536381848544813),(103,9434640316897796),(104,16524812327084),(109,28642218644),(110,8177094602594952),(119,28504847017),(127,1043558275920834343441),(132,26213949583),(135,27690344591),(136,28491950096),(152,4902630614198654984),(170,32810037369),(171,9858297366852113),(173,3754080305619739276),(174,16656067552917),(177,3092013497195602152516),(179,10915478337514015),(181,896201130673089572912),(182,63275665),(184,2784589441151505),(194,32275025102),(196,11792268654812168),(197,12252776573075),(202,13356179985540),(203,32260022326),(208,10068167992557082),(211,785376304128700459016),(212,9856644067895313),(213,211791),(214,12528190827145),(220,3501595528818402442),(222,1043666891111491452442),(223,14661984791688),(224,28368253576),(225,28230899338),(227,29046950533),(228,7296517979840132),(234,23932512403),(235,21380014731),(237,13356717902980),(249,1016014860589587770385),(250,19662099985430),(251,19662099985422),(252,19662099983374),(253,10066995192540174),(258,13357121612429),(259,1018473647945519507741355025),(260,25543126158),(261,20075359784997),(262,2182033334934986783),(263,8706991291186842),(264,1356409523169436475604502),(267,5047133657292357145),(268,1025597568283200200196),(269,10281058110280196),(278,1426727555652284504101902),(279,5446372444967296526),(280,10351220965264902),(283,1737170467761924885000),(287,3753621669412905005),(294,4185826496421120044),(297,3392558803611570697),(298,15967658264617),(300,4403688677065388068),(306,32124522121),(324,1034911435143677485071),(335,122081),(337,7328126363509257),(338,30238123140),(339,20217631100425),(340,10492234943714826),(364,16522764386868),(367,49629845),(375,2198555242800705986090),(380,32932190379),(382,11759150042456590),(384,62486175),(388,7893141671674417),(398,27567425169),(401,501162027321578617839626),(403,2021521471400058893),(409,3807312189445138980),(410,32392946220),(414,8601579650385074),(423,1533938095216669201),(435,12944004436021),(446,16792833574965),(447,12944274444341),(449,3716883744138743825),(450,115281),(452,2253571004612508670500),(453,1044117110335662203400),(454,10911423485731878),(455,8597930790430773),(457,6486453972388872),(458,3212767088534905901),(460,16449639108775),(462,1587346799245663240),(465,85655),(470,1737314859203776244249),(474,2182562408059122193),(475,5660818100069358106),(481,13216728019513),(483,5919229587253273),(484,27968486544),(486,2253823699325828737036),(495,7572182309449),(498,99006),(502,11052161512006698),(503,9859947973849620),(509,14458252261035),(510,4401999415700646442),(511,25282040991),(518,27565323921),(519,13288004465805),(520,25144141964),(538,31319218341),(539,1118066216630608997393),(543,49114783),(544,49293837),(555,590826360340754685047351309),(557,3393190481241602060),(559,12804953030294),(563,60141781),(567,59085978),(569,3811435706829984263705),(570,59087505),(571,11406618723912196),(572,5840366359381545476),(573,32402408636),(574,2198916836733842170500),(575,4331669022240219273),(576,60140233),(577,3754186340571619981),(578,14872049166469),(579,15696548434117),(580,4403688677870694442),(581,15695473642116),(582,15696547383940),(583,55675533),(586,27824827537),(587,4088545417140809),(594,4402140014942677037),(596,32406340798),(597,293118359199224309131521044),(598,3981685824983572),(599,8493479470641809),(600,7402901637503626),(601,739295614101978627601),(609,10105486972067342),(610,8671395410446998),(612,8671395412546198),(615,22860613667),(616,31326309001),(617,11970669802986004),(620,1549749397164411139404305),(622,15970888681608),(625,8597655107217461),(629,33081623225),(630,3876132708717076),(631,7047477656097414),(636,16108059989642),(640,7508316920296073),(641,11688988263092748),(643,84621),(644,16933632420999),(646,5588619562386745881),(648,1903696133708881143955),(657,1135511821040401456898184),(658,1425851153596562961),(659,739295614445572338193),(660,9612010123181582),(661,11759150042745870),(666,27835315343),(668,8425102249369134),(669,62496963),(672,4294759445659458692),(695,193735657891631020141452296),(701,63292111),(704,1736990112672209195556),(705,26212318232),(707,13012721791530),(715,7613590856872596),(720,30254925972),(721,19257708261896),(727,8175716430535181),(728,813190783305485917192),(729,11969020535539732),(730,16451657373322),(731,2995146326294041),(733,7984500744212),(734,4402949392941738532),(735,29046966420),(736,32805040788),(737,32805062804),(738,1587452352362197524),(739,3320853479591800877),(741,2960444330364965),(745,4935164522405384),(754,3754291407953403012),(762,49102487),(772,115353),(775,16999520741521),(778,1118157804029904973844),(779,13219151821887),(780,8175716440002605),(783,2217325329197302061584),(784,7332185273344654),(789,14458119876249),(796,16662520235181),(797,16580758279300),(798,6556410934481934),(800,59091664),(804,1108825956161721212425),(805,2165851617491962377),(806,13837221043335),(807,123436),(820,2111632497415573007),(823,345333391439504313953297),(824,28633549465),(827,16868545252552),(828,6414434241162886),(833,16863704746637),(836,2003295967061759498),(837,2127673134846066193),(840,13352957452941),(843,16042699105430),(850,2253715536025596480021),(851,2183829940423897622),(852,600638190020214928398),(854,2996179539890708),(858,12674084645129765),(859,51726893),(860,213845),(861,181077),(862,8531210907521730),(863,8530729728574633),(864,2183829940423900697),(866,19661701529105),(871,2038869295147262478),(872,32273436840),(873,41755271),(879,32271074881),(881,53303467),(883,28235364011),(887,166693),(899,1035021001272032513551),(904,8424760806835354),(909,32946113747),(919,969752721797568010761),(920,4313336932911620239),(924,5766898775895333393),(927,43330093),(930,33081648818),(933,7402279001464973),(934,5357938585176137),(956,14548061422108177),(957,14593398482057),(962,11443182326026280),(963,7081983121665035268),(964,203559),(965,45176463),(966,221977),(967,3479087575113048270856),(968,123617),(969,15240887951174664),(970,8459667476345910),(971,31457630379),(972,207625),(973,6274508474834477),(975,31462086827),(980,217873),(981,219921),(982,221969),(983,59081375),(984,1626381699705941283364),(985,1587452561877381652),(986,51730597),(989,215833),(990,960764735757185739289),(991,1984404021099373068),(992,13150433142418),(993,7085275518150801),(997,10102389892739120),(998,221983),(999,31333114536),(1000,6020790444393520654),(1001,203557),(1003,665327331016819347974),(1004,4294759097229713034),(1005,28630131333),(1007,3898195765886259332),(1010,199467),(1011,201515),(1012,32125832838),(1013,43321389),(1015,217903),(1017,6626363067095564),(1019,978832084474884268047),(1022,55408792),(1023,211767),(1024,1750498178957590033),(1025,23129511976),(1028,99886),(1029,213819),(1032,213837),(1037,2182033468608229908),(1038,222017),(1039,1737206710017479958566),(1040,6626352329677325),(1041,3699591022661129),(1042,203589),(1043,25278106252),(1044,16662251817154),(1045,32133182635),(1046,50688689),(1047,491865409691184547768328),(1048,373667590336929423441425),(1049,24202298039885),(1050,572450245893787458245188),(1051,1749582148462719508),(1052,12117487982637),(1055,6363381639242355738),(1056,7894094069127723),(1057,217933),(1058,13217237851665),(1059,59087561),(1062,217935),(1063,219983),(1066,4263160526942742),(1068,32399525534),(1070,63283395),(1071,47796391),(1072,7083676930625537058),(1073,16454610150060),(1074,208751),(1075,8174891275718697),(1076,32400841417),(1077,7047747280601630),(1079,15693317753484),(1080,729819441938946866705),(1081,32131618447),(1082,185125),(1083,2092665373828857369),(1084,12942121654797),(1085,1750639123141246489),(1086,1737170469836129591343),(1087,185157),(1088,13766353039497),(1089,16662251280013),(1090,7402831316612749),(1091,16589227390097),(1094,217969),(1095,6026877271229082641),(1097,8600682262505613),(1098,5318192614606393360),(1099,1804118820294498826),(1100,4331349739700247083),(1102,1984826306456751172),(1104,56988826),(1105,1922197484757135991428),(1107,1626381700531650058793),(1108,32529540748),(1109,14388450632333),(1110,28507736741),(1112,21243959945),(1113,16518493856400),(1114,3876957338484241),(1115,48060587),(1117,19257708261908),(1119,28238772885),(1120,63276209),(1124,32397664910),(1125,8596264448182293),(1126,59088589),(1127,8459668684337718),(1131,62771880),(1132,13352958760068),(1133,2143357926889411850769),(1134,8597930794108981),(1135,4330644818406711848),(1138,4439682704729789078),(1139,16381055431838),(1140,8454709711237685),(1141,12944000755765),(1142,1737062235410834150415),(1143,4042416641282449992),(1144,1002989831802859663929878),(1145,23380213668425),(1146,4402246326663850037),(1147,55940250),(1149,4330647011117537297),(1151,5174113710141874696),(1153,63810236),(1154,3393192961734897709),(1155,28357499529),(1156,28370107059),(1157,32138435761),(1158,6626779440683052),(1159,2217651986957105928773),(1160,1736990112672211292710),(1161,28368513673),(1162,62771923),(1163,20218437193225),(1164,345333391439435594476561),(1165,1984368424414622225),(1167,4185825808144715817),(1168,2038411621419466262),(1169,15490522110117),(1170,32126883463),(1171,55937177),(1172,20217631886863),(1173,30925477541),(1174,4330223569091719729),(1175,21384796582417),(1176,55407795),(1177,2143215221273492738599),(1178,16517127504438),(1179,15760426880136),(1180,3320915998990948907),(1181,17005177559205),(1182,15691842407049),(1183,1737170469698690637348),(1184,33214519461),(1185,12528167712308),(1186,12942928595084),(1187,4294052922707957263),(1188,24878067764),(1189,33213237383),(1193,16512018835505),(1194,13838566896273),(1195,13145724755594),(1197,61711547),(1198,32271073326),(1199,32272914604),(1200,4440002325197195926),(1201,16105635665548),(1203,16036513532557),(1209,6626779440642093),(1211,32237709358),(1214,4185966812435077645),(1216,12942928594989),(1222,1390574301065611674935820),(1223,1390112808202592697209865),(1224,1390574301208135869686314),(1225,3393192542825904170),(1229,1811173830293925683245),(1232,2143215223620707049517),(1241,26220252806),(1258,14661992657556),(1266,7403108342513295),(1269,64873154),(1272,8670225161075864),(1277,59087007),(1281,1071787896534285455880),(1297,600638190227451559449),(1309,15419116929070),(1314,6238580965450381),(1322,4312844351709197450),(1341,28636704409),(1343,63282833),(1347,4186425800589134993),(1350,38401764895),(1354,22279223282185),(1364,12527377613369),(1367,7047336037483065),(1370,7331704637039246),(1375,28502748312),(1376,31466816702),(1379,10067203499766801),(1396,8322989976095),(1398,11759150178277902),(1414,2093088959878151705),(1421,24202298038801),(1423,1162745821677043136082958),(1430,4330505726966661161),(1431,6202088480580111),(1449,14183496228486),(1455,896327513761860304401),(1491,9856648229432337),(1492,28504838801),(1493,3843903184819522692),(1494,28240091802),(1497,16589633696906),(1498,28494080647),(1500,5992632055781900),(1517,1443442098927313420),(1523,3609646662479565376),(1535,4309706535677499977),(1536,1108825958292836601350),(1537,41759374),(1538,20709712517),(1539,8454161041490481),(1540,8457462799695921),(1542,3826100226458150942),(1547,14663326966404),(1560,12666569828485),(1569,16383207118025),(1570,32399002244),(1571,63298754),(1572,123579),(1575,7442766772962079761),(1604,28234569899),(1605,27824829063),(1606,4331880128472752271),(1608,13219824757918),(1616,3717731396601003535),(1622,8458432378346030),(1629,8424473149611054),(1639,19661164658193),(1640,32265819813),(1641,6626917686474288),(1643,16731094460561),(1647,3392910653373043239),(1649,1533938094001367057),(1662,31461054611),(1681,32677927084),(1690,1071499419523528271884),(1700,32946890917),(1780,8458431314838094),(1786,7297072978272909),(1788,3753621256284446765),(1807,8706510660405393),(1809,14663327232657),(1811,7048439730082438),(1812,4185967232828887085),(1850,8458015777018420),(1851,3609503721126662664),(1853,161591),(1854,16524007557193),(1865,1921998196476869644842),(1867,45429905),(1875,4434960975497281038),(1877,6202226479473166),(1882,1921636923615767436297),(1894,8530729333014641),(1900,6626779440683053),(1901,1737350825342747612205),(1902,14112771093652),(1904,63261316),(1905,458919543002286356446746),(1906,4087239075467788),(1909,16588423123601),(1913,1135567160955963372047497),(1917,4401504215877573157),(1924,8458432946422353),(1926,7262026296771153),(1949,7895344994361935),(1984,7614489052653700),(1994,1681830089650018995237),(1998,16868539734188),(2005,3393193098364350517),(2008,49364628),(2011,44911236),(2013,32927468181),(2014,50675348),(2025,25278359697),(2031,10878109904407),(2034,2021310365301481487),(2036,16789577950741),(2045,10280714513697293),(2050,32132910735),(2053,46487183),(2054,16524141238317),(2071,14321487269511),(2072,32122162831),(2073,1884599387694229639184),(2075,25273115269),(2078,41757838),(2097,13837355266710),(2106,7258857692535430),(2113,6274108120918548),(2182,1163698193148614210036870),(2205,4434362221341717518),(2207,32528492181),(2209,5911824375046506504),(2210,13218607067193),(2211,49888918),(2214,5588725115503012374),(2216,49102486),(2217,32541082797),(2218,32541088450),(2219,13237654558633497),(2220,147225),(2222,2182033468607962120),(2223,45426833),(2224,32126883466),(2225,64087730),(2226,16383207117454),(2227,27836912270),(2228,59088585),(2229,24202297252425),(2230,26078940292),(2232,32936921749),(2233,29180140186),(2235,8454714006200856),(2236,59085457),(2237,217929),(2238,48846474),(2239,48846479),(2240,9893142582298644),(2241,59088529),(2242,6837263969882756),(2243,28230899354),(2244,56972939),(2245,32273452232),(2246,2217759650044795243656),(2247,8458009330360841),(2248,7050088989888569),(2249,6838087798295684),(2250,1071499419523797518348),(2251,20218434833935),(2252,63530651),(2253,13219823707800),(2254,32939009701),(2256,211743),(2260,16520239473296),(2262,6733227120217765),(2263,32123213455),(2266,45174949),(2267,32932193938),(2269,6838707347852420),(2270,16448427742887),(2271,45173380),(2272,45173397),(2273,16523329624235),(2275,150285),(2276,28506688165),(2277,27432946341),(2279,30646815373),(2280,16108593436843),(2281,45176458),(2282,32928516747),(2283,32122162822),(2284,46485157),(2285,45173389),(2286,16860746438821),(2287,8530723414562987),(2288,99994),(2289,10351839440555529),(2290,5318192614606395432),(2292,61711514),(2295,32928516757),(2296,44911243),(2297,44124717),(2298,32931145362),(2299,32932193941),(2300,25009673893),(2302,32126883471),(2303,48846477),(2304,4829407945452687876),(2305,44124813),(2306,44124804),(2308,45176485),(2309,98999),(2310,3321064998818619016),(2311,32125832847),(2312,25012299431),(2313,25684436647),(2314,32931145365),(2315,16933632445590),(2317,13839362495620),(2319,28239541389),(2320,117436),(2322,30917873291),(2324,20493313791503),(2325,32126884011),(2326,48847019),(2327,25009673869),(2328,28238763659),(2330,32273452200),(2332,30914203273),(2334,97463),(2335,15903245291158),(2336,9859947972275208),(2338,28641167508),(2339,11687544483519044),(2340,164639),(2341,119527),(2342,219935),(2343,4902736579635454472),(2344,5588619561984085017),(2345,174879),(2346,64586427),(2347,174873),(2349,174921),(2350,14113572729489),(2351,19662509981206),(2352,13352152929414),(2353,95927),(2354,28637738137),(2356,32543984834),(2358,11759150178277958),(2359,32125833383),(2362,4261370867760654),(2363,6128983214411508249),(2365,19662509981209),(2366,1958964517782580133918),(2367,25012299413),(2368,32139221164),(2372,14252497773196),(2373,27836909713),(2375,32805857940),(2377,2198555448270330287631),(2378,11757088458445326),(2379,50675350),(2382,581344005420976949539385876),(2383,125115),(2384,64611023),(2385,215863),(2388,19662107328025),(2391,215881),(2394,25273377419),(2395,3897948511188619396),(2396,16731107873998),(2397,63804570),(2398,63292049),(2402,144145),(2404,59089097),(2405,63292105),(2406,98975),(2407,16524806027436),(2408,33213237442),(2410,22967089928777),(2411,25281785011),(2413,13837351070865),(2414,18767939905544),(2415,16452047937679),(2416,93855),(2417,5912916810046411332),(2418,16523329626795),(2419,6977933679333511),(2421,14663336687775),(2422,13352959290001),(2424,9857679023157780),(2425,12598387222673),(2428,64324798),(2429,16868681034434),(2431,32400817809),(2432,14961138229878832),(2434,6203864315089425),(2435,31994246302),(2436,93759),(2437,115413),(2439,14818675486108680),(2440,19662099985433),(2443,13357121610372),(2444,31049471626),(2445,850138279326084241416),(2446,4042479850026181135),(2448,16933231894203),(2449,8670227180917398),(2450,13351212358278),(2451,27690344069),(2453,14041896524423),(2454,14663336141446),(2456,41756302),(2457,28494080651),(2458,14175577119366),(2460,8142461598002838),(2461,8457054238828587),(2462,27563996305),(2463,1922161174067585028742),(2464,49888921),(2465,115401),(2466,24202299088921),(2467,16521182151340),(2468,32944015572),(2469,6837401410671753),(2471,8493269950734988),(2472,8460704181492890),(2473,14311932334661),(2474,12943195449397),(2475,13356850285700),(2477,14536653850295825),(2478,95892),(2479,28507736708),(2480,16452194219151),(2481,3681986010541005449),(2482,5911824443227778568),(2483,7568867561991580686),(2487,7402760035179140),(2491,2092913038017704470),(2492,171807),(2493,4434362221878586382),(2494,64583327),(2496,7047339143139972),(2497,16520913712812),(2498,122039),(2502,7189451021032068),(2506,15695473642125),(2508,7296516234747524),(2509,2183831177381321289),(2510,11757019470249489),(2511,16864778488452),(2515,27432946308),(2516,16662251282114),(2518,13354301989513),(2519,125121),(2521,10066997341336081),(2522,63282882),(2526,99003),(2527,1750109912836092433),(2528,14871644696217),(2529,31452124813),(2531,64345812),(2532,1071661547869930533913),(2534,7047339142091398),(2535,55153851),(2536,23376050819604),(2538,4434362222285438486),(2539,100027),(2541,55939717),(2542,7226632553438344),(2543,27025822361),(2547,63292109),(2548,14593802449042),(2549,2253679302109797833253),(2550,14320680120977),(2551,6627536426048138),(2552,25276262533),(2553,49364620),(2554,31452124805),(2555,64841362),(2557,28637733509),(2558,5588725115503012377),(2559,1737169478684107628063),(2560,29046938245),(2561,99999),(2562,1811173830294194124847),(2564,16587347292329),(2565,13838564274833),(2566,48849579),(2571,32808217284),(2576,2217651881828673725065),(2577,125101),(2578,64072345),(2579,27017947271),(2580,14868013200017),(2581,7895474917122637),(2583,7085277397200020),(2588,4331351331427159687),(2589,14664681468548),(2590,16524000712872),(2591,55909003),(2594,49371787),(2596,14663325914246),(2597,6556962034574356),(2599,21244223109),(2600,1579118542431619515449375),(2601,49109649),(2602,28628561029),(2604,8458292549212309),(2608,2217217242806245169680),(2611,2217904611242115932302),(2612,115390),(2613,4331880128472782480),(2614,4434362221341717521),(2615,7085277531416721),(2616,6129158860989295129),(2618,19661701529113),(2619,25949448337),(2620,62489275),(2621,16933634019990),(2622,16589617437316),(2623,32927468164),(2624,11759150042721806),(2626,13356848188548),(2627,60140180),(2629,10068163423646225),(2630,4041146151431333937),(2633,4903897732499644940),(2636,59081403),(2638,53310635),(2639,32529540757),(2640,10877042236038),(2642,30645766805),(2643,32273978024),(2645,63034024),(2646,28507738309),(2647,64611025),(2648,14595962014396),(2649,14594482461353),(2650,10877042234505),(2652,14252218067590),(2655,7894094072544799),(2656,8423313521318024),(2659,15834118977709),(2660,1043666891110413513750),(2661,7332463243241612),(2662,4187445528637821604),(2663,8459665574756913),(2664,8460291853853321),(2667,137993),(2668,15765805830854),(2669,14175577119369),(2670,6767926818668601),(2672,122067),(2673,32265828012),(2674,1425851497592925201),(2677,59078289),(2680,49096844),(2681,1996074709655453241476),(2682,16930809932958),(2683,3898617014261459077),(2684,7402756276291629),(2685,11971017158466116),(2686,2217218724401391112250),(2687,4330223564931235897),(2689,11497396838026),(2690,4439965969909390998),(2691,27564006042),(2694,7332185675997836),(2696,10103418794548232),(2699,182212840132694432024442494014478),(2701,1903479955075793977402),(2702,53311628),(2703,8493750047548044),(2704,4330222602856731200),(2705,33066151591),(2706,88715),(2710,23129574037),(2711,188199),(2716,63034056),(2717,4330717392616596032),(2719,3681987379683697216),(2721,16593527866546),(2722,8671258779164310),(2723,1043991538481925733910),(2724,513530793883064147939442201),(2728,2217074605982281133599),(2732,62489271),(2734,8248979203130522),(2735,1015689508846934176782),(2737,64342227),(2739,2510795640828675764753),(2741,4331669437108034190),(2742,16383072373901),(2745,7613731792040584),(2746,4902735617156455436),(2747,25144141969),(2748,10068167992557078),(2750,7188073526886969),(2752,19662099984910),(2754,3736205401867753608),(2755,55405747),(2756,3392911280600848516),(2757,4088064381053465),(2758,2093088959743933977),(2761,14172326470159),(2762,8457462799712784),(2763,5444222691562503697),(2764,5766898775895075376),(2765,19662509981198),(2768,45432465),(2769,24467505721),(2774,4830535838628321796),(2776,28639063705),(2777,581206992085676495831064109),(2778,25009405585),(2779,32932195507),(2781,14676151837156394),(2782,4041142845100285479),(2786,25143891615),(2787,4330644128124934174),(2788,27687461007),(2790,14044990873741),(2791,8178677567555720),(2792,16933230556303),(2793,14663326968977),(2795,32005277890),(2796,16592860716738),(2797,20081801185813),(2798,32805038221),(2800,1015996246272198065690),(2802,62495426),(2804,16937662909590)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32108,get4 s32108 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32108 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7c644d31ae86ea7d644c3995815aa5081d601c9f7912fc4be8409d06134a0dd12fd86e12f84c275047831e1878e1e095cd61be23a1319d3143ae26e86c85ea7b64d6778f9dd21799de1346dd967e884773468cda35990ea7fd447311c8476006a63161add2275185ea73358671799d114dfd37e7f1528f4a3a15a84885ea7a3528f619928e1799edd619e1b617b9e9960dd9be600581f1249d2933be48a33b8b85382ce0a780579f08f9ead342c17a3ea979d192d83660744bb3428649122c4ba12284a284044bb82184ba855585f06f8005616e1ae172a151615e4c68fe5853885a0fe1b49f7d613c7f6415584b8979ed27f2a14d611d1b281e584345ba37960fc21e9bea3f9476d1da7a685ca7a351db17391d960edcce1739d2160dc2520919e35603d80e74f8242733583314a8d3ea6645df1779e6d60ae0867a2a102334a1090cacbe28ca40ef0ca874900ec03a03b582778f85da77440930249ec1608c16ea8140af02b88c5607dcbe0939cf1606d81a72f82327334baf2eb8a85606c23a0919d6543fc2467514feb0e782f9192c1be8e744cf133849e85540037489d4674485ca1928ff23fa8f123f28001177c23a73945d317785d21739edd12dc4b674184ce84044b712e84b67504b032c084b61229d1135ad40e2b1998923bcce601788ee43f8d69605cee6604cd4212041d30748005245c94e245580f094823a7b557fb36c859e3cf55eb37095e9067c19e8e39ff5067c04e06755eb166a785377c36671348ff39988fd016ebb63778059521ce5606851f75218c3f2b191f5052cc3e528409300e814aa6b809149ecd0216b927944bc24a27e912d521d4862b0a8c1521d4a22b39485557ccfe9ca414b052a401534d5ea5345513557a3214ecd3b21d89511487d21e6ed57e715b81d5492d24a3f457e379d9b822ae9ba15f7caba52754df5388abe5375663598994207981f251c56634e296ea07b966150bd72650b973d5ecd6ea8b496e15e8cdbaa4e979f9188569548db12548998d5e5d4e253a88e253757936cb9b422389b5d5e2e4fa5b9571b0378bfa9578f765c6576f1639fa15d8de228378582864575315b9751451cae627891465d6575f67688e2675575376c88ce8e1571b9b28351472cec2472537f81585e67f8513f4df86224e847e344f87e15afe33a20056ab74aa1ee25ba1e95a9c1e607a997554dc61e54d4e0b74a822e7ab446336b809634785e6118aa5e382565f15b857215e9fa28ed9d9522dc8b678e56532d28a12a1c8bd10b1e7360b1a5a9593c542af0564b2648d91591cdd68a98d7eae756433bf93a158fcefe518563b3bf94ed58ccefe56b55033bf99cd0d0c34207c94ab5408f91500cc5a5af4cd75009811311cc4652a4a8329d8a811e3c8921e348f333588f1398c27a398562f0b6910d10de6165d440430108435242cc0a2424e173868e1638780da332562b2539ced589cad6ab356034aaa8dd239cbfe2394a4f2a68a4d2e9dd56597823a2e955eb1df8796535537b1909379383e4362704a4329085ee38355034269501561eb2659e81ee5cd55370798d5154ccec2aa255032739501460d18239b90b954bc8260015527197800541ec8d62369079548c542638551788fa19217a9ec1263c98e04e446721295150cdc3361198749547e6f296a5517988877a3e555131de99a9542c7e693f55070799e6d2bfc0da2bf8a75540ca8e94a490b0bc890953eca7a0364b632f78a8e2d854d35a8877a53c54c32389fe952fd81a5a354bb9319aa1526c542181abc148eceea20f9239516c9ce2a49dc5510dfc61789fe150bc8e25c4539b4e68eed500d40260353df4f79a522139935500c62219094113e8caa23e853ef062853d4fad0ce28253e7158800e11153df211884264953db3b98dd696853d37aba52685a53cf80c88a280153bb6b49af62769ae54ecd56e1d5958942cc8da42c539b38780d94a6ccb64a645b716d80054dec61e59d530f9d4821d4bfe4c60cb52cbade99a94a6ccbe38a523b07c963d41de5ba0954f273c99075480cc16049a9e5425ca9a2af9b7d3d6cb3231f4983a338b35097cdfa001411b2b58bfa03781ea097811917ec1ea2498aa689d425f38c8ad624985fa42590a29578f5a2608e46097517b5468542add8f893e8c1f23e8513f30d8a5541eca860365007ae287fd3fdc5ba1a1441f3fd971a41e9b36107a77a6b8441f3fd971a41e9b361079baa40182220b69bae3be9bb1401dbb23fd971a41e9b3665981e69059a7693a9a0d3fdd0069669b352facbea8a8476b2a98769107d3f65c68ff66cda77a6b89bb29059a765749a0d0ecc3b2221a6fa1078eed401d07a5c690064fd9ba941ecff66ea90073c09bb13fddbb24019bae3fd8c1257a50073bf9bb13fdd9663fd8f026ea4ff7215a57a08881e68ae80de9659b713eac17a1fd4eab73d87d929ac0c22ee8c5229a96a528bcb4228b8c81282ddb2171900525fc06a902478f0b987861de877654142e71e195761e399ed) (ReplayFast.packedGroup 6 0x17ca5e05e404f82d805e7aba1ea01384168e3ab59071c24e08c9ed5061dc7e724858e7064153130818500ec49e00ea131017e1ea27ea1ed000c05e0548002133850e07144cf017800201a8cee133a37d143c50a23144cf3b98eba3ac8d0237593da118dd9a36f92f1071c05e25f8001061e1f638ca1f1000c1520178002118803a130818608a84ce2248a0e19481c5133c18608a800205484621308cee0178a0e4ae85da00181c636f93d9061c002054805e133850e14d81de2838ee69668bb2191818640493d9143c1521338002118803a33b805e90187ca5e0887a19144cf000815211884c200e8cee0178a0e4df8d663c3824625d9d221939d41118e13285aa1f674aa1f21278e3211844c338f8e4689b41c700e854e071403b12784cd000ccee054805e0008d6aa554003017815233b8002130803a08a98265f4850e925a31a2f1826e2bc80da4f393da00186531948e3e86d857a78f44c3121a95500ec00208a8cee054a13287d8b0274a84c2780a956121a3c63f08f3200e894e8c58d2a3b944c30008cee054805e90185c24b3848623f84c287b826e2319825000c0020178e7a1438152231464712885da08493da00140033c4805e39e850e1218cee0548d023b9a4963ac8d1e0008e3e766a15a86d9e3e88f8f0e36a85ca053857a2288645000d37e35982467489d3215e88a20004bc73b98bc62ec8a7626d93da3da4d1f84ca16a87d8b0274a88fe347a3c636b84c27668fc687b8dd24328e122cd4f130178e7a1438152231805e170807633b8152609815a3b98afe0758bb22f18a3226daa713c3d0fe78f4e7b33ba95538ecd0234444cf1339d1135ac50e2314d1390190dd193c14e15e8d11153c6560008ff23c4864e856a1b689b85ca153464f193931d194c5da1948ff23c4931a15e9321192c64a74a9e02092a1ed359de3e7749de21189cbd23fc8fe84c4cef0178d023728dea49d8ee5176cb02359857a17641c7780912a774415301785ae4138a0e017c152290805d025d28a0718095176e122176a1b5290d28a268c1be02548cb6c98a8e6d2421737a80974b98005017c152017928a28c8a76af2405f05482164a2a59a017815aa2782124f681d5017cee63ae8eb20548216232928a02584a241e899e177805e14a81dea1fa2a6154405f1288486148805d267d1de5034217232a9c2054928a609815a3bb8ee62f1899e3748df290faada4a583fa085499f2328ee62f1a70a3bb81524a298260568096267852a14b985629082162688c4e779812e1ed49a314b89a214a4a430fe89a30f483661ed499f2328ee63aea70a05480968c5899e148812e80ca056496a005267c15202584868159fc67f8a0067398e3e11848ff85aa1f61189d29232cde6054983a4a2405f26888fe01784c235a4553075a656ae692bea24807a0188cee14b44c338e8e4a87d4153025815219d866e6064433035a7e64734153025981e19681520a9c166001415346085ba1a2815205684c22898a329668fb1054c15228c80961218a41054d18216e8096121987e290405f4a3899e854a0fe86ba26a7b5a25a88d8d1e36ba32e0278152232805e3398fba10c8fce4308f0e1ae855239e82a688587c61ab58973908e3a89b588328c987f910987d290e0567f19fe2290a04d61fcdfe36d89814dfd47e5338f025314aff2478a3601ea87e07540970258afe4df587771f9c9215c9c392bfcafe5e1e59a42c988d4dfd37e5e0d77e5e08efa5e14d7b8409e3a160a1b1290cdae38e8a4279b416743c9d95025c496025a95504ec1ae930a6ad025cafe3798dca37a82da61d928a025848aae6a656018a2da04e8c7635e816695d587739a84952bfcafe5f4981e2bfa956122585702a982712892b92bfd81e6098a0a6158afe62353b74ed8005615cde660ecdca37a8ddaae6abad4edd08a18193b5609d81e1228e6629d988d2c0e13285a85e687d448b122a13266fa1f1025c0962c0a131607d182606d37e4ae53db37d93d95f4d7d26068efe3c197f1606d7ee3c097f5384ca3e38453d361d8ee5174cd3291a44c717493d112dc4b682d9d2a131a1f1324dd2a7aba1da87aa1f23b48c91603d83a74a5267603926674a5803615a41d43ed0fa7394d9734c8d9548bcebe42f4e0b6068e0944ad82644a9cbe48b9e3d5e7c23279b552b0379ce5476d1da74152675e7a1ed177c5de8014f0b25c8f0a54a4d1b3468ed280c525317b9801476c41674e50fb765822e79b45d7175a3ca49444a347690f9127d266128849e75040972c0981e82d403b02580395f5dce6765824a813448f7e89fc6123a031110c44210f8ca69fa57d35f597d23be97d961ee89e1125877350a44a156522334fa4de11e801a931a2c135acd6a65b51df5048efa50244a72b591dd124c492488a141124d87612484a68375877741848e74c5867278a05d25ddd226199d4525ac96a897897674e496b25a896e75054435109e6d125dfa27f18496814587370e9c261789c8961bc4d283286be)) (q (ReplayFast.packedGroup 6 0x15484a234e8cb637e8b2a4398ede6a491ee90b83fa05a80ba089455336c85a2158a3aa3b7448f02b92ba0008db23898a5a29984a21238eea3ac92c614acdf6118a2a5123c0ae4ae84a20008db24b180ae0008db237d848e124ccc6118448f00080ae4ae88c212844776ef9bde11d9b9d040d28a37e80060618f3d03ed37e03e8efaaca40fb51e8efe53240938769d320249e2102bc0fa02b87ca22c81021a185ae1238055040c0ae1f2a77aa0688b2905a59a03e80021968006124852a2bf810214c916221d887227d8ede154987290f83be1e445532679476814a04e7f19fa28128ad2154487728c88732c090c5040c52a12480ae19680061f2a77aa0680023b888b2905a59a03e8d2694092168c5a2ce3b7815aa508a724ab8102284976a1e4eb6e7f8a6aa157d13215099d1154ce4223b452b12480ae19680069dea81a059449328380ae196904d03ec00202b80fa198866e36c87ca3cb88b214a826a09f8492510978114ac0ae00080fa19885270018db23cb816503ec66219ba36902bc0ae03e800236c8dfa2bc80064b98dfa8da444b07092890afc52a1498d26a6840af03e800236c8dfa2bc80064b980ae96682be03e800236c8af237c8dfa283833a0878a6e13042bf03e8dfa001800236c8af24b980ae0af404f0139e0103ec0ae000844a46b894a03ea59a905832e154848a5e093c65fd97ee5fa96222fb9001154c0ae03ea59a1128d0290199a261e8339112c48603e8892000a59a9dea416112855e60c852e0778b4a5e8928a458a87e2358551157c00202b80fa966879236c8d268c588c6077920635f444b00080ae03ea59a1e48d026688a0e0ce821e9d4844748181de231433b128809e26740fb02b800203e91ae2528e3a12287ca5e097f621e887221d96225f2832e0ce81da93a97a90cec4a20588299071c4a205881c503ec0fa00080ae0af852a0778b4a14b8486224a59a9de8ede5e88cfa4a281a245888d50afca0e231850a0a840fb02b800236c8d268c5a50238a812aa05a59a1f2a4163b88d6a14981de2d2a8f631080fa0ce82beae840af000844a22e80ae1f28a3226b8db221ea5be111848a2bc8a09111cd0237e8af211184a201a803a5e040af22e844a00089ae2248db264680ae12287ca5e08872128855e235c56e23540af00080ae3b887c9230e2a62d4984d02bc0021128b362988e266468b3a22e8d0290199a206884a22679012382a2a601a80ae26aabd122ec44a0008db222e8a3228588c2266928a2bccdfa3cb499b0778b4a142a59a1f2984e96f85de128899d230c8ba00089ae14d852a01a8af122ec44a00089ae2cd8b3a6468a5a22e81de30188c214b899a2d287ca47b984e2df83be4a248c31428cd122ecb362968e262ce8db222e853614a887a3b8887601a89aa041812e34093e2332a2da95d444b00089ae36c844a2b98a3238a8d3692a88c22f1848a282a2c2a22855d2f1c8c20008db21128ae638a8ca233348c30008db21128ae638a8d3692a8a3223181de2d288c25e8928a21e850a0a3a64e2bccdfa8df444b00089ae36c844a0628e2a2caa81634e8d3692a8af233b848a2f1800226b844a2ca818aa058db238a8d3a34d8af233b848a5e0a4aa128a2c205d9d2d33bc00226b844a2ca818aa058db238a8d3a34d8af23288d112bce416966812a543852e28381de2d28c0690b828eae8814633c444b00089ae2998af233b844a12287ca5e0887212881628b0801a231828e37783dd112c00226b8cee2998d0266884a2112978133bca663898cee14b852a0a081de230928a2d288725e84cef34099a206884a2404a2a6481a96526bcdb2349a46a8c58e2a26b8a662bca2ce9de8cd214985de077899e2d297a21284cd36688a0e1288e0a2674ccf28c90dd2f1c26e8fe8a092c0ccfa9d742c30b086a1297c4fe05944c33da8a3a06841c725281c61304477238847527ee26674f897289648d7235a052391a005252c94a3928e4287c494b87b8e4689948ff78697e1236dd221609d05144c48a3408449105e102105a25d071c04e195984a3fc8fa6105a08684085127a2409f02781c623f48d78149e6e80185d67f1444b122803a01a8449130de0277484c278e447778ca14e83e8476897464f2838295176c8d623694f9163d9120edaab9027c64e759402b371a45a061a79d000c00200aa8f28bf800236e802aa3c855e41e93d900ae9c2000802a16884cd00ac00236e802a027816e8e98ee63ac8eba4f68df6118409f00a858e000894a121907a36e8ee64f68eb23aea5a2001a2aa33a8cfa176809e714494b00a858ea55848a5f4409f0278eca252497733aabad00ac02a00048ff7ab823687b402b6238dea00aa3a5194cdbaaeb458f0008dba167a9c28e88eed133cdba3cf409f71481523338cfa25284ce163a13287d9eae0279251163c58e60a45db8ff8dba176464f780824278d46470909e6d176cdfe33ea53d153c01a9e6450f5e7a005133de027748cd275944c31449d65127e79e) (ReplayFast.packedGroup 6 0x1358db234f8e2a610976235e8ed20238ae68b39bf28c788da72f408f011865e0a94047011808e078d192623411f2328ab62a49b1d011c08e0008e5604784f20a740433e9904a4768416010a0fa01188f1047c08e39480020479832078800661092e5078e4c60008d3e4648c722d481be5e89289047c0020238e56047416b7b685ce86c411f137864d023c08e41e80023b993da9c28d4204781534ae8482131801a8e9411f000808e41e93da9c2a8f2966a45a13188c613d809a05496760cb99925749931023cdb20008d3e0478e2a025808e058984237d852a9688b523ba984e5e88a5a931829602c8fd1025ccae124408f0238db20008d3e38a816a025a59d05acdb234084de283ab0a37f408f00081be05a404f49f8d3e1218fd260c808e02ca316253804d05ad28a137828d047c00234f8db21f2a41638a8ee23f4802223181de481a75233e89d5013cfae603403b158a64900ac00213688c5000c0020138e1e00a803a047a66a056800a31d403b000804e3948e5a00e848a00a81620478e1e3958e2e128816a4eb977e5de8aae87b9ed6899a0fe11fa1520788cda1758f0260d416b000804e396802a058803a0478e5214b80620ed81030019876379a6dd00eca0e00ac0020138e5a00e802902bca9a2b19b4900ec04e340803a01a8dea113403b047804e0008e5642e8e1e3948e5a36c864a00e810214b928a02b983e8d78de296840af000804e04793ae38793be4f08e563948e5a36c80ae91590063cb93b69ff937502bce2e15b8dee81980ad040c0020138e5a395864a04790ba3878db2340a5a2254816a60f821e21e8102085416b34080020138e5a394803a395864a0478db205a93ae12885a24f9416b000804e3958e5a192811e05a8dea085a412128421750293fa3c0941105ac0020138e52396853639590ba23d81dd047c0020138e5a047816a9018162085416b0138002396816a00ad28a0ed802a001416b05a811e25f416b05a80020138162047a40639689a1047c0020138e5a04781622688a0e047c0020138e1e3948e5a04783fa14b928a03da3fa05b8bea08943fb05a810e8df83b737a804d05ac0020138e5639682a1047c04e0008e5642e8e1a3878e5a36c829603d810e047928a3768de637aa4d205e8b52163411f000804e3968e560a5810e77040af87b9ed68999fca854404f02b804e047816aa5584965f4416b16b8681047c04e02ba95614497d1013c0ae013816a16e811e09a8689047c0ae013816a16e811e09f8689047c002013816a57a83fa27d8a360ed804e05a83fa0008d2604792150fec00216e82a50cec2861a2416b013848602b800205a833a0fe868a15b85ae37e8e620af8516813a0527f18e4234643fb013865e001833a8058a5e013865e0ce827205a904e14c433b01380ae0ce868a16794424ae433b013800236c865e001833a49e92c6059433b0a48002013833a71297f90cec16a013828a000865e0ce818a27d8a2a0edde6e8149fe27f19ce681285e2411433b013865e2b9804e00082a791090c505ac04e02b80021478d26485816a29982a60afd7d603e42a7013816a805850619782a505ac04e0008d26485851e02b816a071d0fa03e416b349865e940811f8b3a315041c266a6d404f01380ae4ae8162040dfc680185ca7f8409f8138646801406f6daaaa25bd404f02b8002013806e040928a0418e2634d983e0274107040928a000806e01381068fea35e05b80ae0008db203e852a1928eb29bea969041c06e01380ae027c09e03e410301b804e0008db20408e2a349894a0418dfa413410766881069f9821d041c09e128940d040cd0201b80020408dfa27884c1040c0023898d0201b804e02b8db266881a210e80fa0ce852a1928cc602aa90901bc04e02b800236c806e4a281022cd991a2ce8e2629680fa382811e0418ede33e8e3606897a2314852a33183b501bc04e02b800236c8d0201b81a2285816a036a5a23ba85524ae80fa128908a0879c920fe8c5105ac0023b780ae36c8e262998e363cf982501bc04e02b800237e85a26469825013c00236c816a123928a040806e37d804e0368e2a9688d263ba894a14b812a22e9ca6342406f0008db212381024a2800691581869c1404f0008e26123928a36c81020af816a02b92ba15b852a2d48eb24818eea0138a6e613404f08a84860a5812a01b852201381c6252984a11d8f02487448f05a80ae4ae800236c848e0368e2a3498d3a25287920628ede8f782a203da67d1e4cdfa168879222e812a26e89c2301915922ede126e59bb62a39bc91e4d85a87b448f340816a02b92ba0008e261238a6e1e48dfa130479300080ae4ae816a389848e29b81fa0808d0236c81a210e852a2d48cc600c85630e78c51123c5da0a584a204399a21689256451a45505ac00236c848e38a8d2605a8102a10852d05ac00236c848e38a8d363ba8cb602b92ba15484a205a818a2858ede6a4a37e47b83fa993416b0008db21238e2a02b92ba34d8eea))) (q (q (ReplayFast.packedGroup 6 0x1862e12384920c0848a0cba47a20f8cde1de879668f449320e800618b882a20196da10c832e9c296761a2a4561509fd5123da025c39ad6119c396119448b0c0885248c447b11e970d120d6e26cb9b1e6c899d60c08e92353878a0b48c26978a2b2a45447b6809b8e2db9ad511dcc8a321839a8b944471898e0648d443b4178f1e2e88ed510cc7620c18842337441707b8add0a9d08e0a940ef8c280ed0edc50a4408749075c1d69b7815a2f0a0790afe37e2e342a70e682a600889dd0a9c39a277854e00280aa611429f2aca49d040c1025c94277676878a6d0426f6d4878a67742170859355078c1e25724227a6ea289085d41e1e2948107ed6fa1e29685078db6a1e299e9071dfd280b87027e6416b52082223a4941d054ceae92841035cd942e92340cb2ffa8e102fda1a681a73a68940b3090824e72b409f0929d5d025c8568ae40475209b2e2af9b4100ecac251b402b33a90c6349aad64854003000804600a803a09c84ea027867e013cdea1a3403b00e918200a403b000804600e809e013804600aa01600080969c2a00a02c80061a2826a05940b319785ba0af409f9058097000804602f8095013c0028ec802b000802a011803b81882a500ac002011802a13780be00e804e4a280ca458404f02ca2fd00ec04e09d8f166008a764f6402b000804600a803a040809e02f928a99a8de637aab9a9da410300e802a0118a42027cdea3c5403b000804602f809e00ea942032e5c2025403b000804602f803a01080979079815010cebea91403b0008042011809e00a80be14ea41a34ca70a36c8e2a48a8a6e0258039010c046027826e08a816200a848600080be22488c613d879e077894a1208b5a35181ba4b980423fc865682d96aa2e5a1e902cd8226008601027c04600a928a8bf80023c580be37da4c66009366194402b283802a37a904d00ac09e000804602f802a03e864a80280b1027c00201180be02780b33b9a70a604409f00a8002340804636c8d3e8028e2a9078a6e0258cca07e8b52130843a15880cd024c96a27e404f09984de4a24047000804e01184ea13282a5011c0020138046123a471011c0920a7809237a804e00084de01198424a280620404093000809241e809e4f68ee69c28d42054409f024804e00084f213784fa3b9aab2350a999024c04e00084f213784fa02c804634f9832905a4c697080fa4ae8092058816a0278006422920a7aba16a3b481e615096dd027c06236c809603e8dfa14a8b5205780328b68562311809d024c4fa13784f260ca41610c80f9013c04e46080920138dca37a8de6376804600080caae6a65611e8d3eaeb40cb024848a01340930139182011804e37a8de6024ab9a62380460138de637a8092995ab9a0008d3e394a4d2283848214e8eb6a9140930139182013829e382804602484860138dea0018e2e0008e52395984276c82161368f6a05a89ba324a80a181a6a651a40930139786013800234f8e561768446934404f0118002013809243e8ff6011804e00085d202490fa03284160ed409308980f9013c046000809201385ba1a281c641ea4163b98d423ac84828aaa655071c5ba1a28db234f8e2a905887621c98663f4404f0248046032804e17780f9032c162011907a13181e2267404f0248162011800236c8d3e38aa4161f287463f4802201380ca9958a3261940cb17084768a9404f36c8d3e3b88e2a33aa31613884f648aa2ce26492c237f926615b899e013a809024c046071800202484d619685260018002905a77a4f48165024c046382899e03ea77a024907a13193da9164093000804638280fa905a77a12487461f2899e36c8d3e38a8ee23f4924a0028022032928a34084da9d48b524818bd2088816a8df8dfa024a6be25289baa02a6a652440932a28e0a03ea4169de848615b8dfa2cea4222538c168b18e8e0248ed2532943aac5937105ac16a87c449334c84e2120928a006a2f9123cd3e0a9448b000848a11e8d3e0a7448b37a800a0069dc28e99289040cdea040447748181de14e44331439d95105ce0a90184b50fec14a531429f41e988d078d2664f69881023ca322ce40470788046396808e0a185da6234047000804602381e216e8682089c2260a941e30a781e20fe429f0fe80460008d3e395a4720a743fb01180020a98046023a4060008d3e91c91ae12d83b708997d1023c08e01180020a9d22e3b9408f011800234f808e3968e5691c8295023c002011808e08982a69378ebe1cc8ee90a9c0021a085ae1328df636584be5f44227905a4dd023c0020118db20238d3e38aa472ac2408f488928a34081a234f847a002ab11011c002121804613b84e613a867619b808e0a181620a992ba61a90ea5458ed20ed83fa27d8a363c282250fec04602382860a9867619b85da197a9c23bb81b2069a70661191cd0edd89638ca269089c22689842a7011808e19781c20a942277b485ea86a408f011866e02384323bb408f011865e001867600084ea13984ee) (ReplayFast.packedGroup 6 0x9ddb5a42a99e9096c63606381ea273825a3678f46309989d09bc18e5a196f65be96ee2b28bfe0b48e9269a9dca27397b104fd9da5b99b4210782766ab8bfe0b483965748b8a9849a55040c0be20e800620a80e24fd8c1295e8af6965810256e955a4d595ce56d95be570818e2f88abe2388329040c10251a946e51c938a088816a520830204f892d040c102131818e09b82e26d484926cb42e30c0878aaa490aa0b89b4509bc1025ba96e25be96ee5e28a9a2fe8329040d6e66d09b1a1da9b3102fe61603880be040826e3048342101a2f28c18c8a14f8a8a38084163bf960a578844657f441758595de58182c657e44074db82a73bf937109bcc1295e8af696582224d6915e4d2935e4d893723a4a73604cce02623410302f813220e800620a80e24fd8c120408342063826e0a983961018aca3bf97b655344075778abe5ed95490d0d5f23bf95ed040c83a001862e20a80e24fd8c122018c0e8b48c7e0408a8a09b82a621284c257f8efe57e42a758c95b109bd63a53c413302f883a001882a03893f630488062bda59618b810206381320a9826e2af834257d896656943432af818e2f788e20d0884a0e584c25ed95410d0d5b2568832b3a4a32909bd59a212826d0a9d566292955504cd4f253994ea53797965358e920ca410357c956253895e6567877e43840bf02f82a620180e220a883a001834212293f60408132101a30614f8e02105842e18c8efe1199b0910bc47a6c184e66f044170c090aa2db842e6b64407136822104cc48a4fd840693d8f9242681328c1853e38084163bf9a0696a9a25105c47a96a9a2104cc41650d41030d080e24fd81025cf8efe5ce410303893f620e80060d0880620a848a12382d22f98c1253481328c18c8aa34853e2a2883e380810240a8f7242488a60d286322e7a4da5cc4103317902235c80ca040413304c93a1123d6a23bf969d122d3f6107848a18c84f90d0c82a03893f695e8af6088848e13c8342136c42e136434350a942250683960d093f113ccb3e4e993964e393823a480ca31989269cd90a62398e029c293850a9c0be20e800620a80e24fd88068bca59608882a6105c63208882a604c8efe50e846651941333bf93a502fc83a001882a03888069a1862e4fd8c1202f84fa06381320c0841610184f26c18efe6c24417212a4f63e4a3423d490260989512229440754099d104cd4d213d850e101851102fc62e2bd813206384160c080be1de846613c9ace0b89af113cc69e42a9ad902fc4f2212a4f63e4a342426902602f879622944f367499c21da99b9105caf604c94d213c840642597065b4841610c96b5101c69e5c490aa032830642d96ae40e840691e44f35a896965a4968a52f8bfe31780de98d413308a841e14784f211982d26b181326b744f313c9a19147d7165b396fe10c96b29c2966a3809235145cbe693b45133bf973d143cefe5a844fb107848a13e850e1198efe6bb450f3bf9a1913ecefe5c944f75c3973a1a7969d105c0de2bd972a1dea4c65b484f659b8846105413f3b1813d13dc69e187966d13cd9f25a39426558876a68244c7131941d13bcca29a44217085999d13ac84a51142c72388bde24982c5111c8e23178445139d51e93d44e39158eed137ceae04f44db4e38b6e51444cb67a9b5a0b495c9131d55a5a199d612499dd130c1ea9ad8f46063aae9125cbfa3c9a28510bcbfa10b41970658f8d124c0de24981ea2938b626ad448f51593922db9425122da165c88b6e6ba44832569b51111c92644e442f31782d2238a30210b443b2e7974d103d71a3d382630378261101c83e22940e330480e1085e492acc41fb2498bf631a830e3ab840e9b340e323a883603881fa423882a466944e51ca7ce51faa72423946a5208d560859356101938a0c092424fe440797087b681041fb03881fa4dc8efe379936d07ec0e211d882a985822207ea616088882a3bf8de60a9d46250d8b6e4e841fb51993a62db9439038d08e07e82a656d95ce1018e2e355843a536919a56f81ea20a883aa9c959655680e293a957a54f821e45b85427a8443b42381fa0a995b657384063558e2e970953e189883aa9c82261ed868a87844070a981fa37995c90a9c2a642381fa466882a190880611d8efe57895b257f94f20e5884a07a85fa3548ebead142a720e800618b919a20a81fa201847637995fa53b95ae55c81ea0e5884a4748d5109bd5d6566951241841fb12282a611d882a466a6161018ad60378bfa07e811a6ac826e598873907ecbfa5be96ea07e96865bb8d563a482d210e44074239b222f984810a9c2a612284063bf919a20aa616111811a6f19afe2db9a25111d7361119679101c2a6122908e3bf971220a9ada681a6162db9b910a9c2a6122864238b8406037916673744073218bb60e6840620f84020768c023228ae22a28642423880654488a640c8f5209681820f3976a9998219122d08e11d8de61229b2a5bd919a6d3876a6da448b3798476423880620a883a)) (q (ReplayFast.packedGroup 6 0xc8a67234b8ec22f48946338855605d8a024fa45573388cba379a3760d98c1243397d114accba0bba8768b69db908cc52a08c8242789452b7b1824e758438f37e82f20c88c0a2d2a672a1d41773028b4a0c8953205e8ec232ea6722f48c527c0894605d97550bcc3223028b4a005838e0bc8ec22f48d3a4f642f30bc8b823a780168a9838f00185562428c0aa008322005aba614a87a61e8838e23d86925d445570bc8eda2e0450f1439ef914edd8e765858a761452b3028529059d0f25dc816514ac2f2a7b43bb0ee855620045270b4839641b86e69e442b718e82b50dec37a47d948e5f794c5119df5611986e21ad9f11144c1e698e450b8768ed287c448332280a79a18b31015cdea20c805690590be20ca956029848223140571218055120c5ae12a8055117cfde117437b30f8379084c2124c34437a88ab010dec4826e58abe6ed436f47f999d0d8ca06220a7a10d4c5fa93241df95481560fc41cb46ea4fe1c741bf66a969a219990502ee4ae0d4405701580b9055d92e51781e65b540bb23180a70559d2e20b8dd6a3b81ca077a8462dc8ea2029883e4818dfa9fd84361ea809a1e78c4a0b2866206f82daad0a77a1d497a2171850a0a382a207680ba32e8362766a5390d8cb0646891c693a91a502ee2da96880ba59441cb0559d2e312a8ee06f866220ba77aa119f765e885c5055e59a37a882ea22a77a375856a37d87ca22c883e37ea41607287521ee929255fa5ae05592060d8836e0de832e5ae958a4ac9a7a64783960c093daa64a7526a2437b1a6837a14495d26f88562663451337d97425c791f259c8aca4f68626873a7522cd437b37d94c64e79186527940a0e5830e4f6a9929d494ad0dbc36e0cb8efa564837a5b09a829df99250dbc69a0db9fbe0009ffe7f687d20de85120fa974a1899679144cf8e8d0a54643687221c68b92172963665c437b4dc94a653393a617a94110dbc36e574852614a925e9fe436f57485110d8cdf63ca83626c3945e6b992d264b93da2b286269d48b3680443630d896de51995b22fc85390d8cbee0d88efa64c9aea400851d072cdea07243635188efa51941cb072882ea22a77a1e8a5ae30487aa1f28dfa9d790bea5588b2375856aac485ce16883d2174836268d99064b2a91a40f43631e883620cb8efa66c43631ea863e0d897ae5878bee18543631ea87a222c863e3138c4a0e2a8fe20f875243383620dba96a191837a4a884e68b646473ab8efa6428d165a7463f50d8efa50e45d31eaa75ea3f87a296ba6a9168cdd637d83be0b7836a0bb835e8f08ea632d8b523a093da00c85a22f445cf1f288b21ea87a242fa77a173941a5e398ee9829995173c82ea22a77a375856a07287aa9d7a8fe1f288b2a5587a242f8dfa96b8c1218f97c6692992e174800211585cd072c82e07282ea0f7463f3a3ab12a3f81829aa836a0d982ee8b890ce5f08a465ef91be77297b9185d776500979917ec2ee9ed85f90adcb0a0ad45fba13a2d917acc5a17a437b5a899b268f9a1a689837a64345eb2b090f5154c48615445db2ae9b99174c5d2502863e66245d724d893e2cc41fb07a81f9174c61618694c5173df2a81f45a32508e29163dcea5eb9a3e3579a05158c6267ff4553358a9f914ed9366bb9002694452bae39725149d4ee3be94f1148e2d635d91e5147d6da3be96dd144d3a63be93a1143c6ee7ba44fb07b9eb913dc0da42e93ca41e44f33be99ed139c9422f48ee22a1403b2b68039138d7cea909b29136eb8a04044d331794050b1ca8e0b144cb2a684c1131c4861e044af25b912d0d0c1c20d044a71769569124c5da2f244472a38445054c772054448f554a9b9089eb46089448b23f88b9120c22a129447b2d58561119c6de134442f0119fa5105ca36557440f0118edd101cc5a51643439f689050cac4ae39742e377d871109dceda3768dca19e426f45b888e13842632ab9b31096d58e079aa2d063c5427f7416b5d6a6a104fc1f217d410391588be2f38ee5038c4e27f9406f01b832d011c83601140bf2eaa3120e1404798580be20e800620a80e204093f6304804656e955a53695ce57295c23a4813e4d5a2f28c1853e56d97fe56f413f304818e2b29dca56da2d209695bd011d3f6011813e098830209b827605a94826d79b2e6daa3060b4848105ac30209b827631a82e205aa3063228a8a0ca9b466c89ab649099450cac78a2ff830231a82d23a480ca42990ae0d5a2f60ca88e2355a5c6255432ba289b1d05ac78a51a822205a8aba3558c5e0b48f7a2e68c290b8c78a304947e6d684ca6caa3063a489566d38ec624b427750799d667899ea8c18aba14f99de380844509be2f2507822242a9481098d38a5a196f65be96ee8bca3063a496e25ba8d5624b413f4fd9b3e51b96e66aba2f28c183026c69b32490993d011d3f608a813e063826e9a1826267b9b5e6cb80466da82d2238863610342630c0818e09d86360b8878aaa4974e96282610b8caca67599e25d79dca3b3886d) (ReplayFast.packedGroup 6 0x90f8d26193c19a14c8681072e53e072464ba9d9b266d28aa26d8450f143864a1ba9195192e0461c09f9d143c50e7c146471e1878e5f646171859c7a72886d67264617185866672146171ae86ee72743fb1fe83fa18945d32e382e206686f21bba27e18585d27c3463f18f9e2e1b59e1518fc6ba1bb9e1d18ec01646ca28d0fec6f21b683f9189c8ae1e6461789f86aa7cd9f4200486ee8df9f0917ec5fa86886ba86345fb1bb86d685f45eb7c285d315e9d71166c0568fc44f725c8329130d2629b7448316f98628df43fb49ca1c9066c19a1ca414b120814a0fe8a9a2ab9bb50fec3fa120e8561208aaa2ac949d120e8565258ada6e8414b6f2814a2b19ba5119cc862eb84810b8c2e29f5a0c1118c01636983aea2442bbad08005099d8060e6831a2d28c0a49382ee0ae83ce0dd883a0998e95116dc3a5d944571de880a13a438720280010d1c46661b42af0ab9a360d199ea01584565a7838650d9a3e0118c12321a6169a18c8aa4c957268b9a021da9a222b880be99d9a16a5894c10d1c4560d1969d115c0160e182ae68d80463d799ea30480da0ada5c20b2840aad187b6221a0324a999cea25880e80087ce001859a7f743870e19a3d10fc302ac084363e388a2987434700582ae68d8c1255c83020d1883e68f838650d843e0379a02303a2d24238c7e6889a162a281ea13089ce001a6f63b893d910fc2ae68d8c1255c883e8ae81e664243870ab9a368bc88ea985a30614f9a026859a2e6888e020b1434700582ae68da5f210342b70119f610abc2b60ab834650da77a014969e0158006642a67618281e631e8686905843d0d1c02e0abc2ae966969e0e1805600199ce55c990a99da8ea2188f8e20d8f763fea45a0d18c4e0e78ede33e84560f7a38205944570058386673a8ea8d090da2fc81b20709a160688c5a41990f66888a8a23e43470c08bf20f5a67a0f4a3d228382ca37f9f9241b834633a8cfe33e87527fc9fea7fe82aa32542af0aba59a5a742af55ca41650d8386673832e5468f8e3dd82ae5ea843f02699ce0cb951a3e48fde217805620da5ae23185fe642a45a99d81e67f7845a7f643879de82b767a8f0268f41bf8af8005065c942080a5cd00bc05620d81961e881be81b87aa10f905a00581320b680560019db6070802d06fc2da015a6ba0e980d6206a8b22074197005883604ca06e12681960058c16049a56d065c01601582da9d7a78e33ea73e9688ea637fa51695c8ee504cc3a295a40c73049a3a0319a360b699e6014969a37a989253f80066729a1e0e5884a203819667f892604c8c1ea7a8ee69798e02641908218481f217d8fda3f8901642787e104cc01630499fe53f9a1e0bb9a2a3799a1204c82c5065cc120319a362c88342460a69d031c0163049a3a3bf99e606599fe015883638b849a9a3801601492aa66a8126305805600182b6070881a99e866ea8e8c4a0e897a603199060e1908206faae611588b284941970658c1268e8d562538e2e015800620d8c12a9ca77a420a45a070a06e86c9df28df859682941970058e2e3049a3a3bf99e6015883600be75e1269f39005c01600ba7ae4b692a20658056001883610ec812000419700ba7ae32e8cc632b8cc20059d9a4ce8e164e6a806473402f00b8017985801500bccc2331802e32e8cae76681961188056001a77a9058f2e40492d646786b220dab65065ccc62d38cae385939a13d90b1036c39a171402320fa47a30b4017a0190b200580224c4a7ae37e92d600180da118883600088124a740db46680d9008ccba3318cae3309d9a036802246693163bf92e1008c0da3308cae0158c8a2b88dfd005c0da3308cc632e8cae27d843a766a2d2364a306304801617485e9005ccba3318cae3309d9a036a2d23048016008a30604da7ae01188d23bf930a46392da471932e2ae88e2037a80674e91fa226819693d45eb005802204d88d24bd92ea4b791aa45c8d5623891b510ec9f617a80da4cc932a8b493062388cae32e8d924ce8be203688d200580228c18c1246281364708abe0379d4a3b28ed2a7d90ae42da2f63c6843a26c45eb3308cae31b8462174c05637f45cf2038001171c0460f545af2278001168c60615ac83a001456388ca0e215fa195155e0ae83086da7c344633308cc632e8cae118452b7f8965e801449b9fd982d11acd060f7438f3eda62d0dfc04640142b707082b50bcd20641442bb0bb9f6105dcab22a99b29013c3223028b4a99cab620ae838e05d82f20138692622924d013c176ad882ba0e3804d0aecec232d83221e9846a472874a0df82ba4ea437f0bc849a0df80fe20e85290dfc7a60c8837d126c1760e3868a30282f20bb988a2df438f0c88cbaae9417705d8edaa1241773b08cb632c82f20c88c0a2d2838e338817691f874e1d2a67234b8bd2126894615587f28ef455732e8c0a2d2855676c41770c88c0a2d2a47e0bc8b4a302832299c8ec22f4894632e8176155c41605797562df41770bc838e1e887a62d28c0a)))) (q (q (q (ReplayFast.packedGroup 6 0xffc7725a842bf1519d6a08b9e0905ecf060ab401700583ca3b6abb9005c39a1b78fb6379a5fe0f384620cc801647b817a15a82da08987b639b82bd005c0160e683ce11883fe36986e21b784a60a4867671391ee27b801611883325428bce240867a1a38ee523bc0464ec99e5085c21653b88ee11dc4764fd48ef099821653ba59a26b95c90bcc2f2201821653ba59a572880e56b874723b87fd0bcc056572821653b825e0ec874656b42170ab89a20cb821657280569de87ca56b954a20f88121a69179085d54a268832e5858eae26b8266011840e33e8e8e0ab875657495ae26c95fa8b4a306577936e8bb999e0858f8a205899a35c878a57b8e2647982f258149b30e98046214830eabc8f8e95187221a5880205885c526bcf0258549a355282ae585a416572a70a93195ae20289a23b78cfa3c082669858c8a3a9929a8c18a66541936d268c0463c08265267c8162049abd266c81609749936cf85226ca456f15ba9c5001ea4a001482f15b882d209c56e209463f15b863d1fcc56e1fc45d315b85d10cec56e0ce41d715b81d5130c56e130497f15b904d120c56e12043bb0ee800525dc56e76d47bb1ee80050dfc56e0df4057015800525bc56e9c6426f15b826d040c56e04040bf15b80bd038c56e03844db15b84d900ac56e00a42bf15b82bd110c56e110496b15ba655133c56e133447315b8471259c56e4b1495b15ba501255c56e548495315b94851e3c78e001478b1e28005252c56e4af494715b8f2d24fc56e491492ba83800522fc56e22f45f315b85f1244c56e644490b15ba45d241c56e42248ff15baa59062c56e06241a315b81a123ec56e431486b15b886923dc56e8e748f315b916d23bc56eae2461315b8611239c56e37148232088005236c56ea67442f10b8005235c56e8c348d315ba459232c56e69148c3a29800522edd2e00148af15ba455225c56e4a0487715ba35d21cc56e8e9486f15ba3dd217c56e9b1484715ba70520ec56e8d6474f15ba3b91a2cdd600145c31708005113c56e11345ab16a800516ec5ba00145a71698005167c59e00141ab06a800519fc56e19f468315b86811a1c56e1a1455b15b8559159c56e1a2451315b856510ecdf600143871d38a81032c0ca92d89b1099c2ae099805600188360e1843a6c343879de8267099800637e85125d083860ec9b0d144c83a6d885126c3874720282ad0e1c2ae1d183866d8483b00087470998569085c84e08542676d8826620582ad099c83a0ab87465d0a5c2099484315ba45a85a47470f8856e09b9b62a679b0e217960e66285421d188422118681217c4560ab48476d89b0e662854204882ae0999be21e9a7be97994f61df9d1ea9c9b960baa19e24489729cfa199210c3e215b826e6d89b0e662854215ba99e7f547476d8a99e1d142676f89b6215ba99e66288160cb8eae21388426c385421a680a21f69742406a5468a68a1a0bf960e22f82660eb9bd61a28e92858ab6e85e48436d8881620e425b0e5825920ec82a00047471a29fd516bc84a3e5a4bd144c3a620aa53e0008cfa0ab881616b80064818dfa1eea4c63ae878a0cb874647b86920c394c62729bca144814a9bd45af20a80022058006a29882a0008816001889694f8cfa16b83a6531998a079a4c63a9878a0cb8e86380999e200845e3e447472d283a620aa53e0008ea220580064adaaee37e87ba1e287aa90a8e2634288011accc528f489f104ec1ce04e43af0c6839a36983ae24a87461ac980a288803120cdc3a20c857615c9c7d20cdc9215f9c71207c81e1b29f2e1619d7520be30695e93ed209c0720efa43e9b7463f965863d207c81e77e8576776481f164858685847ef1fb859215d9cb5206de0e161a1751fbc7ee72e47f3368908ea1e47ef1619d1918fd08e37f45fb17ea09282a86c2825438f160863d005c0160e3449b00584991fac01697547e30058d210d4c0160d442f300582f11eec016a63439300583911eac0165604277005827503bc01603b47a300589751e7c016623413b00581391e4c016611478f00596451e2c0164f6467b00586790dcc0160dc478700589511e0c01623d474f005a731044c0160444747005a4b91cec01646c4733005abb11c7c016ae9471b0058e211c4c01699246fb005aab91bcc016aa146eb005a759033c01603346e7005a769102c016102414300581411b8c016a2446df0059c451b3c01699646b700591551acc01697646ab00593d51a4c0169d4468f005a5f5199c0169304663005a5a1197c0168c9465b005a2d9195c0168aa46530058cc900cc01600c43634088d720d8464f005813293045531b386fa90a91d5124c0568da435b1549ada3579b150acc57673f41cb015a785066c1ca20e80160d682c227182b20728bce1d18eea3b98bc2001991245f83ca066888e45986820ff802a14c828a019a69612489e6062435b0728bce1d18eea3b988269be91ea1f987ea1fb80060d686520f2a50219346530058bce3a280062f0a2aa) (ReplayFast.packedGroup 6 0x1cb8275012c13e01180c6039854204f804a38b889203987c6005877e0e5884a0f88046201940a18b8d525a9a60d012c0e615088921f1801604f877e03083e2201815613a8e2e011991e5518ebe983832238099761c79982379996a0b1995e9ef8c162c8895e0d08f8696d83c20124157039854201185fe1848de6011996a055995e77582d633f8eda0f29125055ce2e01183e203987c6224a60e65d8e02111a5aa66090a21a38f9aa12a4f6551413f0398046201817a04f961206384e904fc13e15a40bf0c886821e9a8521d280be13585f904fc04604f826622480e61f1998e15081de0309aa20c8817e1c79bda05e83e23af8ee609b8e0270e820e1a087a6831a5e66e6aa720b283c20f2917e07da19e272909a39081563569bb907dc0460309aa205fa5e61e9998e0398542077839621288063e4901e1db87da30d869607d9bce0cda971083c542005804685987a65fca3e6453413f011998e0398542077817e0309aa20e5884a1f1889204f8f92407876e30da70a4438e026f381f707c83f617d8b9e3f8909e295413f011998e0f88fde98394fe380813e6f341df011818f168998d05fc04620180e6212839605e94ca54d998d05ec8a201180161dd97f21de96120309aa26638ebe0c88752039839621287c60f88892201856a3b9895609b8e02096aabe53281da07ca5e66f383ca0b782ea05f80cd055d75a05e9bce3e88265049c01641c83ca14340e720a80c204980e63c09a51039c1260398ebe0f888923c08f065199b163b9a542380802245a9afd039cebe03983220498f023c19b161c7a5426c299366bf8bda07c9d4e2a48de66bb412701180e60309a4a0c88126517871e6c08ebe9c29b123808efe099a5426bd81560b28de64ee918225741570119b120c8871e6c096026b482c63799ae5049c04615a862e08a80c269283e200588063afa70a6c4a97e0558e021df8efe35488a60998c3a409a5428d083566bda9020fc40e7005804620a812656a877a0c083e2224880615aa97e64b860622990268d081deabc9af644380e609941273c18f0220a9b1620a83e2224a60e0088e1e3c0882a005880656c99366bf83021de856a1818f96abc40c30308569040c1260d08291030c0c2224870e0f8882a05440c320a88060408f0200587560c38f066649b1618185ad012c35e0d982920128bba0308c529b089e6199417b2c5aa3d040c70e0f8889220a8102054c6aaa7a410300587560c38046201826623685ae039cefe6c440c73bf8265005c17a01188366799a3a0a6817a0119a3a031956e64181f605e804620d99e61e580165a6880616884e9031c0e6409a34205e8046641817a01180165a6882a03199ca3629431039c17a01180e666a8322005969a20d99e620181021d4815220a856a03199ca50c862e3af99064208259054c17a01180165a6883667988566414103005804605e8836679880615a80c619e8e7250c40e705e804668e80165a6883667988062148766039956e04088a615a80c618b9431040c17a011883667980165a6830e04040e705e804620d99e6005969a0c380e6040d0268d08101039c17a0119a3a005969a20d99e6214818e05484521d98806229882a15a99ca18aa4f65e98f8e3dd80e5063c17a011883667980165a6830e403a49a040e4be07d40e705e804668e8b4603488361c3833e1ed80e617f801614d8d866488785039c17a011883667980165a6880610681f5005c04605e88366798806014956e00594320398102687820a0839906187a5c266a88ee0c1884e229902640b8ffe3dd974e67f9a3a1ed8eae45da48205487220b280d211492ca1a583aa00c818e2bb8d8e26e808614c429b3bf82ad040c17a011883667985b220aa5c228f80e6005ab921a88275039c17a011810203999a9040c56a1c3817a011882a20d80520e6a07a2f088d64209a3a1ed8b0d039c3322228411005c04605e883667985b220d804605e8052040a07a0cc88ee99887e20bf956e379801697f9a1268a9a1e0a68b2267f88e212580d2039828e19d97a50a6c83605e88ee011829a0a4867603499061eb92ca1c941f720a99c9040c18e08181f604042d72c8aa19040cbea011817a0e6856a0409082116418f05e804620d85b2679417b20a883605e818e12999b615a805267b8efa0aba5c2123929263c85420b5941e23498f2241918285942d7ada9fdd063c17a66d99ee0e583e23be82ae63c80229838e0238799de07c83ee2618de62a499d905ec17a20a818e1298f0237986aa95082d5101cf020b5d9d26899a1a6438396101418f014818e224a5c2089418f20180521b78f02063943a3c182ae55d9a3220a856a97099d24f7862e66c84320b59a062b18aae68690d2689418f3c08052224a5c266c82264a4990e213a03622199d215aab6a06346df3c08052224990e1b7a5c266c82264a4884e80d9fde22199d215085691b7cb4a0e68dcea4e91ed19ec4a6215884a20a98ed129c0465a688365a184633c096a1)) (q (ReplayFast.packedGroup 6 0x15642ff59f83fe535423700582350b9c4d23a3840d014e41600fc02e00f99ee01499e60bf99de0b99686304a596556876a67542ff00f80522bd99e50b9c03e01499e600b822a08c405300f805266699ee2fb81f600ba4c6379a5c266d99da5009685014c03e67b8bee07d802e0058de6676900208d968500bc2e6014803e00582fe6798de61e099da00b99e10bfe57a01442e70b68053005803e50782e64e080520e6a52e21e83261faa7d10b9c03e50780560f8a77a37981f6506942615082e650c86e6234879e50a821e3958a9207c9e9d0b9c03e507a416505830e00587820888de6509a5962bd840e50e942250a8e8e13742c705b887109bc6062038542210403f0b1803e0058002327989220399c900fe57a08c8de62248c9e624826e00f42c700582e608dc0520e68de61e08dca1b999fa9f4402f00b823627d80160b9839a97f8ffa04c86b108dc01600082da07d8016327989253f88d23b799b667791821aaa95e1508a9211fa17212e859277b402f0bf8236014802e27d989253f99ee98399de4608e0225782c667542ff08d80520b942370ab8f0600b84f107dc1f608d990507dc1f6304953907dc23664181f64fca61664088ea63e8c5e8bc98f62388be695ea3060ab995a643906a63f42370c598f23c0990d07dc1f608d8c9e0ab423707d805663c8efe64341f707d96560cc98ee0bf83660cd822a00582320ad82360ab840a01c863621e84c215999a508dc2fe07d96560cc98ee0d9822a005805207381ae54e8792423a59a9c098f663c880e54a41f70ea82ae18d82fe08d908e30498f654e80de0c081f646698fd08dc2fe0d9822a00598fa304a686985953a63d885e08d99010eac2fe304a6862bd953a63d990e1da98fd0d7ca0e20c42ff641831663c82fe641831663c80160cc835d0d9c336005897e059435f17398ed0cdc01623483a605883d50ccc0161d1431b0e6a6790c5d2ee015a77a0b6a75e37985f200fd18200f42ff3c182ae0b9d89237986e61018461067c58206741fb2a981f9065c02e30740f303c81950b5d52e0ee42bf2518055042c10a03c865a0f483d60b787110a7ce86194402b39680290a6c1f252aab010a4d58652d93a607c941109cc0de1e5907508dc0de58a42330ad80da01c8de63218bb681e896e32741ef37993f505fd92a07b9ab105ec46e74040eb08c9dfe7aa823687740b303aa01279e823a73c409f0279cf202c817e732409f05e809d083c20e0b9425b096853a164976d096c53a80185967e540b302c854673c42432649b5902cc54602c423f2968b69083c4c6191420b083820a7ed820f1bb86ba80b420b1b09f99081e04e76885967eb41f70a78f468d0835644741df1cc99f9071c22251a88e251b419b1988ee5063dfda1b59ff905fc24208d9cb905ec23e0af409f75a8252027417339487a1041c88e30b8105045c5560459f461b59f51045c6d235241070458105055c1c68419f0504fcaba6c941270e683cd048d2621854117045a10e1b6a0cd045c7021b4a221041df5e7c786d67e140e7039a11683486da7c840e7039a22e1b49f89039c6d61c09f65031c0c651e8aca09940c72b18ac251f404b011864a01280c6099970e2a79731031c04603980c62a89709039cace2aa9701038c5b623e8ee5031c0465cb804a6d240c38299f3e1b4a18902fceda15a882a224801601180c203880e61ed80be0e688d2031a9c23b9a3d23ac86621a98d0217e85424ae40e7030889204180bd038c0c220a804a224804603980e2041c56a20aa6820c6839a0eb980622f856629a811636c8ee2031a41e1ec810638a812229ba575041e4962528e260418bd290f836a0f341072ea810648985be14b41070dd81060f341239a08ee236c98060e68e2a1948656082991649baba2199920e0f341170eb839a6018a6a0c6a682a708ee6314a3d22ec8eb23ae817219886a619589f264593ca199a9b20c583762cb811600c40e7030856a20a889200587b6039839a23480c6a708ee6314a3d22ec8bce3ac8eba19886a619588ce34089c60f2a66681e85d227c820615940c70e68122ac386a632d80c5048c39a0488e7e28383cd048e2c60e68016185819a2718c520f2a07a174a41e29b85661a0921609ca49614c40e70128046038c51e5b540c705a88c9030e5c202fc04a01180be3c18efe5d140bf01280460998f025d2404b224801601180e6212839601280c23af8f0615a8ee623c8eea38080c695092ba1508606aaf845607681e608580fa7f58eda1a0802a02f87a6048873e1208531031c0c23af8ee6380856a0128f020398396212889201180c64ae949a6f440c746080c23af8eea15a88f2031856a3b682761cb848204940c70308ebe3b98e0215a804a3c080e60e5884a00580c6115954e59395fd031c56a0128f02039860665f954e2fca4f68d090da4198de665c40c301280c249a83e222480e61f18151012c56a039801604f804a22487c61df884a0f880463bf826609b80e27f7888e) (ReplayFast.packedGroup 6 0x11980160aa8df237486623ba8ee60ab838e70ea1a217e87021f99f360b8917e27892990e3c0160cc87e6185910a0e342af02f84660fc42ab02f8eda11982aa0ab83f3825882a0ccc0460cc92b90abc8ca01192ba0aba4c60b8833315083f26b08efa6ae42e3119801686885fa1c0a93e7cd42af11980160ab950a0f2838e17e42ab25288ca02f8eda3bb8eea36c8e2a25688fa2ec8ebe33f88ce70f83320aa846600580466d99b6a6d09b5e6cbaa7e238a24e89182e286687020a1a27e1609d7d0ccc3325e4a0e511bc8364608681119c46615a446b9fb8f823ba44673b6a53e234446337087a9110eafa686408b022865910ac3de3fa83d5106ce6e320418f0639f910fcdabe150994d04ec80a08640ff03f81390ddce9e3a88651014c0524be93410d6c35a0dd85921619fd50ddd042801435b3f99d8d0d4de521649d510c8c3f208642ef01a8fd5067c42a067835102bc0ae6ce40b70c88b4a0bb924e53d8c0a1c7a782a2a87a60dd80b6263413f2b0813d0d4dc161b59c1d048c12200542c31d082c10b8e24e1b5a2050abc01647a86a6271421b00b82ad083c20e7d986f6834420f1b286c67c841170b881161ca86d61b685e905dcba603e414f9e3a019002c04661788c20f58c4a00280360f0817500dd7a2486400b05d804661788c210ba2f2304800a00d83c2019808219a95261f08da205386fe163419336884be0d6880a1389659053d52608387c278aa24a053859e867414f83b8ce674d952608a814e06484ae3d08f3a8948fa63f2827a7fd9eca48fa4528eba25505dd85e110842d054c1766d38ad66c74027507801f520821a007882a0e980269ae401f0079482086815203e401f520943e08683529a08886007944e4fe86a203e869a32784da3cd435302880fa6248c9e51388121a693fa21685423aaa7f9086d43e30480a2086947e62486aa07ba9e90bdc00a0bd84190d2e84a0bb924e0d48469086c40e3a3821a0b280460f7a686322a6160608a3251a8a8a0889dca51b421b1038e8e1dc83062ff834a3c6914a8ab8d569a19469009c3d601c80fa3b7879ea3e8e1a38d401f9988026007821a1b980f9106c3de0f4a802196440b1068409116c07625b404f0138ea5114db3207a96e5113ccfa1034443152839e17143470d19f5510cc0a20c083064e143f70fd8186164859671c436727381f22a5a6f50a9c36603640a302893564dc82a63c093690a9c04602893560a993724d18432624918209b935110ccefe08540a34dc82a69de93524d18542966933e905934e02893490a9cc9e08580560a99355104cc8a0b6805620d8a3237484122598ede21b8165104c0460f742fb31283cd04bcd6e16a407f04b807e2d2825e456412f35b807f04b806a3f5807d04bcbaa2ee89be2ef922a3b9407f2838c4a01f856a0f6407f2d48bba2ea807e04b89be3ef8cf6113878d04bcb562d2807e0be8a0e312812e23f856a0f542ff7f7aabe0bf42bf0b68dd201582be05943f70fd81850b6c2da36e82bd0ffc81200b43fb0fe87fa18983fe15ea1d61afa1e50ffc3fa1049e2d0b6c8360b680560f783fe21b8edd0ffc2da0ff441b4cd857a164a1a9104c3fa1e686be787440b4cd857677a405377c805278e43f7704858a702433312c8ece3b4a11906ec9ba24781ba24e86cd0b6c2da41683310acc17a16282b10ccc16220d840601542b30ac9d010b6e75e20d88c633e805620d82da0cca01aa048492475802d0ccc8360b683d23138c4a7de816233e805623e8dca0cc896aa7ca9420f0846626083f60fb433337288360b683d20e783a2313816233e805623e866e09f828609a81b220b849229f840a3728cb20cc8c06247a94e26e43333e78e0d0b6c8360588cfa01588fa01c83be21ba2e20b68db6372a3d223791422ee800270e857e0cc827e0a19bea26d848a720433325b83f62609c810b6c05621b807220d816233ea01a0b68e6ea7c8c8a0cc8001102c48a0fb440702685290eec3ba814414b05283ed0ffc16601543f72a2814a8b283790fcc3f22a88ace68743f367f8aaa67d43ef7fba04e15f9fad0f0c07e9f8433370e857e70b413b04e83310eecb5e7fc9da615fa4067ec43ab33e81a10d9c40a0ad433319683d508dc8e61fd891102cce6e4a2403f02c803e16485862068ed285940b314288b615e932686c403f00f9dfe15d9ddd00fc03e3b4805315d9e0d00fced277c402f00f802e01480163048c8a4a48e6e231409f283897d026c09a164858a15d9f922839d89026dfd6161857e7638a0e7e5402f027809a08d803e015802e08a80161e791823958e1e4a2835ea3e821e01880b1027c23600f805600b822a8f98a0e3f5867201aa89e0278207395879d072c1f64a196822199995026c03e1f2803e081809a015a3e636e88b2072803e01580160964207058803e015833219c84420148472239a01600f8672015802e0058e6e3968e6a29f84aa08187065e943378f888710ccc03e00588c50c9df6e39f800e0c5e9e2))) (q (q (ReplayFast.packedGroup 6 0x50cefa6ae881267940e7039853d04ccde68d4404f3288cb6013412f004855104ac0120e68929023c41202341270e981178f48199023c012327a596624879e396808e51a93fe09b9451023c0122bd812610398923768dca327a59630480a208c8de63968e56386868e22b804631fa95a023821e0a78bb22ed928aa7a811600ba3e60ed809220596620d44127394879d048e6f2abc41170dd82220b4802d044cc12085410f085877a086410b0048c8200041070048b260004103004a57a00040e723a840e95e83a9011c01221b804609640c301ea019011c16221b804502fdabaa8d9aad023e3fe3768c9e9838e5a23d804501ec0120308c4a1a28dd2038a9f201e83be02f8dca040808e9ed80e5040c0122d080e79e38edd038cdba1a280be0a18a0e01140c38f4801202f80c20a1868a36e835d030c0120f4807236d914202f8dd21a28db2372896e321898102fcc8a0048dd236d868a36c8dba3728ca602f988623d80c205240cf004820e61440c3004868a32988f636e9302004868a37480be32988f6030839e0ef811206e81b21968cbe8cc83a60e683420b68dba09a80ce1468c9a0d18226072888e15840cf0048dca02f80c20e783be044a94e06e40c300480be0d08ffa8f440bf2838dd23298cbe3728db21a28db636e847a02f80c232080cd030c0c206c8379033cea610340c312283860de40bf00483ed022c012814406b004813204282ea0508e0219382de80688ba61788c2313888e0c280ce08084e6480a9825f4a40a0da85fe0648e4d00ec0126d9806a5738bf23b78e8e33e8002ab199ee00e96fa0c0808a19880be3ba9b5e20f8526ac69ac29319a61022c08a1a240bf6da86620dd8eea3b98e2620f9952aa39bd100ec01267b8ede33eaac65739b663189b6a000839a970a3d23149a621ed822619889ca3b9a6fa4159ac2adb88121a6825e0ae9c9685f9b4200e87d21f58c5a41fa68901ac0123b78cfaab1806a5be839a7d898060f58c520ba815e0b78392258406b0048ede33e8002ab199ee01a8ee61e28662022c8124ad9ac101ac0123b78cfa36c86623ba883e3809b6a6d98e8e01a80fa2b6916a6f48e2665483760799b5e2948b76220a92501ac01233eaac66da8e8e04c849a6d78ea666b82ca1998b762a28ace6cb81023058145012ccfa9c2929a3a940470049301008c01206c81a661786b60e6873a5228872283847d005c002004c83615a80220048eee2258ee9004c56a0088e7e283812615a882a0228eda0088fd60048016030a2c68f98d6e39f8b8601a8d02283804a11980466488ebe9c287a61cd80be0cc81a21a49c3a195a64e34e8bd2306a7ba05d40c39fb846a1f98ee9005c02215a8d6e39f808a3b68fd601a80128f98d02283804a11980160fea7ee3ba8ee61f9883a0b0921206886ae14d8cb64a689e25928a39022c04a008856a3f58d028f9806a37282761e1817220e815614d404b20d804a00885aa20aa3e619d84fe04b84660058e7e3f58d023b6801202f83321fea7ee1ab8ee60388cb69459215012c02216a9182159402315a80c2081804602f80c20128122008810e119882a09f80e63ba8ee604187a61cd833270e8116068818a33faa0a2968a66306914232689aa0f18089045c466048804602f882a041833270e8eda0438022030827e0398eea1cba2c61cd87a63b9804a0058a32195811634e91662f48b0a3064107048810e00880c202f882a09f80e63ba84863b68466005810627d8a32285847a04a846a3149c3a0678b7904ac39a22341072528169039c0463ac8ebe3ae86561ed80e60658b39039cebe2f3a85d030ceda0488022043801601180c22f38eb23af8eba1aa86561ed882a1a980e604183aea178379030c82a0488ee60438eea055812a389804602f8eda01280221d48466005827e0cc816a1e9a5c21cba2c6039869233a80c239082160999b6a6d696f6082961905ac46602f833270e8ee63ba87b6223839a601816aae8415737982761cb87e6077412b20a812a05580be0488ee63ba8022119818a0cc888e70e839a90f83cd055c0be048810e1e9a4c609f412b0488eea3b6802204380161ed872e055404b048802204380163b68b829478b861eda90e2ec8c06970a70a3ba872e8b186f21a481a20128a2a039412304388aa1f2402304383ca20a883606382de11a8eda09d80be09f87a604a812211980160cc8022223a18686e86d6827427f119801601197d210992ba1a083323d8418f04388361ed8ebe3ba872e20a84660058eda09d80be0cc818d082c4660058eca82986d686241df1a986a232a8cbe077410f15a810e00583ca3b6850d04ac46641c410f119810e41c412397083ae159410f20d91823b680160aa882a0438eea3ac8ebe1a98209043ceda20a812202f846e1198016159833217e82c2909810e14caa7204a8eb23af86a504ac12a3b9410f09f86ea04380f64548c5219789e6232412b36c812a14c802a925895a262826a9448e290aac56602f8eda) (ReplayFast.packedGroup 6 0xf8e861019a3a313880a6c4816a16983c5010c00200782663bf801615b880e6c4403f1e2868a1a486626639bce2a5923a27381f20e5a6f66c4830e52e403b000801e0998efe00583b26c4880a68e401f0008f023c18016007821a20283f1007c56e2039b15000c05600082e233e8016ab1803a3be9b3e08680420fe801e1e29abe00fa5c20e682ba0cba9fe0ee8c52031869aa35a20900fc05600f80020b88cfa00e8efa005821a01083fa1a286623ba883e6cf801e6af8bee5bd806e0e092ba9ef940208581e251f906e0b281bd00ec05600e400301580025bc80f202d9b3a6d282e233e81a204982662a58db2198804e696830e00189f20d28eea20f9b66679aac613ba79e6aea29a93a900a07a911a51e806a06f404f0b8804e0c2412701582e233e8db219889ce0998a965bc95c60c0a6f607c994902dc0566d98266a7080b503cc0560009b660b88cfa00f80f23bba9c204991cd03cc05624c96f20b88e8e33e9b3a36c8e260dd866238d829e6d58eea6798c5e04f83a62238c5603c413f0158eea24c82e23a38c5227a813e3058c56991888e0c78322199a9e104fc0565bc80f336095c5000c0566d982e233e9b3a970839a03c9a5a6ae80020458db20688e2619882ba38d829eae880c66798c52601875e1a68a5a1eda209045e9c204540030159b3a0999b4a2a582e233e994a03c9aba9709a5a0e69b66679aac60ee80021a68c5202d82ba43980fa2cd84f903cc60222184620d4403f015821e00e80560b88e8e00f80f20878efa09040f3087803e005813e3be821a0fe83b61e28e0238980f104fc056087803903cc0566ca9b3e1ef9b4d00fc056099821e6d99b263559b3a04f82e2a9c8cfa00f9b562d2838602d8e0236c869219883762ca9b4a6528eea34fa5aa342a15e0d5a1c644485ca39340b701582e233e8126000878900fc0560b88cfa3a39b263558bf66ce813e2d68c5e238892e4799dcaa56a27272a9b4a42b8d720608b3a8bd9086446913608a897a27f89222e689ca2748ed6314a79e1d482f21e280f202d803d0bcc05672aa27238081a229990563939ee6652a1c21868fed087c0560878f023c180166ef9b9e0b88e8e33e85226f7838608688161e28e021a487be6f4421f00582663bf840a0878b4a0e19a3a0b888162028ea21e2868a6c486921ea99fa93183a63ea82f1102c2661769bb9087c2663bf801610282ca10482e23a38cfa6ee9bda77281820878c4e10144130b2801667f880a9ae9ad1102c2663bf9b9a0b88cfa0998efe0059bda6ee8d5a2728407ab19a3a9e7880a6c442f38fa816903cc27a0f18a8502dcc4a5e8404b98090ad010c0560b88cfa0fe868a1988eea1e29b3eab18042222839a1eda6c260140430159b6a0079abe2fb82e233e868a1988eea20f87525bd80061018042653940251f81be0b2906e0bc80b619980f20124407015806d007c0562fb82e233e868a1988eea93188860cb96f66539002230801d0fec05615b899d0fdc05622343f36c5a53e9ae80d693183a6169a42a05a43ef0e9821e011a53d015e77a015409318d8f7d004c01202443df004a99502cc01202c435b00483590f6c01210a42f700482f5014c0120144037004803505ec01205e42b300482b10f5c0120fd43d300484090d2c0120d2403f004803d09bc01209b43cf0048c310c6c0120c643c300483c1027c01202743cb00488310d8c0120d843c7004aa390efc01225d43bb004a5ad0edc0121ee418700481850ebc01212d43ab0048e090e4c0129f9438f00489650e2c012177438700492050e0c0121bf437b00487590dcc012128436b00490f10d7c0121e0435300487fd0d1c0126fc4343004a7f50ccc0124a24323004a7dd0bfc01270642eb0049e390b8c0123b742df0049e310b6c0127b442c3004a1e90afc01281242af004a25d0aac0127b742870049d0509fc0127d342770049c91096c0126fe422700483d5087c0120f6420f00483d1082c0120f74207004a265080c01287c41f7004a1f9077c01282d41cf004a1ed072c01278d41bb0049cbd06dc012765419f0049d3d066c0127a341970049fc5064c012739418f0049e0105dc01274a41730049ed905ac0122004167004a1b5055c0127a6414b004a169051c012748407701d8fd5015c012015a3fe16682bd015c146004809e015414700a82d904cc812005412f004a53e0e996bd03fca32322402b004825e101801204c87ca379802a097868622ca4169dea5ae0af8a2611e80fe3fe812e209834503fc01207381ae0dc80fe0e0882504bc01204c87ca07da77a37988b20af81ae0738a2611e803228c85fe00a8dd237c86623b98e0220f8ede21ea416104825e3fe8c5220983ee0e2812e4a6894229e81da15782fd04bc6923a981b60c8402b00481321f2814622c825e19b8dd237c86623b9a41604b821a0598a3209a83ee390802a0ee4147004844904cc01209781321014143004840504cc012097814604c4003004814200041470708165)) (q (ReplayFast.packedGroup 6 0x33e883e05481d6183825e39180260d483220bca2d21a4aa722d48e9e3a197a2a5681c60aba1c21f3a225045c04a1038cfa11d8c12023803e04f83a6931811610c8ee244f8efe50382a60a4413f00f84760239642012840e33e8476054803e0238efe503889e36c813e17f840e33e847630480a2ab192a65e88b6e0888e9e0dd821234f837104fc08e58f404b1038cfa3a3847620f8c12028808e00f8152380813e0c78346075830200983520c882f28b4869246680223a7834a35582222ae804a47943230e5808e0c79242a6480224238349009e4c600941533b9a9c210992b6198413f30480a211d808e05493a20c0940e3b8813e0a9cc0e8b4908e31f94b25288a8a9ea413f023815250384764e88c12028803e0a4813e51842930088e0230480a211d808e4e883021038cfa2ffa4c60cb8eae0a494b21a4919a3a794a211282210a4c422abc41533bf803d052e592008403f0d584660238c12028803e0529466054888a4e984121159439054e8d2119414b931803f1198c12028808e5338356512876200f814a0e98412054825ea34840e529843a1a2878a19881aa208a42a05aa5ca0a4a2d21a480222d48e9e2aea64255fa1dd0a4d83e0a49c223ea41ab1e2868a10e840ea34825e0e98c1206a816216e832201a840a3899c8e114415322182a5052d466512846630480a20d5840e50e83f2adb815100fc46630480a20d5876202394ce18c803e519880e13a93a603694120fe890a052403f1198c12028830602394ce0d583a60df93a61038cfa15b908e50481161c6802200f94b5119c46a1198c9e533446b00584665338356203989251944675328f060d544630d280de0ac445327ca79d052c80e1508606052444b42a821902fe596008405701580bd10bc056267400b015800910ac05611440fb01580f9009c05600941c701581c505fc05605f433b0158339078c056078442701591cd104c056335440b015a335101c05619f43fb01585650fcc0561ed43eb0159b310eec05667643b301596e50e0c0566d0437b0159b3d0d5c0565204353015944d0d2c05651b434701593890c7c05651f431b0159b4d0bcc05651c42cf0159ab50aec05657042b301595b90a1c056573426f0159ac1099c05666d42630159aad090c056565421f0159929083c05664f41f3015994507bc05665341d701593f9074c05654f41bf0159951068c0565be418b01596f505ec0565bb412f01596c5049c05653641230159a61047c0566da40f30159b5902dc0566af40b305e82b20a18572051407f2d2807e8e440af02c834501bd08e008403f0488fa1008c03e008806e07b80f101bc05600f806e02b80225b28c9e9839666396826d00fc03e01b970e11d811d01bc03e02b806e6b580220478c126e7821693d8f8e95180b60cb82ce08640b700f80ae01b9ad6008811e304821621283966e790360b2a70a65880b6524861e04f40b723aa306062842d01bc02203ca57a2bd806e37980ae02381ea02d9ac630489ce2a6959a0c0812502dc0220238af601b81eaacd8f923f7884a379879e3278e02132ab2e65540af00880f2a7580ae01b989202d919a15b40af008989200f8c1208580b60df970e6e7949207a81a26de80aeac08f8e3dd87de0b2a9e228b816204b802902bd89200f802202d837e02b970d068c03e00880ae13240b706880b60e9803e00888c2327970e52483026589b9e21580921e58f8e9318f76951832e1f78eae0b28722a78869606a8321068c03e0478c12327821502dc88600882a603c403f06880b611d802200f90d5054c80a0de403f00f80220548efe69c41530088f06008885202d8c123bf95e2985840e6e48e8e43b9a05024c8569d9403f00880f2015a5c2931803e00890d60158c1238b802205495e23358091068cf0600841533bf802104fc456086411f03c8021026c77a9bb40936b684566814023024839a083822601c813e0088de60758c9d024c092624813d024c0560248016000a60e32788ae3968099008c0560e480920c680226c6a5fe047413f0248001049e6f62ec86aa3d640930158c1256d80926c684765b89b2e0c0a6164784093466805611d96e230495b623a946a3799b2a0c0806e05481ea6cb8bfe097863637c8dd21988eea3b98ef29bd883e380911230e83ea0248e4e3e48ed23f78b8a0b2a9e26aaab2e64e4093060809207440f302d8f02000801600e8c9e2039ad902dc0b600e9ad1031cc9e00040b70159b26005880a67f40af21288524bf9ad501bdb8a015806e6e08c125759b1e02b97020c08efe6e18de60d79b6e67d90aa6df40af015806e6e09b1e02d823202b40b7015806e6e09b1e95e9b8a02bcefe6e1406f67d80566c7806e6b28c6e202801501bcc6e00e406b0a78169013d9fa886404301580ae2b1826100fc0e6002403b6248001007c3025d34003000825e00082e200e83a6931801e00a874e05a403b234809e00a401f0588225000c00200782663bf80166ee82e233e803a5d18042) (ReplayFast.packedGroup 6 0x1ec0020068c12085804e003a70a0028e02009807a003825e6ba9b1664c81e602580920378f92008909a303a2d231f9afa2a295d901ec002003800a009a70a10e801a304821693d8f8e3dd801e1a48c8a000800e002825e029401f085929a00aa2d2007404f00380021a2843a103825e30483a623080269318076198805a0fcaac69e7aba2013807a0b58162167823e03a404f003843a3a1a42a020401f0078021006c002985973a304821600682d2086401b062801a5b68c12085800e00280264de974a1e58bfea34883e1038e8e097972226990b640e813a229401b5d2821a000801a5cea4c60cb800e304825e08597220c190a9006e4c600383a62d2843a47b8002304825ea34a9d6300807632083b60e192b63b8869208f85d6006804d020d106a7840770038789018c0222c78025014c00e097404366781ed00fc00e0ed402b04381e1003c002027803e014802a36e8512003801a3048136011863d00ac02a0108359016c32e08587621dc811d014c02a01083ed00ac16200f80520bb8029015cc120004053027803e01897e601080520f2815d014c03e018809e5f980560008c12965854d00fc00200f807e0b88cfa020403f010805200f405734080c1014c0760c980520008fd6021893e340807e03e4053010807600080121fb807e374908e008805a01583d225caa72014405b000908e320a392016408303f80c101fcf22000405733f8a2a8064043000807e020805601080ae03983f9010c08201f8056000809e10183fa14185029658de6008a39639b8041027c0e6000408301f8081023cc8a000407f0008c8a0008e6e28c844e0304043004807e0108586749407f0819e4a161a1c5015c70a000404733e82e1010de467309e4a26e808d00bcaea00840172fe80ba2d940030009892005800203183fe0008dca0b88cfa01580260d78de6031801646086e61aa804600b813217c84ee087804205fa95e0a7860a033881e1169eb1015c00258b918237980c60b88dca01199fa01f86aa00b81328dba95e015809e033407f00083fe005407b0e98169017c0a20e4405b39f83dd004c0e201681020fe805e0048cea038807a01f4103038807e0ce805901fc07e020cdba0e3407f06d836a017805a054805e016810201f810a004407f020819201782de01f82ea25c810600840830168192020814621a805e0168012053810209e8141053cd0200883fa08a827a2c282da05c819a972895213d815617982a9051c1923408082017822e0098336051801205380222c28952065815a17b85e2059415b08b832a0f3414f017808901fc05a3408506041818e01f4147016810b14187f2005408301684d68f9405f01780820428342067a74d042ca2a042805d020c05a03883f9017c05e33f81468e4891a243800e020831600a4147038819e040c3fa01640fb05382e1038c1a6016405f2478a3633f805a030841a005405b017805a28d8cfe03081b210540b326f8021016c016017805a02c844e01e40b3040805901ec1c2038405b0168c8a005405b009805e05b818602c80fa0b08022051805e061820207781760eb8a3201ea01a33e81f605697e601c805a09f415b01780260568389061ca3233a8e66030416f283805d051cb1a00541072c78015017c05e0d6407f2528d99017c05e36e814604181ba004829633f816e806855a287a79e01f818506ec10636e805e0058b12113a019041c14601781060a5887639d419f8bc8015063cb12005414701782a20178cea36e8e668068b12000405f009818e0ea814606e805e285835a36e816e072405f009814606e83aa063819e0cc8dba05b805e072e79e14441bb09d82460bf419f340802606781ba0058d6e103893e05341bb051818e39980520058b1a008a39603e897209182dd067c0260b183a9051c3aa063817609681ba15e814636e816e144849e285a79d02cc012072819e28c825a01e8846806a3fe34080b1072c22a0058de62bd823225aa0ea0e2419f18d819e005838a072908e00880de04441cb08a896a25b8c1201c82160ad80de83a81c78b48021067c23a18b822a0048de625a80162bd8b1a3048232008a61683a80de11882da23882b9022c19202289720af40fb05d80fa080418f06781c6073824a06341c70948246072419f05d819e09381b906ce59600541a7005a5960548de6106a959054ce6a39b8011050c17225c82d904cc016000802e2058c9d045c1320898116031413f0a3813d04cc132171820a019839e152413317183a604c833205481420a341530cc80262e981438fe853d04fcba600941330829f76a5283c23048d0ea0b83d9045c3a60e8820a23f83bd038d85e038a01903ec9720b0401326e801200840a306981b2617879218e87e209a8b5608d8141026c42e086408f25c802100fc3320f584cd00ecc5e0264027009803a009803e03e8e2e3278132086403f00f83520098f025174027009a8d1012cc0e008402730480a211d81160d18302023831e012840e))))) (q (q (ReplayFast.packedGroup 6 0xa8f66017808900dc0060188bfa01080de03580ae006ab2600f9985009c00e001804200680c200d811a037802665f40170038006010830201a808202580aa06090a68d0809a030804e0b2801500dc08e0218076011807a2968e261be400700b8056001801a53c4007000800e304801a1038e8e011807a01d86623808036001803a01b8c8a98582ca029960a02795fd00ece0201495fe00f954e5828d8a92980a9001c00e00d8c12006840e3a380c200e954e564999e0018f8a57f8d7200f80aa5824037304801a01d8e0201e804619883e200481c602f95fe01f81ea9bd80527ef803a564402700981e600d8435001c0ba00140af10f8005002c44600240ab4798009028c0061a78009027c9da002409b93d8005025ddca00240935768009020c8e2002407f273800901acc5e00240670448005018c84a001405f2268005010c0f200240372158005009c0ce001401b0188007001808601080021038076011807a389806a0588099001c00a0038006009818201c80f2015805e000840e3a39dca98582ba03581f1001c00a006807203880f200380560178006000806e00d85fea34807620f807d00dc2fa00380ca00d4007002801a01c80e203c805601783e2010800210380963228006a34853e0f1a6160298a663808ee211e808202480e617f813e0198ef603b4093002911644881423d582ba04a81f101fce0203991128d08d8a95481d101cc0420718001006c0720178042000803a30481c606f8286035801901cc00a010800207180f23048286017812200680de04e81bd017c002010803e010805e11d81a1017c1c60068072037805e11d817901ccc1211d8125017c00a03880f20b9405300289ce03a83960f98b9ea364043000840e14f804698580ae3a94023034802201080b1006c0a6023400b000800a006805e040800e304801203080da0c08c8a029810e04d80c5006c01a00bc476000401b000800a01580da040a8d200680f620f8c7e0148049006c00a01580da040a8d203d883e006802e014c0de038812e031401b002a8d201d8ee21038e8e20f8056036807e041810202f8302051810e9ada6f64298c221458109002c002006800a017401b024807202a809e000884a02a833e006800e01b82ca3d9877a014409f00380c100ac09e02885c608281160e8839e00a40d70e5886204c40cb00385c208240c3009809902ac002002c00a11d809301880fd002c09230480c2214870e044800e103806201d8e02035808600280ca013999e079a42a3e4845e02a40d730480fa11580d5030c7621d980f9024c0c201cc05601880f900cc07200c405b0168031014c0520244147014842902dc0b600c40af02b8031050c36200c413b0db8031046c11a00c4137490803104cc1fe00c412f1c5803104ad62600c411f014a2e1044c64200c410f01483e9042c0520ee4107014841d040c0520ec40ff014972503ec05257c40f7014838103ccaba00c40eb2b28031039ce4e00c40e33558031036c0520ac40d70149a19033c62200c40cb0149971031c05208340c301480626a0803a0148032190a5c25c9845668640bf00080322b58a8a05240bb014892607e88520c3a9ca57c407338b8071016ce2e016400b06a800901ac06a00240371f1803502dce2e0c240af38b929902ac16a002409b0358009025c7c68fb40870e98009020c7c60fd40733498309013e9e2002404301380020108c85013c00233f8a2a245804e30082f500fc03e3898075016e49673e403b931800b01c8062000800a11d96dd002c00a0f88085002c08264d8072016a5c202096de0c080526bb8ebe0008096002840e9c28e8e0d99afe389803e6c2803a674409797080825b78072215805a0149aee2bd80be0a69afd020c0323bf807309b8072014826201f82ce016a5c204b830242a826501fe61600040730008476020406f0098209004c04a004406301f8061016c05601640633bf8009016c0320908efe56c403301f800900ac0660258031006cbd62fe80130188c8d002c002044801202d800a0e682b60368c86322a6160b281822ed804a2a2840203781da09582723d29bde35ca7a228c9bbd004c002004837a00282b60b28c12085821a02d805a037a616047802a03c801a2e7834d016c04a321401300280da0ad8072304805a02d812a06b809a1e4801202a80ae01b405b02d800a21f805902dc05e002405b00280520de80023048c860ada616085805a01282ca67180f102bc22a3a640276178025029cafa00940a30a28025027c282009409703d8025017c05e009401b2af8019024c4420ee4007003800501ec00e1a2404f253890d008c9c200840432658021007c936008401b2fe80c9002c01a00380260028001006c0560138002a34883e0068216010807a3e4909a01d8e02003843a097837a07b801e07986920c68a9a576407bac081e607b40430158f6e8d0804e006821601e80420cb407b3af8eea931883e95480b5013c07a013808700080830fda8d1) (ReplayFast.packedGroup 2 0x8006003801a004800a023803e029973e02896a1002c002004800e00680763809736002a6165cf4013000800e006807638081c601280125cd803256180b6005806602f8312024400f0038071005c01e008400f00380020018bfa1038e8e011805a0058026018803601b8c8a0b2811e)) (ReplayFast.packedGroup 0 0x2e)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z260:=zu 5 0 [7,1,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z305:=zu 6 0 [7,2,14] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z901:=zu 17 0 [21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1246:=zu 23 1 [19,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1374:=zu 26 0 [24,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1555:=zu 29 1 [28,13,61] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1561:=zu 29 1 [31,13,61] (by decide)
  have Z1565:=zu 29 1 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2447:=zu 47 0 [45,43,63] (by decide)
  have Z2449:=zu 47 0 [45,39,63] (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3363:=zb 4 1 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3397:=zb 7 4 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3538:=zb 22 1 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3542:=zb 22 4 (by decide)
  have Z3543:=zb 22 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3572:=zb 26 0 (by decide)
  intro h16 h64 h78 h80 h81 h87 h90 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u110 := (R u126 (R u109 (R u78 (zu 45 1 [44,61,13] (by decide)) 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 (zu 46 1 [44,42,62] (by decide)) 107) 109) 127)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u54 := (R u118 (m.sepC 53 (by decide)) 118)
  have u125 := (R u127 (R u126 (R u109 (zu 60 1 [61,62,44] (by decide)) 109) 126) 127)
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u63 := (R u127 (m.sepC 62 (by decide)) 127)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32108 := ⟨⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 26 1 (by decide)),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.1.2.1.2.1⟩,⟨(R (R Z772 u80 80) u111 111),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R Z1517 u125 125),(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),(R Z1517 u125 125),(R Z1517 u125 125)⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,57] [40] 1 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z176,(zb 51 4 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),Z176⟩,⟨Z1027,(zp true [11,19,35] [] 0 0 (by decide)),Z1027,Z1027⟩,⟨Z1771,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),Z1771,Z1771⟩,⟨(R u118 bk113.1.2.2.1.2.2 118),(zp false [3,17,23] [] 0 0 (by decide)),(R u118 bk113.1.2.2.1.2.2 118),(R u118 bk113.1.2.2.1.2.2 118)⟩⟩,⟨⟨Z333,(R (zp true [19,25] [16] 0 0 (by decide)) u90 90),(zp false [24,27,29] [] 0 0 (by decide)),Z333⟩,⟨Z1202,(zp true [11,41,47] [] 0 0 (by decide)),Z1202,Z1202⟩,⟨Z1965,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1965,Z1965⟩,⟨Z2787,(zp false [5,23,29] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.1.1,(zp true [35,47] [32] 0 1 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1327,(zp true [14,35,38] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2086,(zp true [28,41,47] [] 0 0 (by decide)),Z2086,Z2086⟩,⟨(R u64 Z3283 64),(R (R (zp false [9,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 33 0 (by decide)),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.1.2.2⟩,⟨(R (R Z931 u81 81) u90 90),(zp true [7,26,41] [] 0 0 (by decide)),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1573,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1573,Z1573⟩,⟨(R u45 Z2312 45),(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z192,(zb 59 3 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),Z192⟩,⟨Z1044,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z1044,Z1044⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.2.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z363,(R (zp true [21,59] [16] 0 0 (by decide)) u124 124),(zp false [27,29,57] [] 0 0 (by decide)),Z363⟩,⟨Z1221,(zp true [14,21,38] [] 0 0 (by decide)),Z1221,Z1221⟩,⟨Z2006,(zp true [26,28,31] [] 0 0 (by decide)),Z2006,Z2006⟩,⟨(R u64 Z2857 64),(zp false [5,29,57] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z586 u16 16),(zp true [7,11,21] [] 0 0 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1398,(zp true [14,47,55] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(R (zp true [31,37,59] [] 0 0 (by decide)) u124 124),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3375,(zp false [9,20,57] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 37 2 (by decide)),(zp false [17,18,27] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R (R Z988 u81 81) u87 87),(R (zp true [7,31,59] [] 0 0 (by decide)) u124 124),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u127 Z1611 127),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R (R (R Z2483 u80 80) u110 110) u111 111),(zp false [17,39] [40] 1 0 (by decide)),(R (R (R Z2483 u80 80) u110 110) u111 111),(R (R (R Z2483 u80 80) u110 110) u111 111)⟩⟩,⟨⟨Z247,(zp true [7,41] [32] 0 1 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z247⟩,⟨Z1101,(zp true [11,26,37] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1862,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1862,Z1862⟩,⟨Z2666,(zp false [5,9,57] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z392,(R (zp true [25,35] [32] 0 0 (by decide)) u90 90),Z392,Z392⟩,⟨(R Z1249 u87 87),(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R Z2047 u111 111),(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨bk113.2.2.2.1.2.2,(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R Z616 u80 80),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1427,(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),Z1427,Z1427⟩,⟨(R Z2204 u110 110),(zp true [35,38,47] [] 0 0 (by decide)),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z3439,(zp false [9,29,57] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 42 3 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1004,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1004,Z1004⟩,⟨(R (R Z1675 u80 80) u128 128),(zp true [21,38,41] [] 0 0 (by decide)),(R (R Z1675 u80 80) u128 128),(R (R Z1675 u80 80) u128 128)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u78 Z288 78),(zp true [11,55] [32] 0 1 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),(R u78 Z288 78)⟩,⟨(R u118 Z1140 118),(zp true [11,31,41] [] 0 0 (by decide)),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1888,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1888,Z1888⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [28,35] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1311,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1311,Z1311⟩,⟨Z2063,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z2063,Z2063⟩,⟨bk107.2.2.1.2.2.1,(zp false [6,27,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z703 78),(zp true [7,19,47] [] 0 0 (by decide)),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(zp true [19,28,41] [] 0 0 (by decide)),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨bk107.1.2.2.1.1,(zp true [38,41,55] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3505,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 5 (by decide)),(R (R (zp false [15,23,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.2.2.1⟩,⟨(R Z776 u111 111),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u87 87) u124 124),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1524,(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),Z1524,Z1524⟩,⟨bk107.2.1.2.2.1.2,(zp false [5,23] [40] 1 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z180,(zb 55 0 (by decide)),(zp false [17,39,51] [] 0 0 (by decide)),Z180⟩,⟨Z1031,(zp true [11,21,26] [] 0 0 (by decide)),Z1031,Z1031⟩,⟨Z1779,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1779,Z1779⟩,⟨bk49.2.1.2.1.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z347 u87 87),(zp true [19,35] [32] 0 1 (by decide)),(zp false [24,27,57] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1206,(R (zp true [11,47,59] [] 0 0 (by decide)) u124 124),Z1206,Z1206⟩,⟨(R Z1969 u54 54),(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨(R Z2813 u63 63),(zp false [5,23,57] [] 0 0 (by decide)),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [37,55] [32] 0 1 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1362,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1362,Z1362⟩,⟨Z2090,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),Z2090,Z2090⟩,⟨Z3322,(zp false [9,17,24] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 33 4 (by decide)),(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.2.1.1⟩,⟨Z936,(zp true [7,28,35] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1578,(zp true [21,26,37] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (zp false [15,30] [46] 0 0 (by decide)) u16 16) u80 80),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 1 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1068,(R (zp true [11,25,26] [] 0 0 (by decide)) u90 90),Z1068,Z1068⟩,⟨Z1838,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u124 124),Z1838,Z1838⟩,⟨Z2642,(zp false [5,6,9] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨Z372,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(zp false [27,39,51] [] 0 0 (by decide)),Z372⟩,⟨Z1226,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1226,Z1226⟩,⟨Z2021,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z2021,Z2021⟩,⟨(R u118 Z2867 118),(zp false [6,9,23] [] 0 0 (by decide)),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [7,11,28] [] 0 0 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1413,(zp true [19,21,26] [] 0 0 (by decide)),Z1413,Z1413⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3395,(zp false [9,23,57] [] 0 0 (by decide)),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 38 1 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z992,(zp true [7,35,55] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1625,(zp true [21,31,41] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨bk49.1.1.1.1.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z268 u14 14),(zp true [11,14] [32] 0 1 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1109,(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),Z1109,Z1109⟩,⟨Z1869,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u87 87) u124 124),Z1869,Z1869⟩,⟨(R Z2675 u124 124),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1253,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1253,Z1253⟩,⟨Z2051,(zp true [26,41,47] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2962,(zp false [6,18,30] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(zp true [7,14,37] [] 0 0 (by decide)),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨Z1431,(R (zp true [19,25,31] [] 0 0 (by decide)) u90 90),Z1431,Z1431⟩,⟨bk43.2.1.1.1.1,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3464,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z141,(zb 44 1 (by decide)),(zp false [17,24,39] [] 0 0 (by decide)),Z141⟩,⟨Z1009,(zp true [11,14,21] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [21,41,47] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.2.1.1,(zp false [3,6,51] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R u78 Z293 78),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(zp false [23,24,51] [] 0 0 (by decide)),(R u78 Z293 78)⟩,⟨Z1152,(zp true [11,35,37] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨bk45.1.1.2.2.2.2,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨(R u126 (R u118 Z2768 118) 126),(zp false [5,18,29] [] 0 0 (by decide)),(R u126 (R u118 Z2768 118) 126),(R u126 (R u118 Z2768 118) 126)⟩⟩,⟨⟨Z475,(zp true [28,47] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1315,(zp true [14,28,41] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2067,(zp true [28,35,47] [] 0 0 (by decide)),Z2067,Z2067⟩,⟨(R u64 Z3070 64),(zp false [6,29,33] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),(zp true [7,21,28] [] 0 0 (by decide)),(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨Z1474,(zp true [19,31,47] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨(R (R u107 Z2241 107) u111 111),(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨Z3525,(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 5 (by decide)),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R u78 Z1553 78),(R (R (zp true [21,22,59] [] 0 0 (by decide)) u87 87) u124 124),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.1.2.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨Z184,(zb 55 4 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),Z184⟩,⟨Z1035,(zp true [11,21,37] [] 0 0 (by decide)),Z1035,Z1035⟩,⟨Z1784,(R (zp true [22,26,55] [] 0 0 (by decide)) u87 87),Z1784,Z1784⟩,⟨bk49.2.1.1.1.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R Z351 u87 87),(zp true [21,26] [32] 0 1 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R Z351 u87 87)⟩,⟨Z1210,(zp true [14,19,55] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨Z1976,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z1976,Z1976⟩,⟨(R u127 Z2827 127),(zp false [5,27,29] [] 0 0 (by decide)),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1383,(zp true [14,37,55] [] 0 0 (by decide)),Z1383,Z1383⟩,⟨Z2094,(zp true [31,35,41] [] 0 0 (by decide)),Z2094,Z2094⟩,⟨Z3337,(zp false [9,17,39] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 34 5 (by decide)),(R (R (zp false [15,30,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.1.2⟩,⟨Z959,(zp true [7,28,55] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1586,(zp true [21,26,55] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp false [15,39] [40] 1 0 (by decide)) u16 16) u80 80),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zp true [7,14] [32] 0 1 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨(R (R Z1091 u81 81) u87 87),(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1844,(R (zp true [22,35,55] [] 0 0 (by decide)) u87 87),Z1844,Z1844⟩,⟨Z2648,(zp false [5,6,27] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),(zp false [29,33,54] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨Z1241,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1241,Z1241⟩,⟨Z2028,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z2028,Z2028⟩,⟨Z2876,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z599,(zp true [7,11,38] [] 0 0 (by decide)),Z599,Z599⟩,⟨Z1419,(zp true [19,21,37] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨Z2176,(zp true [31,47,55] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z3412,(zp false [9,24,33] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 38 5 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨Z996,(zp true [7,37,55] [] 0 0 (by decide)),Z996,Z996⟩,⟨(R u64 Z1643 64),(zp true [21,35,38] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk113.1.1.1.2.1,(zp false [27,57] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨(R Z273 u14 14),(zp true [11,26] [32] 0 1 (by decide)),(zp false [20,27,57] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨(R u118 Z1128 118),(zp true [11,28,38] [] 0 0 (by decide)),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1879,(R (zp true [25,26,37] [] 0 0 (by decide)) u90 90),Z1879,Z1879⟩,⟨(R Z2679 u124 124),(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R Z405 u80 80),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2055,(R (zp true [26,47,59] [] 0 0 (by decide)) u124 124),Z2055,Z2055⟩,⟨(R u126 Z2989 126),(zp false [6,20,51] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(zp true [7,14,55] [] 0 0 (by decide)),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1445,(R (zp true [19,25,41] [] 0 0 (by decide)) u90 90),Z1445,Z1445⟩,⟨bk43.2.1.1.2.1.2,(zp true [37,38,47] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3489,(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z160,(zb 47 2 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),Z160⟩,⟨Z1019,(zp true [11,14,37] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1742,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z307,(zp true [14,31] [32] 0 1 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),Z307⟩,⟨Z1160,(R (zp true [11,35,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨bk109.1.1.2.1.1,(R (zp true [25,31,41] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨(R u118 Z2773 118),(zp false [5,20,29] [] 0 0 (by decide)),(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z489,(zp true [31,37] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1319,(zp true [14,31,35] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2077,(zp true [28,37,41] [] 0 0 (by decide)),Z2077,Z2077⟩,⟨(R u127 Z3255 127),(zp false [6,30,54] [] 0 0 (by decide)),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z724,(zp true [7,21,41] [] 0 0 (by decide)),Z724,Z724⟩,⟨Z1490,(zp true [19,35,38] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3542,(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 31 3 (by decide)),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80),(R (R u65 Z34 65) u81 81)⟩,⟨Z907,(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),Z907,Z907⟩,⟨(R u126 Z1560 126),(R (zp true [21,25,35] [] 0 0 (by decide)) u90 90),(R u126 Z1560 126),(R u126 Z1560 126)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [15,18] [40] 1 0 (by decide)) u16 16) u80 80),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z188,(zb 59 0 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),Z188⟩,⟨Z1039,(zp true [11,21,55] [] 0 0 (by decide)),Z1039,Z1039⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [22,28,55] [] 0 0 (by decide)) u87 87),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.1,(zp false [3,27,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z356,(zp true [21,47] [16] 0 0 (by decide)),(zp false [27,29,30] [] 0 0 (by decide)),Z356⟩,⟨Z1216,(zp true [14,21,28] [] 0 0 (by decide)),Z1216,Z1216⟩,⟨(R u118 Z1985 118),(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u64 Z2845 64),(zp false [5,29,33] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [47,55] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1391,(zp true [14,38,55] [] 0 0 (by decide)),Z1391,Z1391⟩,⟨Z2098,(zp true [31,37,38] [] 0 0 (by decide)),Z2098,Z2098⟩,⟨Z3357,(zp false [9,20,24] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 35 3 (by decide)),(R (R (zp false [15,51,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.2.1.2.1⟩,⟨(R (R Z983 u81 81) u87 87),(zp true [7,31,38] [] 0 0 (by decide)),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u127 Z1602 127),(zp true [21,28,38] [] 0 0 (by decide)),(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u64 Z2447 64),(zp false [17,23] [40] 1 0 (by decide)),(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,31] [32] 0 1 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1096,(R (zp true [11,25,55] [] 0 0 (by decide)) u90 90),Z1096,Z1096⟩,⟨Z1853,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u124 124),Z1853,Z1853⟩,⟨Z2653,(zp false [5,9,17] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z385,(R (zp true [25,26] [32] 0 1 (by decide)) u90 90),(zp false [33,39,51] [] 0 0 (by decide)),Z385⟩,⟨Z1245,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1245,Z1245⟩,⟨Z2041,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z2041,Z2041⟩,⟨Z2885,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u80 80),Z2885,Z2885⟩⟩,⟨⟨(R Z612 u80 80),(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1423,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1423,Z1423⟩,⟨Z2197,(zp true [35,37,41] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨Z3433,(zp false [9,27,39] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 41 4 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1000,(zp true [7,38,55] [] 0 0 (by decide)),Z1000,Z1000⟩,⟨Z1656,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1656,Z1656⟩,⟨bk113.1.1.2.1.2.2,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z284 78),(zp true [11,35] [32] 0 0 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),(R u78 Z284 78)⟩,⟨Z1135,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1135,Z1135⟩,⟨Z1884,(R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u124 124),Z1884,Z1884⟩,⟨(R u118 bk113.2.2.1.2.1 118),(zp false [5,17,20] [] 0 0 (by decide)),(R u118 bk113.2.2.1.2.1 118),(R u118 bk113.2.2.1.2.1 118)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R Z1306 u81 81),(zp true [14,26,37] [] 0 0 (by decide)),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨Z2059,(zp true [28,31,38] [] 0 0 (by decide)),Z2059,Z2059⟩,⟨(R u127 bk107.2.2.2.1.1 127),(zp false [6,23,39] [] 0 0 (by decide)),(R u127 bk107.2.2.2.1.1 127),(R u127 bk107.2.2.2.1.1 127)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,19,25] [] 0 0 (by decide)) u90 90),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1461 u90 90) u124 124),(zp true [19,26,35] [] 0 0 (by decide)),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨bk107.2.1.1.1.1,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3496,(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z172,(zb 47 5 (by decide)),(zp false [17,27,54] [] 0 0 (by decide)),Z172⟩,⟨Z1023,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z1023,Z1023⟩,⟨Z1755,(R (R (zp true [22,25,31] [] 0 0 (by decide)) u87 87) u90 90),Z1755,Z1755⟩,⟨bk113.1.2.1.2.2.2,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z320,(zp true [14,47] [32] 0 1 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),Z320⟩,⟨Z1169,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1169,Z1169⟩,⟨Z1939,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1939,Z1939⟩,⟨(R u126 (R u118 Z2777 118) 126),(zp false [5,20,51] [] 0 0 (by decide)),(R u126 (R u118 Z2777 118) 126),(R u126 (R u118 Z2777 118) 126)⟩⟩,⟨⟨Z500,(zp true [31,55] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1323,(zp true [14,31,47] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2082,(zp true [28,38,41] [] 0 0 (by decide)),Z2082,Z2082⟩,⟨(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R (R u127 (R Z3262 u111 111) 127) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1503,(R (zp true [19,47,59] [] 0 0 (by decide)) u124 124),Z1503,Z1503⟩,⟨bk43.2.1.2.2.1.2,(R (R (zp false [3,15] [46] 0 0 (by decide)) u16 16) u80 80),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3547,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 26 2 (by decide)),(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R (R Z773 u80 80) u111 111),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1519,(R (zp true [21,22,31] [] 0 0 (by decide)) u87 87),Z1519,Z1519⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [5,15] [40] 1 0 (by decide)) u16 16) u80 80),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z177,(zb 51 5 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),Z177⟩,⟨Z1028,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z1028,Z1028⟩,⟨Z1772,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),Z1772,Z1772⟩,⟨bk113.2.1.1.1.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z335,(R (zp true [19,25] [32] 0 0 (by decide)) u90 90),(zp false [24,27,33] [] 0 0 (by decide)),Z335⟩,⟨Z1203,(zp true [11,41,55] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨(R Z1966 u54 54),(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2797,(zp false [5,23,33] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [35,55] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1329,(zp true [14,35,41] [] 0 0 (by decide)),Z1329,Z1329⟩,⟨Z2087,(zp true [28,41,55] [] 0 0 (by decide)),Z2087,Z2087⟩,⟨(R u64 Z3284 64),(R (R (zp false [9,15,57] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 33 1 (by decide)),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.2.1.1⟩,⟨(R Z932 u81 81),(zp true [7,26,55] [] 0 0 (by decide)),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1574,(zp true [21,26,28] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk109.1.2.1.2.2.2,(R (R (zp false [15,23] [46] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z193,(zb 59 4 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),Z193⟩,⟨Z1056,(R (zp true [11,22,47] [] 0 0 (by decide)) u87 87),Z1056,Z1056⟩,⟨bk107.1.2.1.1.1,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z365,(R (zp true [21,59] [32] 0 0 (by decide)) u124 124),(zp false [27,33,39] [] 0 0 (by decide)),Z365⟩,⟨Z1222,(zp true [14,21,41] [] 0 0 (by decide)),Z1222,Z1222⟩,⟨Z2017,(zp true [26,28,41] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨(R u64 Z2858 64),(zp false [5,33,39] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1403,Z1403⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [31,38,41] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z3392,(zp false [9,23,24] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 37 3 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z989,(zp true [7,35,37] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R u127 Z1614 127),(zp true [21,31,35] [] 0 0 (by decide)),(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(zp false [17,57] [40] 1 0 (by decide)),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z251,(zp true [7,47] [32] 0 1 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),Z251⟩,⟨Z1103,(zp true [11,26,41] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1863,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u87 87) u124 124),Z1863,Z1863⟩,⟨Z2667,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z2667,Z2667⟩⟩,⟨⟨Z395,(R (zp true [25,37] [32] 0 1 (by decide)) u90 90),Z395,Z395⟩,⟨(R Z1250 u87 87),(R (zp true [14,25,31] [] 0 0 (by decide)) u90 90),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R Z2048 u111 111),(zp true [26,38,41] [] 0 0 (by decide)),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [6,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z617 u80 80),(zp true [7,14,26] [] 0 0 (by decide)),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1428,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1428,Z1428⟩,⟨(R Z2206 u110 110),(zp true [35,38,55] [] 0 0 (by decide)),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3460,(zp false [9,30,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 42 4 (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1005,(zp true [7,47,55] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨(R (R Z1677 u80 80) u128 128),(zp true [21,38,47] [] 0 0 (by decide)),(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,⟨bk113.1.2.1.1.2.2,(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z289,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(zp false [20,39,51] [] 0 0 (by decide)),Z289⟩,⟨Z1142,(zp true [11,31,47] [] 0 0 (by decide)),Z1142,Z1142⟩,⟨Z1889,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1889,Z1889⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,17,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z455,(zp true [28,37] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1312,(zp true [14,28,31] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2064,(zp true [28,35,37] [] 0 0 (by decide)),Z2064,Z2064⟩,⟨(R u64 Z3057 64),(zp false [6,27,39] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u78 Z705 78),(zp true [7,19,55] [] 0 0 (by decide)),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1466,(zp true [19,28,47] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3506,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 28 1 (by decide)),(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,25,26] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1530,(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),Z1530,Z1530⟩,⟨bk107.2.1.1.2.2.1,(zp false [5,24] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z181,(zb 55 1 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),Z181⟩,⟨Z1032,(zp true [11,21,28] [] 0 0 (by decide)),Z1032,Z1032⟩,⟨Z1780,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1780,Z1780⟩,⟨bk49.2.1.2.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨Z348,(zp true [19,47] [32] 0 1 (by decide)),(zp false [24,29,39] [] 0 0 (by decide)),Z348⟩,⟨Z1207,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1207,Z1207⟩,⟨(R u118 Z1972 118),(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u127 Z2815 127),(zp false [5,24,27] [] 0 0 (by decide)),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1374,(zp true [14,37,38] [] 0 0 (by decide)),Z1374,Z1374⟩,⟨Z2091,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),Z2091,Z2091⟩,⟨Z3325,(zp false [9,17,27] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 33 5 (by decide)),(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.2.1.2.2⟩,⟨Z941,(zp true [7,28,37] [] 0 0 (by decide)),Z941,Z941⟩,⟨Z1580,(zp true [21,26,38] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [15,33] [40] 0 0 (by decide)) u16 16) u80 80),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z218,(m.conC 7 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),Z218⟩,⟨Z1076,(R (zp true [11,25,28] [] 0 0 (by decide)) u90 90),Z1076,Z1076⟩,⟨Z1840,(R (zp true [22,35,37] [] 0 0 (by decide)) u87 87),Z1840,Z1840⟩,⟨Z2645,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),Z2645,Z2645⟩⟩,⟨⟨(R Z375 u16 16),(R (zp true [22,31] [32] 0 1 (by decide)) u87 87),(zp false [27,51,54] [] 0 0 (by decide)),(R Z375 u16 16)⟩,⟨Z1227,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1227,Z1227⟩,⟨Z2022,(zp true [26,31,37] [] 0 0 (by decide)),Z2022,Z2022⟩,⟨(R u118 Z2869 118),(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R Z591 u16 16),(zp true [7,11,31] [] 0 0 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1414,(zp true [19,21,28] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [31,41,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3397,(zp false [9,24,27] [] 0 0 (by decide)),Z3397,Z3397⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 38 2 (by decide)),(zp false [17,20,27] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z993,(zp true [7,37,38] [] 0 0 (by decide)),Z993,Z993⟩,⟨(R u64 Z1629 64),(zp true [21,31,47] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk49.1.1.2.1.2.2,(zp false [24,27] [40] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R Z269 u14 14),(zp true [11,21] [32] 0 1 (by decide)),(zp false [20,27,30] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1112,(zp true [11,28,31] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1874,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1874,Z1874⟩,⟨(R Z2676 u124 124),(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z402,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),Z402,Z402⟩,⟨Z1254,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1254,Z1254⟩,⟨Z2052,(zp true [26,41,55] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨(R Z2968 u62 62),(zp false [6,18,54] [] 0 0 (by decide)),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [7,14,38] [] 0 0 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1432,(R (zp true [19,25,35] [] 0 0 (by decide)) u90 90),Z1432,Z1432⟩,⟨bk43.1.2.2.2.1.1,(zp true [35,47,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3465,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z152,(m.conC 4 (by decide)),(zp false [17,24,54] [] 0 0 (by decide)),Z152⟩,⟨Z1016,(R (zp true [11,14,25] [] 0 0 (by decide)) u90 90),Z1016,Z1016⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [21,41,55] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z296,(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(zp false [23,24,57] [] 0 0 (by decide)),Z296⟩,⟨Z1154,(zp true [11,35,38] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [25,31,35] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨(R u126 (R u118 Z2769 118) 126),(zp false [5,20,23] [] 0 0 (by decide)),(R u126 (R u118 Z2769 118) 126),(R u126 (R u118 Z2769 118) 126)⟩⟩,⟨⟨Z479,(zp true [28,55] [32] 0 1 (by decide)),Z479,Z479⟩,⟨Z1316,(zp true [14,28,47] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2068,(zp true [28,35,55] [] 0 0 (by decide)),Z2068,Z2068⟩,⟨Z3076,(zp false [6,29,39] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),(zp true [7,21,31] [] 0 0 (by decide)),(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨Z1475,(zp true [19,31,55] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨Z2242,(zp true [41,47,55] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3536,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 0 (by decide)),(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.2.2.1⟩,⟨Z894,(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),Z894,Z894⟩,⟨(R u126 Z1554 126),(R (zp true [21,25,26] [] 0 0 (by decide)) u90 90),(R u126 Z1554 126),(R u126 Z1554 126)⟩,⟨bk45.1.2.2.1.2.2,(zp false [6,29] [40] 1 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨Z185,(zb 57 3 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),Z185⟩,⟨Z1036,(zp true [11,21,38] [] 0 0 (by decide)),Z1036,Z1036⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [22,26,59] [] 0 0 (by decide)) u87 87) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z352 u87 87),(zp true [21,28] [32] 0 1 (by decide)),(zp false [24,33,51] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1211,(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),Z1211,Z1211⟩,⟨(R u118 Z1979 118),(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u127 Z2830 127),(zp false [5,27,39] [] 0 0 (by decide)),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨bk107.1.1.2.1.1,(zp true [41,47] [32] 0 1 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1384,(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),Z1384,Z1384⟩,⟨Z2095,(zp true [31,35,47] [] 0 0 (by decide)),Z2095,Z2095⟩,⟨Z3339,(zp false [9,17,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 35 0 (by decide)),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.1⟩,⟨Z970,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z970,Z970⟩,⟨Z1589,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (R (zp false [15,51] [40] 1 0 (by decide)) u16 16) u80 80),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(zp false [20,23,27] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨(R Z1093 u81 81),(R (zp true [11,25,38] [] 0 0 (by decide)) u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1847,(R (zp true [22,37,41] [] 0 0 (by decide)) u87 87),Z1847,Z1847⟩,⟨Z2650,(zp false [5,6,29] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z380,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(zp false [29,39,51] [] 0 0 (by decide)),Z380⟩,⟨Z1242,(R (zp true [14,22,35] [] 0 0 (by decide)) u87 87),Z1242,Z1242⟩,⟨Z2032,(zp true [26,35,41] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨(R u118 Z2878 118),(R (R (zp false [6,15,24] [] 0 0 (by decide)) u16 16) u80 80),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z605,(zp true [7,11,41] [] 0 0 (by decide)),Z605,Z605⟩,⟨Z1420,(zp true [19,21,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨Z2177,(R (zp true [31,47,59] [] 0 0 (by decide)) u124 124),Z2177,Z2177⟩,⟨Z3413,(zp false [9,24,39] [] 0 0 (by decide)),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 41 0 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z997,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z997,Z997⟩,⟨(R Z1646 u16 16),(zp true [21,35,41] [] 0 0 (by decide)),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk113.1.1.1.2.2.1,(zp false [29,39] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨(R u78 Z275 78),(zp true [11,28] [32] 0 1 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),(R u78 Z275 78)⟩,⟨(R u118 Z1131 118),(zp true [11,28,41] [] 0 0 (by decide)),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1880,(R (zp true [25,26,41] [] 0 0 (by decide)) u90 90),Z1880,Z1880⟩,⟨(R Z2680 u124 124),(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z406,(zp true [26,28] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R (R Z1302 u81 81) u90 90),(zp true [14,26,28] [] 0 0 (by decide)),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2056,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z2056,Z2056⟩,⟨(R (R Z2996 u90 90) u124 124),(zp false [6,20,54] [] 0 0 (by decide)),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1447,(R (zp true [19,25,47] [] 0 0 (by decide)) u90 90),Z1447,Z1447⟩,⟨(R u43 Z2225 43),(zp true [37,38,55] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3491,(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z161,(zb 47 3 (by decide)),(zp false [17,27,33] [] 0 0 (by decide)),Z161⟩,⟨Z1020,(zp true [11,14,38] [] 0 0 (by decide)),Z1020,Z1020⟩,⟨Z1748,(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),Z1748,Z1748⟩,⟨bk49.1.2.1.1.2.2,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z308,(zp true [14,35] [32] 0 1 (by decide)),(zp false [23,27,57] [] 0 0 (by decide)),Z308⟩,⟨Z1161,(zp true [11,37,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨bk109.1.1.2.1.2,(R (zp true [25,31,47] [] 0 0 (by decide)) u90 90),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u126 (R u118 Z2774 118) 126),(zp false [5,20,30] [] 0 0 (by decide)),(R u126 (R u118 Z2774 118) 126),(R u126 (R u118 Z2774 118) 126)⟩⟩,⟨⟨(R u78 Z492 78),(zp true [31,38] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1320,(zp true [14,31,37] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨Z2079,(zp true [28,37,47] [] 0 0 (by decide)),Z2079,Z2079⟩,⟨(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(zp false [6,33,51] [] 0 0 (by decide)),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z746 u16 16),(zp true [7,21,47] [] 0 0 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1493,(zp true [19,35,47] [] 0 0 (by decide)),Z1493,Z1493⟩,⟨bk43.2.1.2.1.1,(zp false [3,9] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3543,(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(zb 31 4 (by decide)),(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80),Z35⟩,⟨Z908,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z908,Z908⟩,⟨(R u126 (R u78 Z1561 78) 126),(R (zp true [21,25,38] [] 0 0 (by decide)) u90 90),(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,⟨bk45.1.2.1.2.2.1,(R (R (zp false [15,20] [40] 0 0 (by decide)) u16 16) u80 80),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z189,(zb 59 1 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z189⟩,⟨Z1040,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z1040,Z1040⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z357,(zp true [21,47] [32] 0 0 (by decide)),(zp false [27,29,39] [] 0 0 (by decide)),Z357⟩,⟨Z1217,(zp true [14,21,31] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨(R u118 Z1988 118),(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2847,(zp false [5,29,39] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1392,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1392,Z1392⟩,⟨Z2099,(zp true [31,37,41] [] 0 0 (by decide)),Z2099,Z2099⟩,⟨Z3363,(zp false [9,20,27] [] 0 0 (by decide)),Z3363,Z3363⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 35 5 (by decide)),(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.2.2⟩,⟨(R (R Z984 u81 81) u87 87),(zp true [7,31,41] [] 0 0 (by decide)),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u127 Z1605 127),(zp true [21,28,41] [] 0 0 (by decide)),(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u64 Z2449 64),(zp false [17,24] [40] 1 0 (by decide)),(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,35] [32] 0 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1097,(R (R (zp true [11,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1097,Z1097⟩,⟨Z1856,(R (zp true [22,38,47] [] 0 0 (by decide)) u87 87),Z1856,Z1856⟩,⟨Z2654,(zp false [5,9,23] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z386,(R (zp true [25,28] [32] 0 1 (by decide)) u90 90),(zp false [39,51,57] [] 0 0 (by decide)),Z386⟩,⟨Z1246,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1246,Z1246⟩,⟨(R Z2043 u111 111),(zp true [26,37,41] [] 0 0 (by decide)),(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2891 u128 128),(R (R (zp false [6,15,33] [] 0 0 (by decide)) u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z613 u80 80),(zp true [7,14,19] [] 0 0 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1424,(R (R (zp true [19,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1424,Z1424⟩,⟨Z2201,(zp true [35,37,47] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z3434,(zp false [9,27,57] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 41 5 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1001,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1001,Z1001⟩,⟨Z1662,(zp true [21,37,47] [] 0 0 (by decide)),Z1662,Z1662⟩,⟨bk113.1.1.2.2.1,(zp false [3,5,20] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z285,(zp true [11,37] [32] 0 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z285⟩,⟨(R u118 Z1136 118),(zp true [11,31,35] [] 0 0 (by decide)),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z1885,(R (zp true [25,28,31] [] 0 0 (by decide)) u90 90),Z1885,Z1885⟩,⟨(R u118 bk113.2.2.1.1.2.1 118),(zp false [5,17,23] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.2.1 118),(R u118 bk113.2.2.1.1.2.1 118)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [26,55] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1308,(zp true [14,26,41] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2060,(zp true [28,31,41] [] 0 0 (by decide)),Z2060,Z2060⟩,⟨bk107.2.2.1.2.2.2,(zp false [6,23,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,19,31] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R (R Z1462 u90 90) u124 124),(zp true [19,26,55] [] 0 0 (by decide)),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨bk107.1.2.2.2.1.1,(zp true [37,47,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3498,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z173,(zb 48 1 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),Z173⟩,⟨Z1024,(zp true [11,19,21] [] 0 0 (by decide)),Z1024,Z1024⟩,⟨Z1756,(R (R (zp true [22,25,35] [] 0 0 (by decide)) u87 87) u90 90),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.1,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z328,(zp true [14,55] [32] 0 1 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),Z328⟩,⟨Z1172,(zp true [11,38,41] [] 0 0 (by decide)),Z1172,Z1172⟩,⟨Z1943,(R (zp true [25,35,38] [] 0 0 (by decide)) u90 90),Z1943,Z1943⟩,⟨(R u126 (R u118 Z2778 118) 126),(zp false [5,20,57] [] 0 0 (by decide)),(R u126 (R u118 Z2778 118) 126),(R u126 (R u118 Z2778 118) 126)⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1324,(zp true [14,31,55] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2083,(zp true [28,38,47] [] 0 0 (by decide)),Z2083,Z2083⟩,⟨(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (zp false [9,15,24] [] 0 0 (by decide)) u16 16) u80 80),(R u127 (R (R Z3263 u111 111) u125 125) 127),(R u127 (R (R Z3263 u111 111) u125 125) 127)⟩⟩,⟨⟨Z750,(R (zp true [7,22,26] [] 0 0 (by decide)) u87 87),Z750,Z750⟩,⟨Z1506,(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),Z1506,Z1506⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,17] [40] 1 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3564,(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 3 (by decide)),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.1.2.1⟩,⟨(R (R Z774 u80 80) u111 111),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1520,(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),Z1520,Z1520⟩,⟨bk107.2.1.2.1.1,(zp false [5,17] [40] 1 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z178,(m.conC 3 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),Z178⟩,⟨Z1029,(R (zp true [11,21,22] [] 0 0 (by decide)) u87 87),Z1029,Z1029⟩,⟨Z1775,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z341,(R (zp true [19,25] [32] 0 1 (by decide)) u90 90),(zp false [24,27,39] [] 0 0 (by decide)),Z341⟩,⟨Z1204,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1204,Z1204⟩,⟨(R Z1967 u54 54),(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨(R Z2809 u63 63),(zp false [5,23,39] [] 0 0 (by decide)),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1330,(zp true [14,35,47] [] 0 0 (by decide)),Z1330,Z1330⟩,⟨Z2088,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z2088,Z2088⟩,⟨Z3317,(zp false [9,17,20] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 33 2 (by decide)),(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.2.1.2.1⟩,⟨(R (R Z933 u81 81) u90 90),(R (zp true [7,26,59] [] 0 0 (by decide)) u124 124),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1575,(zp true [21,26,31] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [15,29] [40] 1 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 59 5 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1057,(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),Z1057,Z1057⟩,⟨Z1833,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1833,Z1833⟩,⟨Z2626,(zp false [3,33,51] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z366,(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(zp false [27,33,51] [] 0 0 (by decide)),Z366⟩,⟨Z1223,(zp true [14,21,47] [] 0 0 (by decide)),Z1223,Z1223⟩,⟨Z2018,(zp true [26,28,47] [] 0 0 (by decide)),Z2018,Z2018⟩,⟨(R u64 Z2860 64),(zp false [5,39,51] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,11,25] [] 0 0 (by decide)) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1410,(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),Z1410,Z1410⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [31,38,47] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3393,(zp false [9,23,27] [] 0 0 (by decide)),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z87,(zb 37 5 (by decide)),(zp false [17,18,51] [] 0 0 (by decide)),Z87⟩,⟨Z990,(zp true [7,35,41] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R u127 Z1617 127),(zp true [21,31,37] [] 0 0 (by decide)),(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(zp false [18,29] [40] 1 0 (by decide)),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z260,(zp true [7,55] [32] 0 1 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),Z260⟩,⟨Z1106,(zp true [11,26,47] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1866,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z1866,Z1866⟩,⟨Z2670,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2670,Z2670⟩⟩,⟨⟨Z398,(R (zp true [25,38] [32] 0 1 (by decide)) u90 90),Z398,Z398⟩,⟨(R Z1251 u87 87),(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨Z2049,(zp true [26,38,47] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2942 u125 125),(zp false [6,17,29] [] 0 0 (by decide)),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z618,(zp true [7,14,31] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1429,(R (zp true [19,25,26] [] 0 0 (by decide)) u90 90),Z1429,Z1429⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3462,(zp false [9,39,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 42 5 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1007,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1007,Z1007⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [21,38,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u113 (R Z2521 u81 81) 113),(zp false [3,6,23] [] 0 0 (by decide)),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u78 Z290 78),(zp true [14,19] [32] 0 1 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),(R u78 Z290 78)⟩,⟨Z1149,(zp true [11,31,55] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨Z1890,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1890,Z1890⟩,⟨(R u126 (R u118 Z2762 118) 126),(zp false [5,17,51] [] 0 0 (by decide)),(R u126 (R u118 Z2762 118) 126),(R u126 (R u118 Z2762 118) 126)⟩⟩,⟨⟨Z459,(zp true [28,38] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1313,(zp true [14,28,35] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2065,(zp true [28,35,38] [] 0 0 (by decide)),Z2065,Z2065⟩,⟨(R u64 Z3063 64),(zp false [6,27,51] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u78 Z714 78),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1467,(zp true [19,28,55] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.1.2.1.2.2.1,(zp true [38,47,55] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3517,(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 28 2 (by decide)),(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R u78 Z1548 78),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R Z2294 u124 124),(zp false [5,29] [40] 1 0 (by decide)),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨Z182,(zb 55 3 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),Z182⟩,⟨Z1033,(zp true [11,21,31] [] 0 0 (by decide)),Z1033,Z1033⟩,⟨Z1781,(R (zp true [22,26,41] [] 0 0 (by decide)) u87 87),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z349 u87 87),(zp true [19,55] [32] 0 1 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1208,(zp true [14,19,21] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z1973,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z1973,Z1973⟩,⟨(R u127 Z2818 127),(zp false [5,24,29] [] 0 0 (by decide)),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [38,47] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1381,(zp true [14,37,41] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2092,(zp true [31,35,37] [] 0 0 (by decide)),Z2092,Z2092⟩,⟨Z3326,(zp false [9,17,29] [] 0 0 (by decide)),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 34 0 (by decide)),(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.2.2.1.1⟩,⟨Z953,(zp true [7,28,41] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1583,(zp true [21,26,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [15,33] [40] 1 0 (by decide)) u16 16) u80 80),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 6 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨(R (R Z1089 u81 81) u87 87),(R (zp true [11,25,31] [] 0 0 (by decide)) u90 90),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1841,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1841,Z1841⟩,⟨Z2646,(zp false [5,6,20] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(zp false [29,33,39] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨Z1238,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1238,Z1238⟩,⟨Z2025,(zp true [26,31,47] [] 0 0 (by decide)),Z2025,Z2025⟩,⟨(R u118 Z2870 118),(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨Z593,(zp true [7,11,35] [] 0 0 (by decide)),Z593,Z593⟩,⟨Z1416,(zp true [19,21,31] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨Z2155,(zp true [31,41,55] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z3399,(zp false [9,24,29] [] 0 0 (by decide)),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 38 3 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨Z994,(zp true [7,37,41] [] 0 0 (by decide)),Z994,Z994⟩,⟨(R u64 Z1638 64),(zp true [21,31,55] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.2.1.1.1,(zp false [24,27] [40] 1 0 (by decide)),bk49.1.2.1.1.1,bk49.1.2.1.1.1⟩⟩,⟨⟨Z270,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(zp false [20,27,33] [] 0 0 (by decide)),Z270⟩,⟨Z1124,(zp true [11,28,35] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨Z1876,(R (zp true [25,26,31] [] 0 0 (by decide)) u90 90),Z1876,Z1876⟩,⟨Z2677,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),Z2677,Z2677⟩⟩,⟨⟨(R Z403 u80 80),(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1255,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1255,Z1255⟩,⟨Z2053,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z2053,Z2053⟩,⟨(R Z2971 u62 62),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,14,41] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1433,(R (zp true [19,25,37] [] 0 0 (by decide)) u90 90),Z1433,Z1433⟩,⟨bk43.1.2.1.2.2.2,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3467,(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z158,(zb 47 0 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),Z158⟩,⟨Z1017,(zp true [11,14,31] [] 0 0 (by decide)),Z1017,Z1017⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.1.2.1,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z300,(zp true [14,26] [32] 0 1 (by decide)),(zp false [23,27,29] [] 0 0 (by decide)),Z300⟩,⟨Z1155,(zp true [11,35,41] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [25,31,37] [] 0 0 (by decide)) u90 90),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨(R u126 (R u118 Z2771 118) 126),(zp false [5,20,24] [] 0 0 (by decide)),(R u126 (R u118 Z2771 118) 126),(R u126 (R u118 Z2771 118) 126)⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1317,(zp true [14,28,55] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2069,(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),Z2069,Z2069⟩,⟨(R u126 (R u118 Z3202 118) 126),(zp false [6,29,51] [] 0 0 (by decide)),(R u126 (R u118 Z3202 118) 126),(R u126 (R u118 Z3202 118) 126)⟩⟩,⟨⟨(R (R u78 Z722 78) u110 110),(zp true [7,21,37] [] 0 0 (by decide)),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨Z1487,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1487,Z1487⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨Z3538,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 31 1 (by decide)),(R (R (zp false [15,24,39] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.2.1.2⟩,⟨Z901,(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),Z901,Z901⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (zp true [21,25,28] [] 0 0 (by decide)) u90 90),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,⟨bk45.2.1.1.1.2.2,(zp false [9,17] [40] 1 0 (by decide)),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩⟩,⟨⟨Z186,(zb 57 4 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),Z186⟩,⟨Z1037,(zp true [11,21,41] [] 0 0 (by decide)),Z1037,Z1037⟩,⟨bk43.1.1.2.2.2.1,(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z353,(zp true [21,31] [32] 0 1 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z353⟩,⟨Z1212,(R (zp true [14,21,25] [] 0 0 (by decide)) u90 90),Z1212,Z1212⟩,⟨(R u118 Z1981 118),(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R Z2836 u87 87),(zp false [5,27,51] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [41,55] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1385,(zp true [14,38,41] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2096,(zp true [31,35,55] [] 0 0 (by decide)),Z2096,Z2096⟩,⟨Z3351,(zp false [9,18,23] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 35 1 (by decide)),(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.1.2.2⟩,⟨Z971,(zp true [7,31,35] [] 0 0 (by decide)),Z971,Z971⟩,⟨Z1599,(zp true [21,28,31] [] 0 0 (by decide)),Z1599,Z1599⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [15,54] [40] 1 0 (by decide)) u16 16) u80 80),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(zp false [20,23,29] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨(R (R Z1094 u81 81) u87 87),(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z1849,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1849,Z1849⟩,⟨Z2651,(zp false [5,6,39] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z382,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(zp false [29,39,54] [] 0 0 (by decide)),Z382⟩,⟨Z1243,(R (zp true [14,22,37] [] 0 0 (by decide)) u87 87),Z1243,Z1243⟩,⟨Z2035,(zp true [26,35,47] [] 0 0 (by decide)),Z2035,Z2035⟩,⟨(R u118 Z2879 118),(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u80 80),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z607,(zp true [7,11,47] [] 0 0 (by decide)),Z607,Z607⟩,⟨Z1421,(zp true [19,21,47] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨Z2178,(R (zp true [31,55,59] [] 0 0 (by decide)) u124 124),Z2178,Z2178⟩,⟨Z3418,(zp false [9,24,57] [] 0 0 (by decide)),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 41 1 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z998,(zp true [7,38,41] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1652,(zp true [21,35,47] [] 0 0 (by decide)),Z1652,Z1652⟩,⟨bk113.1.1.1.2.2.2,(zp false [33,51] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z281 78),(zp true [11,31] [32] 0 1 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),(R u78 Z281 78)⟩,⟨Z1132,(zp true [11,28,47] [] 0 0 (by decide)),Z1132,Z1132⟩,⟨Z1881,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1881,Z1881⟩,⟨Z2681,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u80 80),Z2681,Z2681⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [26,31] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R (R Z1304 u81 81) u90 90),(zp true [14,26,31] [] 0 0 (by decide)),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨Z2057,(zp true [28,31,35] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2999,(zp false [6,23,27] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,19,21] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1456,(R (zp true [19,25,55] [] 0 0 (by decide)) u90 90),Z1456,Z1456⟩,⟨bk107.1.2.2.2.2.1,(zp true [37,41,47] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3493,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z163,(zb 47 4 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),Z163⟩,⟨Z1021,(zp true [11,14,41] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1749,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z1749,Z1749⟩,⟨(R u118 bk113.1.2.2.1.1 118),(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u80 80),(R u118 bk113.1.2.2.1.1 118),(R u118 bk113.1.2.2.1.1 118)⟩⟩,⟨⟨Z309,(zp true [14,37] [32] 0 1 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z309⟩,⟨Z1164,(zp true [11,37,41] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [25,31,55] [] 0 0 (by decide)) u90 90),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u126 (R u118 Z2775 118) 126),(zp false [5,20,33] [] 0 0 (by decide)),(R u126 (R u118 Z2775 118) 126),(R u126 (R u118 Z2775 118) 126)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [31,41] [32] 0 1 (by decide)),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1321,(zp true [14,31,38] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2080,(zp true [28,37,55] [] 0 0 (by decide)),Z2080,Z2080⟩,⟨(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),(zp true [7,21,55] [] 0 0 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1494,(zp true [19,37,55] [] 0 0 (by decide)),Z1494,Z1494⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [3,15] [40] 0 0 (by decide)) u16 16) u80 80),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3545,(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.1.2,(zb 31 5 (by decide)),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.2.1.2⟩,⟨Z921,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z921,Z921⟩,⟨(R u126 (R u78 Z1565 78) 126),(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 59 2 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),Z190⟩,⟨Z1041,(R (R (zp true [11,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1041,Z1041⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z359,(zp true [21,47] [32] 0 1 (by decide)),(zp false [27,29,51] [] 0 0 (by decide)),Z359⟩,⟨Z1218,(zp true [14,21,35] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨(R Z1991 u110 110),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1991 u110 110),(R Z1991 u110 110)⟩,⟨(R u64 Z2848 64),(zp false [5,29,51] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z559,(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),Z559,Z559⟩,⟨Z1393,(zp true [14,41,55] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨Z2101,(zp true [31,37,47] [] 0 0 (by decide)),Z2101,Z2101⟩,⟨Z3372,(zp false [9,20,33] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 37 0 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R (R Z985 u81 81) u87 87),(zp true [7,31,47] [] 0 0 (by decide)),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u127 Z1608 127),(zp true [21,28,47] [] 0 0 (by decide)),(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R Z2457 u16 16),(zp false [17,27] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zp true [7,37] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1098,(zp true [11,26,31] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1858,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1858,Z1858⟩,⟨Z2660,(zp false [5,9,24] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z389,(R (zp true [25,31] [32] 0 1 (by decide)) u90 90),Z389,Z389⟩,⟨Z1247,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1247,Z1247⟩,⟨(R Z2044 u111 111),(zp true [26,37,47] [] 0 0 (by decide)),(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2893,(R (R (zp false [6,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z614 u80 80),(zp true [7,14,21] [] 0 0 (by decide)),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1425,(R (zp true [19,22,38] [] 0 0 (by decide)) u87 87),Z1425,Z1425⟩,⟨(R Z2202 u110 110),(zp true [35,37,55] [] 0 0 (by decide)),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z3436,(zp false [9,29,33] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 42 0 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1002,(zp true [7,41,47] [] 0 0 (by decide)),Z1002,Z1002⟩,⟨(R Z1673 u128 128),(zp true [21,37,55] [] 0 0 (by decide)),(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z286,(zp true [11,38] [32] 0 1 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),Z286⟩,⟨(R u118 Z1137 118),(zp true [11,31,37] [] 0 0 (by decide)),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1886,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1886,Z1886⟩,⟨(R u118 bk113.2.2.1.1.1 118),(zp false [5,17,24] [] 0 0 (by decide)),(R u118 bk113.2.2.1.1.1 118),(R u118 bk113.2.2.1.1.1 118)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1309,(zp true [14,26,47] [] 0 0 (by decide)),Z1309,Z1309⟩,⟨Z2061,(zp true [28,31,47] [] 0 0 (by decide)),Z2061,Z2061⟩,⟨(R u127 bk107.2.2.2.2.2.2 127),(zp false [6,24,39] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.2 127),(R u127 bk107.2.2.2.2.2.2 127)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,19,37] [] 0 0 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1463 u90 90) u124 124),(zp true [19,28,35] [] 0 0 (by decide)),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨bk107.1.2.2.1.2.1,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3500,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z174,(zb 48 4 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),Z174⟩,⟨Z1025,(R (zp true [11,19,25] [] 0 0 (by decide)) u90 90),Z1025,Z1025⟩,⟨Z1768,(R (R (zp true [22,25,37] [] 0 0 (by decide)) u87 87) u90 90),Z1768,Z1768⟩,⟨(R u118 bk113.1.2.2.2.2.1 118),(zp false [3,17,18] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.2.1 118),(R u118 bk113.1.2.2.2.2.1 118)⟩⟩,⟨⟨Z330,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(zp false [23,29,57] [] 0 0 (by decide)),Z330⟩,⟨Z1173,(zp true [11,38,55] [] 0 0 (by decide)),Z1173,Z1173⟩,⟨Z1956,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1956,Z1956⟩,⟨(R u126 (R u118 Z2780 118) 126),(zp false [5,23,24] [] 0 0 (by decide)),(R u126 (R u118 Z2780 118) 126),(R u126 (R u118 Z2780 118) 126)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [35,37] [32] 0 1 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1325,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1325,Z1325⟩,⟨Z2084,(zp true [28,38,55] [] 0 0 (by decide)),Z2084,Z2084⟩,⟨(R u64 Z3281 64),(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z764,(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),Z764,Z764⟩,⟨(R Z1514 u125 125),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,29] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3569,(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 4 (by decide)),(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.1.2.1⟩,⟨(R (R Z775 u80 80) u111 111),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1521,(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),Z1521,Z1521⟩,⟨bk107.2.1.2.2.2.1,(zp false [5,20] [40] 1 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z179,(zb 54 5 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),Z179⟩,⟨Z1030,(R (zp true [11,21,25] [] 0 0 (by decide)) u90 90),Z1030,Z1030⟩,⟨Z1778,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u90 90) u124 124),Z1778,Z1778⟩,⟨bk113.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z344,(zp true [19,31] [32] 0 1 (by decide)),(zp false [24,27,54] [] 0 0 (by decide)),Z344⟩,⟨Z1205,(zp true [11,47,55] [] 0 0 (by decide)),Z1205,Z1205⟩,⟨(R Z1968 u54 54),(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2810,(zp false [5,23,51] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [37,47] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1360,(zp true [14,35,55] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨Z2089,(zp true [28,47,55] [] 0 0 (by decide)),Z2089,Z2089⟩,⟨Z3319,(zp false [9,17,23] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 33 3 (by decide)),(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.2.2.2⟩,⟨(R (R Z934 u81 81) u90 90),(zp true [7,28,31] [] 0 0 (by decide)),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1577,(zp true [21,26,35] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [15,30] [40] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 0 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1065,(R (R (zp true [11,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1065,Z1065⟩,⟨Z1837,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z1837,Z1837⟩,⟨Z2628,(zp false [3,39,57] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z369,(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),(zp false [27,33,57] [] 0 0 (by decide)),Z369⟩,⟨Z1224,(zp true [14,21,55] [] 0 0 (by decide)),Z1224,Z1224⟩,⟨Z2020,(zp true [26,28,55] [] 0 0 (by decide)),Z2020,Z2020⟩,⟨(R Z2863 u54 54),(R (R (zp false [6,9,15] [] 0 0 (by decide)) u16 16) u80 80),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨Z589,(zp true [7,11,26] [] 0 0 (by decide)),Z589,Z589⟩,⟨Z1411,(R (zp true [19,21,25] [] 0 0 (by decide)) u90 90),Z1411,Z1411⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp true [31,38,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3394,(zp false [9,23,29] [] 0 0 (by decide)),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z88,(zb 38 0 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),Z88⟩,⟨Z991,(zp true [7,35,47] [] 0 0 (by decide)),Z991,Z991⟩,⟨(R Z1619 u87 87),(zp true [21,31,38] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R (R (R Z2486 u80 80) u111 111) u128 128),(zp false [23,27] [40] 1 0 (by decide)),(R (R (R Z2486 u80 80) u111 111) u128 128),(R (R (R Z2486 u80 80) u111 111) u128 128)⟩⟩,⟨⟨Z263,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),(zp false [20,24,57] [] 0 0 (by decide)),Z263⟩,⟨Z1107,(zp true [11,26,55] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1867,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u124 124),Z1867,Z1867⟩,⟨Z2673,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2673,Z2673⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u87 87),(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨Z2050,(zp true [26,38,55] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2946,(zp false [6,18,29] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk45.1.1.2.1.1,(zp true [7,14,35] [] 0 0 (by decide)),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨Z1430,(R (zp true [19,25,28] [] 0 0 (by decide)) u90 90),Z1430,Z1430⟩,⟨bk43.1.2.2.2.1.2,(zp true [35,41,55] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z3463,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,(zb 44 0 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),Z139⟩,⟨Z1008,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z1008,Z1008⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨Z2522,(zp false [3,6,29] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u78 Z291 78),(zp true [14,21] [32] 0 1 (by decide)),(zp false [23,24,39] [] 0 0 (by decide)),(R u78 Z291 78)⟩,⟨Z1151,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1151,Z1151⟩,⟨bk45.1.1.2.2.1,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u118 Z2764 118),(zp false [5,17,57] [] 0 0 (by decide)),(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z469,(zp true [28,41] [32] 0 1 (by decide)),Z469,Z469⟩,⟨Z1314,(zp true [14,28,37] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2066,(zp true [28,35,41] [] 0 0 (by decide)),Z2066,Z2066⟩,⟨(R u64 Z3065 64),(zp false [6,27,54] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),(R (zp true [7,21,25] [] 0 0 (by decide)) u90 90),(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨Z1471,(zp true [19,31,35] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3519,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 3 (by decide)),(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.1.2.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,25,31] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R u126 Z1549 126),(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨bk45.1.2.2.2.2.2,(zp false [5,57] [40] 1 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z183,(m.conC 9 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),Z183⟩,⟨Z1034,(zp true [11,21,35] [] 0 0 (by decide)),Z1034,Z1034⟩,⟨Z1782,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(zp false [3,20,27] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z350 u87 87),(R (zp true [21,25] [32] 0 1 (by decide)) u90 90),(zp false [24,29,57] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1209,(R (zp true [14,19,25] [] 0 0 (by decide)) u90 90),Z1209,Z1209⟩,⟨(R u118 Z1975 118),(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u127 Z2821 127),(zp false [5,24,57] [] 0 0 (by decide)),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [38,55] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1382,(zp true [14,37,47] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨Z2093,(zp true [31,35,38] [] 0 0 (by decide)),Z2093,Z2093⟩,⟨Z3335,(zp false [9,17,30] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 34 4 (by decide)),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.1.2.1⟩,⟨Z954,(zp true [7,28,47] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1584,(zp true [21,26,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [15,33] [46] 0 0 (by decide)) u16 16) u80 80),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zp true [7,11] [32] 0 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨(R (R Z1090 u81 81) u87 87),(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1843,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1843,Z1843⟩,⟨Z2647,(zp false [5,6,23] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(zp false [29,33,51] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨Z1239,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1239,Z1239⟩,⟨Z2026,(zp true [26,31,55] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2873,(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z594,(zp true [7,11,37] [] 0 0 (by decide)),Z594,Z594⟩,⟨Z1417,(zp true [19,21,35] [] 0 0 (by decide)),Z1417,Z1417⟩,⟨Z2175,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),Z2175,Z2175⟩,⟨Z3403,(zp false [9,24,30] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 38 4 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z995,(zp true [7,37,47] [] 0 0 (by decide)),Z995,Z995⟩,⟨(R u64 Z1640 64),(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2505 49),(zp false [24,57] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z272 u14 14),(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(zp false [20,27,51] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R u118 Z1125 118),(zp true [11,28,37] [] 0 0 (by decide)),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1877,(R (zp true [25,26,35] [] 0 0 (by decide)) u90 90),Z1877,Z1877⟩,⟨(R Z2678 u124 124),(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1266,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1266,Z1266⟩,⟨Z2054,(zp true [26,47,55] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨(R u126 Z2978 126),(zp false [6,20,39] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,14,47] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1444,(R (zp true [19,25,38] [] 0 0 (by decide)) u90 90),Z1444,Z1444⟩,⟨bk43.1.2.1.2.2.1,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3488,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z159,(zb 47 1 (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),Z159⟩,⟨Z1018,(zp true [11,14,35] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1731,(zp true [21,47,55] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk49.1.2.2.2.2.2,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z305,(zp true [14,28] [32] 0 1 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),Z305⟩,⟨Z1158,(zp true [11,35,55] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨bk45.1.2.1.1.1,(R (zp true [25,31,38] [] 0 0 (by decide)) u90 90),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u118 Z2772 118),(zp false [5,20,27] [] 0 0 (by decide)),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R u78 Z486 78),(zp true [31,35] [32] 0 1 (by decide)),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1318,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1318,Z1318⟩,⟨Z2076,(zp true [28,37,38] [] 0 0 (by decide)),Z2076,Z2076⟩,⟨(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(zp false [6,29,54] [] 0 0 (by decide)),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),(zp true [7,21,38] [] 0 0 (by decide)),(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨Z1488,(zp true [19,35,37] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3540,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 31 2 (by decide)),(R (R (zp false [15,24,57] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.1.1⟩,⟨Z906,(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),Z906,Z906⟩,⟨(R u78 Z1559 78),(R (zp true [21,25,31] [] 0 0 (by decide)) u90 90),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z187,(m.conC 2 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),Z187⟩,⟨Z1038,(zp true [11,21,47] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1807,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1807,Z1807⟩,⟨bk113.2.1.2.1.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z354,(zp true [21,41] [32] 0 1 (by decide)),(zp false [24,39,57] [] 0 0 (by decide)),Z354⟩,⟨Z1215,(zp true [14,21,26] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨Z1982,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z1982,Z1982⟩,⟨Z2840,(zp false [5,27,57] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1387,(zp true [14,38,47] [] 0 0 (by decide)),Z1387,Z1387⟩,⟨Z2097,(R (zp true [31,35,59] [] 0 0 (by decide)) u124 124),Z2097,Z2097⟩,⟨Z3352,(zp false [9,20,23] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 35 2 (by decide)),(R (R (zp false [15,39,51] [] 0 0 (by decide)) u16 16) u80 80),bk65.1.2.1.2.1.1⟩,⟨Z972,(zp true [7,31,37] [] 0 0 (by decide)),Z972,Z972⟩,⟨Z1601,(zp true [21,28,35] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2435,(zp false [17,18] [40] 1 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [7,28] [32] 0 1 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1095,(R (zp true [11,25,47] [] 0 0 (by decide)) u90 90),Z1095,Z1095⟩,⟨Z1850,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z1850,Z1850⟩,⟨Z2652,(R (R (zp false [5,9,15] [] 0 0 (by decide)) u16 16) u80 80),Z2652,Z2652⟩⟩,⟨⟨Z383,(R (R (zp true [22,59] [32] 0 1 (by decide)) u87 87) u124 124),(zp false [29,51,54] [] 0 0 (by decide)),Z383⟩,⟨Z1244,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1244,Z1244⟩,⟨Z2038,(zp true [26,35,55] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨(R u118 Z2882 118),(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z611,(zp true [7,11,55] [] 0 0 (by decide)),Z611,Z611⟩,⟨Z1422,(zp true [19,21,55] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨Z2179,(zp true [35,37,38] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z3432,(zp false [9,27,29] [] 0 0 (by decide)),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 41 3 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z999,(zp true [7,38,47] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1653,(zp true [21,35,55] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨(R u78 Z282 78),(zp true [11,35] [16] 0 0 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨(R u118 Z1134 118),(zp true [11,28,55] [] 0 0 (by decide)),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1882,(R (zp true [25,26,55] [] 0 0 (by decide)) u90 90),Z1882,Z1882⟩,⟨bk49.2.2.1.2.1,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z429,(zp true [26,38] [32] 0 1 (by decide)),Z429,Z429⟩,⟨(R (R Z1305 u81 81) u90 90),(zp true [14,26,35] [] 0 0 (by decide)),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨Z2058,(zp true [28,31,37] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨bk43.2.2.2.1.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,19,22] [] 0 0 (by decide)) u87 87),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1460 u90 90),(R (R (zp true [19,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨bk107.1.2.2.2.1.2,(zp true [37,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3495,(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z164,(m.conC 10 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),Z164⟩,⟨Z1022,(zp true [11,14,55] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1754,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u90 90),Z1754,Z1754⟩,⟨bk113.1.2.2.1.2.1,(R (R (zp false [3,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z310,(zp true [14,38] [32] 0 1 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),Z310⟩,⟨Z1167,(zp true [11,37,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨bk109.1.2.1.1.1,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u90 90) u124 124),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u118 Z2776 118),(zp false [5,20,39] [] 0 0 (by decide)),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [31,47] [32] 0 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1322,(zp true [14,31,41] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨Z2081,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z2081,Z2081⟩,⟨(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u111 111) u125 125) 127) u128 128)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1495,(zp true [19,47,55] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk43.2.1.2.2.2.2,(R (R (zp false [3,15] [40] 1 0 (by decide)) u16 16) u80 80),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3546,(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.2.1.2.2.1,(m.conC 11 (by decide)),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u80 80),bk1.1.2.1.2.2.1⟩,⟨(R (R Z930 u81 81) u90 90),(zp true [7,26,31] [] 0 0 (by decide)),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1572,(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),Z1572,Z1572⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [15,23] [40] 0 0 (by decide)) u16 16) u80 80),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z191,(m.conC 8 (by decide)),(zp false [18,24,39] [] 0 0 (by decide)),Z191⟩,⟨Z1042,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z1042,Z1042⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [22,31,37] [] 0 0 (by decide)) u87 87),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z360,(zp true [21,55] [32] 0 1 (by decide)),(zp false [27,29,54] [] 0 0 (by decide)),Z360⟩,⟨Z1220,(zp true [14,21,37] [] 0 0 (by decide)),Z1220,Z1220⟩,⟨Z1996,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u90 90) u124 124),Z1996,Z1996⟩,⟨(R u64 Z2849 64),(zp false [5,29,54] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z565,(zp true [7,11,14] [] 0 0 (by decide)),Z565,Z565⟩,⟨Z1397,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1397,Z1397⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp true [31,37,55] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3373,(zp false [9,20,51] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 37 1 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R Z986 u81 81),(zp true [7,31,55] [] 0 0 (by decide)),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1610,(zp true [21,28,55] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R (R (R Z2482 u110 110) u111 111) u128 128),(zp false [17,29] [40] 1 0 (by decide)),(R (R (R Z2482 u110 110) u111 111) u128 128),(R (R (R Z2482 u110 110) u111 111) u128 128)⟩⟩,⟨⟨Z244,(zp true [7,38] [32] 0 1 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),Z244⟩,⟨Z1100,(zp true [11,26,35] [] 0 0 (by decide)),Z1100,Z1100⟩,⟨Z1859,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u87 87) u124 124),Z1859,Z1859⟩,⟨Z2664,(zp false [5,9,27] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨Z391,(R (zp true [25,35] [16] 0 0 (by decide)) u90 90),Z391,Z391⟩,⟨(R Z1248 u87 87),(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R Z2046 u111 111),(zp true [26,37,55] [] 0 0 (by decide)),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [6,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z615,(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),Z615,Z615⟩,⟨Z1426,(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),Z1426,Z1426⟩,⟨(R Z2203 u110 110),(zp true [35,38,41] [] 0 0 (by decide)),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3437,(zp false [9,29,39] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 42 2 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1003,(zp true [7,41,55] [] 0 0 (by decide)),Z1003,Z1003⟩,⟨(R (R Z1674 u80 80) u128 128),(R (zp true [21,37,59] [] 0 0 (by decide)) u124 124),(R (R Z1674 u80 80) u128 128),(R (R Z1674 u80 80) u128 128)⟩,⟨bk113.1.2.1.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u78 Z287 78),(zp true [11,47] [32] 0 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),(R u78 Z287 78)⟩,⟨(R u118 Z1139 118),(zp true [11,31,38] [] 0 0 (by decide)),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1887,(R (zp true [25,28,37] [] 0 0 (by decide)) u90 90),Z1887,Z1887⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,17,27] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.2,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.2.2.1.2.2,bk65.2.2.2.1.2.2⟩,⟨Z1310,(zp true [14,26,55] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2062,(zp true [28,31,55] [] 0 0 (by decide)),Z2062,Z2062⟩,⟨(R u127 bk107.2.2.2.2.2.1 127),(zp false [6,24,54] [] 0 0 (by decide)),(R u127 bk107.2.2.2.2.2.1 127),(R u127 bk107.2.2.2.2.2.1 127)⟩⟩,⟨⟨(R u78 Z702 78),(zp true [7,19,38] [] 0 0 (by decide)),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1464 u124 124),(zp true [19,28,37] [] 0 0 (by decide)),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3501,(R (R (zp false [15,18,24] [] 0 0 (by decide)) u16 16) u80 80),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z175,(zb 51 1 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),Z175⟩,⟨Z1026,(zp true [11,19,31] [] 0 0 (by decide)),Z1026,Z1026⟩,⟨Z1769,(R (R (zp true [22,25,38] [] 0 0 (by decide)) u87 87) u90 90),Z1769,Z1769⟩,⟨(R u118 bk113.1.2.2.2.1 118),(zp false [3,17,20] [] 0 0 (by decide)),(R u118 bk113.1.2.2.2.1 118),(R u118 bk113.1.2.2.2.1 118)⟩⟩,⟨⟨Z331,(zp true [19,21] [32] 0 1 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),Z331⟩,⟨Z1201,(R (zp true [11,38,59] [] 0 0 (by decide)) u124 124),Z1201,Z1201⟩,⟨(R Z1964 u54 54),(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 Z2783 118),(zp false [5,23,27] [] 0 0 (by decide)),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z512,(zp true [35,38] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1326,(zp true [14,35,37] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2085,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z2085,Z2085⟩,⟨(R u64 Z3282 64),(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z767,(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),Z767,Z767⟩,⟨(R Z1516 u125 125),(R (zp true [21,22,26] [] 0 0 (by decide)) u87 87),(R Z1516 u125 125),(R Z1516 u125 125)⟩,⟨bk43.2.2.1.1.1,(zp false [3,51] [40] 1 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3572,(R (R (zp false [15,23,24] [] 0 0 (by decide)) u16 16) u80 80),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
