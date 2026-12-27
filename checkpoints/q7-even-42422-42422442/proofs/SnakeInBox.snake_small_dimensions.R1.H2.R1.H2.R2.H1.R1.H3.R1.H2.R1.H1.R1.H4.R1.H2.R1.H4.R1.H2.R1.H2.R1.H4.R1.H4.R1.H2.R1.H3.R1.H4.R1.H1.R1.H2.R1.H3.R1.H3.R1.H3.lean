import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s33212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 1062957271447273532) (lf 57349)) (node (lf 101716168319113) (lf 1144001175226843166) (lf 101716168319113) (lf 101716168319113)) (node (lf 8657575997) (lf 918839885421969472) (lf 8657575997) (lf 8657575997)) (node (lf 7315726437) (lf 9002893891570336563214) (lf 7315726437) (lf 7315726437))) (node (node (lf 13490004101) (lf 3342691) (lf 13490004101) (lf 13490004101)) (node (lf 61026184060943) (lf 9371729708147047514152) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107668971721) (lf 116008006680590) (lf 128107668971721) (lf 128107668971721)) (node (lf 1941613) (lf 7674638258362913259556) (lf 1941613) (lf 1941613))) (node (node (lf 14295408787) (lf 900812295390167080) (lf 14295408787) (lf 14295408787)) (node (lf 8929061901273685835922) (lf 9371783753541599313964) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 129757338239036) (lf 123709085573321) (lf 123709085573321)) (node (lf 7852679219) (lf 1071947978161750054) (lf 7852679219) (lf 7852679219))) (node (node (lf 88253503491431971867082756) (lf 1008918477656555596) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105565532897448) (lf 1008911876090232884) (lf 105565532897448) (lf 105565532897448)) (node (lf 2056413) (lf 9002812823478508863496) (lf 2056413) (lf 2056413)) (node (lf 114852675792889672121417788) (lf 1044931877553012784) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597575) (lf 3522875) (lf 1099009158747635772) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 7527136360068471586846) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1613893) (lf 1144019866925105216) (lf 1613893) (lf 1613893)) (node (lf 15906676901) (lf 747678906030800916) (lf 15906676901) (lf 15906676901))) (node (node (lf 1417355) (lf 3285391) (lf 1417355) (lf 1417355)) (node (lf 131403519221927) (lf 7600923341861002149928) (lf 131403519221927) (lf 131403519221927)) (node (lf 8634004080183119200394) (lf 1044957720103157796) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826438324271) (lf 90164114718756) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12416376981) (lf 918841538044854318) (lf 12416376981) (lf 12416376981)) (node (lf 64325255864341) (lf 954857687324721196) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 1099008066416705644) (lf 134705007206549) (lf 134705007206549)) (node (lf 112434676543674628493180980) (lf 7674638261661448142890) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88859811120682653817520134) (lf 123158389555296) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35738222026805) (lf 139646433427508) (lf 35738222026805) (lf 35738222026805)) (node (lf 8389369941) (lf 8707745983091911983112) (lf 8389369941) (lf 8389369941)) (node (lf 70927023808609) (lf 8707800048277673082928) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 9445795923012080205892) (lf 11074084997)) (node (lf 1417261) (lf 9371864810638310735902) (lf 1417261) (lf 1417261)) (node (lf 8412670172895966150788) (lf 112158508515404) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 1071938082557100052) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198828687) (lf 3416479) (lf 113811198828687) (lf 113811198828687)) (node (lf 3288719401) (lf 8265069178910537269288) (lf 3288719401) (lf 3288719401)) (node (lf 130306960629957) (lf 116009885745194) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040714415) (lf 8707800041680603316260) (lf 16040714415) (lf 16040714415))) (node (node (lf 1269899) (lf 13087211572) (lf 1269899) (lf 1269899)) (node (lf 93696104730989123407855654) (lf 9371783754641110941742) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777815) (lf 7231862342004387381256) (lf 1777815) (lf 1777815)) (node (lf 16577781943) (lf 1098971775351881770) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338833174565) (lf 9371702681051725103134) (lf 31338833174565) (lf 31338833174565)) (node (lf 35738356244511) (lf 927841587118587958) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843297) (lf 738668408375377934) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 97860696113202) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208302727) (lf 3359063) (lf 11208302727) (lf 11208302727)) (node (lf 15906218155) (lf 7084324435803647606824) (lf 15906218155) (lf 15906218155)) (node (lf 57729796874249) (lf 1004392885984198664) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638012073) (lf 9002758795676143108132) (lf 15638012073) (lf 15638012073))) (node (node (lf 663601) (lf 878301993499017246) (lf 663601) (lf 663601)) (node (lf 1466419) (lf 9371729710346070769708) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125265038) (lf 1062972119417978928) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906709713) (lf 6567833615037838524454) (lf 15906709713) (lf 15906709713))) (node (node (lf 999886538786652302) (lf 918841539252813888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35737953558581) (lf 9371954891426951331886) (lf 35737953558581) (lf 35737953558581)) (node (lf 8120967257) (lf 765686707604766728) (lf 8120967257) (lf 8120967257)) (node (lf 8523833459) (lf 9003074050948594499626) (lf 8523833459) (lf 8523833459))) (node (node (lf 57728186064937) (lf 7084333437505344225310) (lf 57728186064937) (lf 57728186064937)) (node (lf 69823216672799) (lf 927843786141843514) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925349) (lf 9445525677347623534606) (lf 1925349) (lf 1925349)) (node (lf 3326245) (lf 1098979471933292600) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 90119) (lf 3424565) (lf 1044949469739221052) (lf 90119)) (node (lf 128105521225897) (lf 8264961087021922041886) (lf 128105521225897) (lf 128105521225897)) (node (lf 96718788228421268288241712) (lf 927847084408291392) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 7852630117) (lf 9003056021156922195982) (lf 7852630117) (lf 7852630117))) (node (node (lf 2885804043) (lf 3260777) (lf 2885804043) (lf 2885804043)) (node (lf 34637770743823) (lf 92367030222888) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769540) (lf 950352989795991572) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13429788191944845590604) (lf 9445525689442251440164) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1237015) (lf 927848737165393964) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 7822284272944942678060) (lf 64325255864371) (lf 64325255864371)) (node (lf 15101206733) (lf 134155384815676) (lf 15101206733) (lf 15101206733)) (node (lf 16443662515) (lf 1098969576328642598) (lf 16443662515) (lf 16443662515))) (node (node (lf 88255274414894044026257412) (lf 954876383787122766) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064487979) (lf 109959484866612) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728715) (lf 9445561702846107680776) (lf 1728715) (lf 1728715)) (node (lf 115457138711704186634747998) (lf 1153018270220517424) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1335443) (lf 3211583) (lf 1099005860212703294) (lf 1335443)) (node (lf 102816082665643) (lf 864777997927317534) (lf 102816082665643) (lf 102816082665643)) (node (lf 97926681115943859833552900) (lf 8265069196502723313736) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 8707655917696434176020) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1679533) (lf 3277173) (lf 1679533) (lf 1679533)) (node (lf 131403384971407) (lf 864783495753891880) (lf 131403384971407) (lf 131403384971407)) (node (lf 59929625468997) (lf 1153037514090479652) (lf 59929625468997) (lf 59929625468997)) (node (lf 13503584176538450182190) (lf 1062939679261163556) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 14564139157) (lf 1008913530592428078) (lf 14564139157) (lf 14564139157)) (node (lf 64324987297813) (lf 94566322470956) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406036) (lf 6051171642093026263048) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134706416615636) (lf 9445525692740786323498) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 127005338443943) (lf 13087244408) (lf 127005338443943) (lf 127005338443943)) (node (lf 68723570860085) (lf 9371783759039157452854) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843421) (lf 9002947931467330224136) (lf 1843421) (lf 1843421)) (node (lf 70926889590849) (lf 9003056039848619868208) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1613957) (lf 3490121) (lf 9445777915210640457808) (lf 1613957)) (node (lf 33538124898341) (lf 8265096195010743402526) (lf 33538124898341) (lf 33538124898341)) (node (lf 15503794375) (lf 9371954909019137376334) (lf 15503794375) (lf 15503794375)) (node (lf 9076870068535266164902) (lf 1153002877057744916) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 927837191354310794) (lf 3359103) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4362477609) (lf 1008898683830009896) (lf 4362477609) (lf 4362477609)) (node (lf 8707854109071898132676) (lf 1062965521945559082) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9372022478413690945710) (lf 8781695104366632828964) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 12550660251) (lf 927848737836482614) (lf 12550660251) (lf 12550660251)) (node (lf 101717107957911) (lf 8265006131814288850990) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827015) (lf 8781388844198808289288) (lf 1827015) (lf 1827015)) (node (lf 70926621122617) (lf 1098971775351898154) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 26940786663433) (lf 6862963501421172195358) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823350956087) (lf 1008906380411404342) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764496) (lf 9445471634152094990350) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3293449) (lf 1062947375842574386) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 13355835527) (lf 13355835527)) (node (lf 15906218149) (lf 774711503206318120) (lf 15906218149) (lf 15906218149)) (node (lf 99135754527527676485877768) (lf 1004403881100640264) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7315742763) (lf 765702100633337892) (lf 7315742763) (lf 7315742763))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 92484965266054652776169490) (lf 900814488306352172) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412365) (lf 1153044112099770418) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906513073) (lf 9445525690541763067942) (lf 15906513073) (lf 15906513073))) (node (node (lf 794689) (lf 1008911880586788928) (lf 794689) (lf 794689)) (node (lf 66524279136297) (lf 837769590141796404) (lf 66524279136297) (lf 66524279136297)) (node (lf 1777877) (lf 8707628889501600137224) (lf 1777877) (lf 1777877)) (node (lf 17114816699) (lf 9445831937515448074282) (lf 17114816699) (lf 17114816699))) (node (node (lf 101716168335525) (lf 783713204634501150) (lf 101716168335525) (lf 101716168335525)) (node (lf 35738356260921) (lf 9371954898024021098554) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925351) (lf 9002839848374808018958) (lf 1925351) (lf 1925351)) (node (lf 3260711) (lf 9445777902016500924472) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 1153035862406725692) (lf 1106053)) (node (lf 8560118009301034123428) (lf 7084387480700872769566) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 17181450424) (lf 954868682172563520) (lf 17181450424) (lf 17181450424)) (node (lf 7852564517) (lf 6493992585651732906004) (lf 7852564517) (lf 7852564517))) (node (node (lf 1269899) (lf 3195245) (lf 1269899) (lf 1269899)) (node (lf 61027123585063) (lf 8264961092519480180776) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262142083443769480) (lf 950356289404665892) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429788191944442740780) (lf 9445534696641506197540) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 1237127) (lf 1008913530458210348) (lf 1237127) (lf 1237127)) (node (lf 29140480991253) (lf 7822320301741961707564) (lf 29140480991253) (lf 29140480991253)) (node (lf 1745107) (lf 140752454680636) (lf 1745107) (lf 1745107)) (node (lf 2007157) (lf 9445777892120896274470) (lf 2007157) (lf 2007157))) (node (node (lf 8412490009117514285188) (lf 1144027568137027662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 102816351084699) (lf 1144027563506122804) (lf 102816351084699) (lf 102816351084699)) (node (lf 1663131) (lf 1044909887320457224) (lf 1663131) (lf 1663131)) (node (lf 1153061709118619870) (lf 1098975073886781488) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 1099009158747635774) (lf 1409359877)) (node (lf 129205167038635) (lf 8265042151815214858270) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 9371954905720602493000) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047274567) (lf 9445534687845413175316) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301854223) (lf 3424633) (lf 5301854223) (lf 5301854223)) (node (lf 8781442908838841073806) (lf 8265042157312772997160) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027432139) (lf 116009617293350) (lf 14027432139) (lf 14027432139)) (node (lf 17114718443) (lf 1062939679261179940) (lf 17114718443) (lf 17114718443))) (node (node (lf 118759605059732) (lf 100066497314868) (lf 118759605059732) (lf 118759605059732)) (node (lf 31339772796967) (lf 864786790262145070) (lf 31339772796967) (lf 31339772796967)) (node (lf 974919) (lf 9002650693891923230728) (lf 974919) (lf 974919)) (node (lf 8523817079) (lf 8707691958588081111082) (lf 8523817079) (lf 8523817079))) (node (node (lf 127005875298439) (lf 6715371534432717832222) (lf 127005875298439) (lf 127005875298439)) (node (lf 68723839311917) (lf 8265006136212335362102) (lf 68723839311917) (lf 68723839311917)) (node (lf 794719) (lf 9445777875628221857800) (lf 794719) (lf 794719)) (node (lf 17249067201) (lf 9003083061446384140336) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1105927) (lf 3408207) (lf 9445795942803289505896) (lf 1105927)) (node (lf 59926672416805) (lf 1008893186271871006) (lf 59926672416805) (lf 59926672416805)) (node (lf 15503777927) (lf 1008922873085821012) (lf 15503777927) (lf 15503777927)) (node (lf 13282128667113555558440) (lf 9445831925420820168724) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3288457225) (lf 3473791) (lf 3288457225) (lf 3288457225)) (node (lf 11879702701) (lf 1144006672785571880) (lf 11879702701) (lf 11879702701)) (node (lf 100948774286038799349235726) (lf 1153037514493132842) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960177) (lf 9003074047650059616292) (lf 16040960177) (lf 16040960177))) (node (node (lf 1810581) (lf 878307492936286266) (lf 1810581) (lf 1810581)) (node (lf 100617327796375) (lf 9371846805035894243374) (lf 100617327796375) (lf 100617327796375)) (node (lf 1630359) (lf 747672308961034248) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950943288) (lf 8707746001783609655338) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 57727112241161) (lf 7600833264370896437278) (lf 57727112241161) (lf 57727112241161)) (node (lf 34638576148527) (lf 1144014369366966326) (lf 34638576148527) (lf 34638576148527)) (node (lf 843877) (lf 765690006005432334) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 101159230996536) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 34637904994347) (lf 6862972514117985091624) (lf 34637904994347) (lf 34637904994347)) (node (lf 128107132035271) (lf 1004417075240370184) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 8707628904894762926116) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013756563) (lf 1008895937332641822) (lf 12013756563) (lf 12013756563)) (node (lf 92487031319406406267060242) (lf 1144008871808237612) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6510223439) (lf 14965784636) (lf 6510223439) (lf 6510223439)) (node (lf 17248690353) (lf 828753594928267302) (lf 17248690353) (lf 17248690353))) (node (node (lf 417827) (lf 107215269625920) (lf 417827) (lf 417827)) (node (lf 66524816023593) (lf 1008906378532012084) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 7231916385199915925512) (lf 1007709) (lf 1007709)) (node (lf 68727732084845) (lf 828759092486406192) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 97318121824393) (lf 864777994169122846) (lf 97318121824393) (lf 97318121824393)) (node (lf 35738356228145) (lf 8265042170506912530496) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990891) (lf 936826793187835918) (lf 1990891) (lf 1990891)) (node (lf 3195179) (lf 114354578505788) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1153049056546455612) (lf 1597573)) (node (lf 8560118009301034107016) (lf 837756400163045406) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 565315) (lf 1008911877969543232) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 8707601874500905631764) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476787339) (lf 3162479) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 8264979106917989695528) (lf 97318524510375) (lf 97318524510375)) (node (lf 13893214411) (lf 122606552842276) (lf 13893214411) (lf 13893214411)) (node (lf 15906676909) (lf 8707691955289546227748) (lf 15906676909) (lf 15906676909))) (node (node (lf 10671546503) (lf 107213927448620) (lf 10671546503) (lf 10671546503)) (node (lf 33538930286613) (lf 8265060173910305767468) (lf 33538930286613) (lf 33538930286613)) (node (lf 1744981) (lf 1153044113307729988) (lf 1744981) (lf 1744981)) (node (lf 68727597867093) (lf 6789194546121779052586) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 30239724216359) (lf 1144030866671910996) (lf 30239724216359) (lf 30239724216359)) (node (lf 137451504287898) (lf 123153356161076) (lf 137451504287898) (lf 137451504287898)) (node (lf 6510321749) (lf 1152996279987961864) (lf 6510321749) (lf 6510321749)) (node (lf 2105473) (lf 8707746005082144538672) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 9002947964452679057476) (lf 4630683653)) (node (lf 8633913991695816810658) (lf 7822338308443889827870) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8412670172896167502018) (lf 8265096220299510841420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6912794663) (lf 882786895388966932) (lf 6912794663) (lf 6912794663))) (node (node (lf 113811198697611) (lf 3187075) (lf 113811198697611) (lf 113811198697611)) (node (lf 1450033) (lf 8265060171711282511912) (lf 1450033) (lf 1450033)) (node (lf 130306155323589) (lf 950357389318963242) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911055) (lf 7674728330355460833316) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269787) (lf 113262784528436) (lf 1269787) (lf 1269787)) (node (lf 34638307680295) (lf 7822239238048180518958) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 6272631650169745866760) (lf 1777875) (lf 1777875)) (node (lf 17114783987) (lf 936842186350624810) (lf 17114783987) (lf 17114783987))) (node (node (lf 8486322021408760414342) (lf 7600815249972386922526) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11658900736126696767532) (lf 8265042165009354391606) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 1843423) (lf 6125057700878335901710) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 8560118010396182773810) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4764803079) (lf 3391829) (lf 4764803079) (lf 4764803079)) (node (lf 11879686315) (lf 1144001175227432990) (lf 11879686315) (lf 11879686315)) (node (lf 57729259986953) (lf 1144037459111116896) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257865) (lf 747687702258040868) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219407) (lf 878296495940796446) (lf 5436219407) (lf 5436219407)) (node (lf 11879686313) (lf 7600842279266732589100) (lf 11879686313) (lf 11879686313)) (node (lf 131405532717199) (lf 122607358165040) (lf 131405532717199) (lf 131405532717199)) (node (lf 17248936145) (lf 6494019617145101828134) (lf 17248936145) (lf 17248936145))) (node (node (lf 86441664369572064459407374) (lf 107214866939962) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1107986675685277846) (lf 927837189072076846) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 6510288981) (lf 8781397851398063046664) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 9445669807928862441514) (lf 2056315) (lf 2056315))) (node (node (lf 31338833158153) (lf 774706005648179230) (lf 31338833158153) (lf 31338833158153)) (node (lf 69823216705583) (lf 864793391090106426) (lf 69823216705583) (lf 69823216705583)) (node (lf 942183) (lf 792711603769704462) (lf 942183) (lf 942183)) (node (lf 3195173) (lf 1062950674377441336) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11342520455) (lf 3514795) (lf 11342520455) (lf 11342520455)) (node (lf 26941189316623) (lf 7600842277067709333544) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107132035269) (lf 1098994316682887176) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943787) (lf 6789194542823244169252) (lf 16040943787) (lf 16040943787))) (node (node (lf 10182981059645083369476) (lf 107212987924510) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 837769598262853778) (lf 7084387488397454164012) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223433) (lf 122609505796156) (lf 6510223433) (lf 6510223433)) (node (lf 1153052362329948336) (lf 882796790993616934) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1466531) (lf 927851487487967304) (lf 1466531) (lf 1466531)) (node (lf 106115288719529) (lf 102262903357492) (lf 106115288719529) (lf 106115288719529)) (node (lf 104576584825608356753915930) (lf 9002803816279254106120) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329366077) (lf 9445561724836340236336) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 128104447402121) (lf 954849988058710046) (lf 128104447402121) (lf 128104447402121)) (node (lf 35738222010417) (lf 7600977398250670227520) (lf 35738222010417) (lf 35738222010417)) (node (lf 1990819) (lf 1098956382189092878) (lf 1990819) (lf 1990819)) (node (lf 3457327) (lf 134148203724860) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 1071964470836232252) (lf 90117)) (node (lf 128105521160357) (lf 6863008537417445982238) (lf 128105521160357) (lf 128105521160357)) (node (lf 4362543153) (lf 9371864829330008408128) (lf 4362543153) (lf 4362543153)) (node (lf 7852597349) (lf 8707800029585975410702) (lf 7852597349) (lf 7852597349))) (node (node (lf 13490266249) (lf 3178857) (lf 13490266249) (lf 13490266249)) (node (lf 34637770743847) (lf 864783491727261736) (lf 34637770743847) (lf 34637770743847)) (node (lf 119311039013001) (lf 122605076447246) (lf 119311039013001) (lf 119311039013001)) (node (lf 68726792478765) (lf 8560081973902582349860) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 1220741) (lf 927848736896958504) (lf 1220741) (lf 1220741)) (node (lf 33538930286643) (lf 7379562415175108132908) (lf 33538930286643) (lf 33538930286643)) (node (lf 14027448521) (lf 130856044576828) (lf 14027448521) (lf 14027448521)) (node (lf 111830139851395719213236274) (lf 1098969576328626214) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 88255274414894044227608610) (lf 1008918479804039244) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1531963) (lf 105561169854516) (lf 1531963) (lf 1531963)) (node (lf 1810587) (lf 828737102253850632) (lf 1810587) (lf 1810587)) (node (lf 114852675792886373586534460) (lf 1062946276330930224) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 1204363) (lf 3178813) (lf 1153052355081388092) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 7600923336363444011038) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 46734412161093) (lf 8265060189303468556360) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 9445498659048394145812) (lf 16443547845) (lf 16443547845))) (node (node (lf 1679499) (lf 3342703) (lf 1679499) (lf 1679499)) (node (lf 131403519221903) (lf 7822284270745919422504) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 1062965521542905892) (lf 1679437) (lf 1679437)) (node (lf 61029808201775) (lf 882795691481989156) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12416376969) (lf 927848737299611694) (lf 12416376969) (lf 12416376969)) (node (lf 33538661720085) (lf 1008900882584829996) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 1153051261139943532) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 8560081977201117233194) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 88859811120685952352403462) (lf 1144037461594194016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738222026797) (lf 139646433460276) (lf 35738222026797) (lf 35738222026797)) (node (lf 8389369933) (lf 8560226073697495678984) (lf 8389369933) (lf 8389369933)) (node (lf 70927023808577) (lf 9002947953457562779696) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 13221568645) (lf 3375433) (lf 9445804930211334963268) (lf 13221568645)) (node (lf 26941055131685) (lf 927828392710619166) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630279) (lf 1144026463994871884) (lf 1630279) (lf 1630279)) (node (lf 16040911015) (lf 1098959680723976212) (lf 16040911015) (lf 16040911015))) (node (node (lf 783713206178758790) (lf 3441021) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362477615) (lf 9371873823335123632168) (lf 4362477615) (lf 4362477615)) (node (lf 14832738501) (lf 950367284923760682) (lf 14832738501) (lf 14832738501)) (node (lf 140203773485231) (lf 9002947946860493013028) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1532059) (lf 10939760692) (lf 1532059) (lf 1532059)) (node (lf 93696104730989123407855638) (lf 7379562416274619760686) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 7674584199774221926408) (lf 1728711) (lf 1728711)) (node (lf 1144050111280365750) (lf 1153014971685634090) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 22542605918217) (lf 6420241643651337650206) (lf 22542605918217) (lf 22542605918217)) (node (lf 69823350956091) (lf 8265096208204882935862) (lf 69823350956091) (lf 69823350956091)) (node (lf 8657838161) (lf 7674584203072756809742) (lf 8657838161) (lf 8657838161)) (node (lf 3350935) (lf 1062947375842558002) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3408215) (lf 13355786375) (lf 13355786375)) (node (lf 11879686309) (lf 7822194198753371848744) (lf 11879686309) (lf 11879686309)) (node (lf 57730333745161) (lf 1004393985495842824) (lf 57730333745161) (lf 57730333745161)) (node (lf 1049465172316979368) (lf 9445480653445977653284) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1204243) (lf 878304192522305566) (lf 1204243) (lf 1204243)) (node (lf 32439284441139) (lf 819749693805723692) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092016033906830) (lf 1098994319367241776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906709681) (lf 792724797909237798) (lf 15906709681) (lf 15906709681))) (node (node (lf 532511) (lf 927847087293972544) (lf 532511) (lf 532511)) (node (lf 31339772813353) (lf 95665834098734) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901705) (lf 7231889363602151653384) (lf 8120901705) (lf 8120901705)) (node (lf 8523833403) (lf 9445795908718429044778) (lf 8523833403) (lf 8523833403))) (node (node (lf 57727649128457) (lf 7379481342685233922078) (lf 57727649128457) (lf 57727649128457)) (node (lf 69823216607263) (lf 8265096210403906191418) (lf 69823216607263) (lf 69823216607263)) (node (lf 1990885) (lf 6789203537927871021070) (lf 1990885) (lf 1990885)) (node (lf 3162407) (lf 9445615772429915291704) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 1062963868517138492) (lf 155655)) (node (lf 128104984289417) (lf 819742001653530654) (lf 128104984289417) (lf 128104984289417)) (node (lf 141300197695665) (lf 927847084676726848) (lf 141300197695665) (lf 141300197695665)) (node (lf 7315693637) (lf 9003074035555431710734) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885902347) (lf 3309929) (lf 2885902347) (lf 2885902347)) (node (lf 61027123585067) (lf 92367298658344) (lf 61027123585067) (lf 61027123585067)) (node (lf 7969930299079227113608) (lf 1004393987374891044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13429788191944845590572) (lf 6789203550022498926628) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3691241495) (lf 954857689941966892) (lf 3691241495) (lf 3691241495)) (node (lf 33538661834789) (lf 8265006130714777223212) (lf 33538661834789) (lf 33538661834789)) (node (lf 15101206729) (lf 140746078969916) (lf 15101206729) (lf 15101206729)) (node (lf 16577880243) (lf 9445615762534310641702) (lf 16577880243) (lf 16577880243))) (node (node (lf 125905692598437) (lf 1008919579315667022) (lf 125905692598437) (lf 125905692598437)) (node (lf 34638576115755) (lf 1008918473160097844) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 74770951929864) (lf 2056403) (lf 2056403)) (node (lf 115457138711704186634616894) (lf 882802288551772208) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597587) (lf 3277119) (lf 1153049056546455614) (lf 1597587)) (node (lf 96218878664843) (lf 864777998195752990) (lf 96218878664843) (lf 96218878664843)) (node (lf 117111747322053) (lf 8265096218100487585864) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892455) (lf 6789203541226405904404) (lf 1892455) (lf 1892455))) (node (node (lf 112161729888388) (lf 3252619) (lf 112161729888388) (lf 112161729888388)) (node (lf 131403384938639) (lf 9371810772940340330536) (lf 131403384938639) (lf 131403384938639)) (node (lf 12249052440094493458500) (lf 1153044111160246308) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 13503516619794991923246) (lf 1071946878650122276) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14564139145) (lf 107214061633582) (lf 14564139145) (lf 14564139145)) (node (lf 93091568025198314593222676) (lf 1144008871808794668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 729159) (lf 6493893499862860808200) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 801734196187250730) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 100617059360903) (lf 6346436652957855711262) (lf 100617059360903) (lf 100617059360903)) (node (lf 68723570860077) (lf 7379562420672666271798) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832804045) (lf 9445669789237164769288) (lf 14832804045) (lf 14832804045)) (node (lf 70926889394241) (lf 9445777897618454413360) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11074183301) (lf 3391821) (lf 9445795929609149972560) (lf 11074183301)) (node (lf 59926403964965) (lf 954849990474891294) (lf 59926403964965) (lf 59926403964965)) (node (lf 13490512007) (lf 113258020143182) (lf 13490512007) (lf 13490512007)) (node (lf 1908841) (lf 9002893894868871446548) (lf 1908841) (lf 1908841))) (node (node (lf 927837191354310790) (lf 3383707) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 11215908654132681343016) (lf 9371954888128416448552) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1695823) (lf 1062972119015325738) (lf 1695823) (lf 1695823)) (node (lf 16040960233) (lf 9003056033251550101540) (lf 16040960233) (lf 16040960233))) (node (node (lf 12550627475) (lf 1008906383028650038) (lf 12550627475) (lf 12550627475)) (node (lf 135802102669491) (lf 864786794020339758) (lf 135802102669491) (lf 135802102669491)) (node (lf 2023647) (lf 9002749773083725561864) (lf 2023647) (lf 2023647)) (node (lf 66528306077753) (lf 1153014971685650474) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 57727649128487) (lf 7084324430306089467934) (lf 57727649128487) (lf 57727649128487)) (node (lf 35738356146207) (lf 9371954895824997842998) (lf 35738356146207) (lf 35738356146207)) (node (lf 1153045214564942040) (lf 747675607495917582) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326217) (lf 9003056040948131495986) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 11208417415) (lf 11208417415)) (node (lf 1062946280693907620) (lf 9371720700947792756776) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 99135754527527676485861384) (lf 116007604027400) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449960491) (lf 765702100767555620) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403094675) (lf 918841536971112478) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319406406334308386) (lf 1008900880973856812) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436465229) (lf 1044957721445335096) (lf 5436465229) (lf 5436465229)) (node (lf 17248886993) (lf 6789203551122010554406) (lf 17248886993) (lf 17248886993))) (node (node (lf 303139) (lf 1008913531800387648) (lf 303139) (lf 303139)) (node (lf 35737953542185) (lf 864791188308672564) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101272265) (lf 9445498652451324379144) (lf 15101272265) (lf 15101272265)) (node (lf 16846315707) (lf 6789203556619568693296) (lf 16846315707) (lf 16846315707))) (node (node (lf 92919941079177) (lf 783713204902936606) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738356260913) (lf 102262903865402) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990887) (lf 9445561706144642564110) (lf 1990887) (lf 1990887)) (node (lf 3309863) (lf 9003074058645175894072) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1062977062656868412) (lf 1138821)) (node (lf 8560081976655523119240) (lf 7527109338470707314718) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 17181450416) (lf 954868682440998976) (lf 17181450416) (lf 17181450416)) (node (lf 6778560549) (lf 6567779561946705330196) (lf 6778560549) (lf 6778560549))) (node (node (lf 1400971) (lf 3244397) (lf 1400971) (lf 1400971)) (node (lf 61026049777679) (lf 819747499211669544) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443753096) (lf 1004399484933111844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726093) (lf 828752495416639524) (lf 15906726093) (lf 15906726093))) (node (node (lf 1499287) (lf 94568939716652) (lf 1499287) (lf 1499287)) (node (lf 64324987412517) (lf 900814491527741484) (lf 64324987412517) (lf 64324987412517)) (node (lf 1728707) (lf 134154579509310) (lf 1728707) (lf 1728707)) (node (lf 68727597867123) (lf 9003074048749571244070) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1026913085091496068) (lf 1008922877850550356) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 138001260109995) (lf 1008922871206674484) (lf 138001260109995) (lf 138001260109995)) (node (lf 2056347) (lf 1062924286098374664) (lf 2056347) (lf 2056347)) (node (lf 1153061709118554334) (lf 1153018270220533808) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1153052355081388094) (lf 2483101701)) (node (lf 102816082649227) (lf 900806794946347038) (lf 102816082649227) (lf 102816082649227)) (node (lf 125907571875973) (lf 109959485259848) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 828743699323617300) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301985295) (lf 3449251) (lf 5301985295) (lf 5301985295)) (node (lf 1071953480082866318) (lf 900812292772921384) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 130305886871749) (lf 122606687060006) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943823) (lf 1071946878650138660) (lf 16040943823) (lf 16040943823))) (node (node (lf 972878684649324680) (lf 102265520603188) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 34638441930791) (lf 954858784151732270) (lf 34638441930791) (lf 34638441930791)) (node (lf 581655) (lf 9445372551661757775880) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 9445561721537805353002) (lf 8121147447) (lf 8121147447))) (node (node (lf 6715398561535624495238) (lf 6862945487022662680606) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 68723570810925) (lf 864791192066850870) (lf 68723570810925) (lf 68723570810925)) (node (lf 778319) (lf 9003074032256896827400) (lf 778319) (lf 778319)) (node (lf 141304358772929) (lf 9445804919216218685488) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1006706695) (lf 3457359) (lf 9445804950002544263272) (lf 1006706695)) (node (lf 59927477755949) (lf 9371954882630858309662) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486430125394151096454) (lf 9371954912317672259668) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 108807751456828358694338600) (lf 6272640672762163413028) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5435940873) (lf 3506559) (lf 5435940873) (lf 5435940873)) (node (lf 106114751783081) (lf 783720896652492844) (lf 106114751783081) (lf 106114751783081)) (node (lf 100949364644900102929465358) (lf 1004403883784994864) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936169) (lf 9445795905419894161444) (lf 17248936169) (lf 17248936169))) (node (node (lf 14765211796) (lf 927848738104918074) (lf 14765211796) (lf 14765211796)) (node (lf 135801968418983) (lf 8265060175009817395246) (lf 135801968418983) (lf 135801968418983)) (node (lf 2023575) (lf 7674593206973476683784) (lf 2023575) (lf 2023575)) (node (lf 113643749955258445950812216) (lf 9445615764733333897258) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 31339370061861) (lf 7822194193255813709854) (lf 31339370061861) (lf 31339370061861)) (node (lf 34638576148511) (lf 7379562422871689527354) (lf 34638576148511) (lf 34638576148511)) (node (lf 876645) (lf 765690006139650062) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 882806686598266936) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4899020805) (lf 3440993) (lf 4899020805) (lf 4899020805)) (node (lf 26941189349391) (lf 7084333443002902364200) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912455614601) (lf 1044951121154342920) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726059) (lf 8781415881189735350308) (lf 15906726059) (lf 15906726059))) (node (node (lf 7748434236364146507923) (lf 1008913529518686238) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213631667) (lf 6863008545114027376684) (lf 133603213631667) (lf 133603213631667)) (node (lf 53331750395977) (lf 116011630624828) (lf 53331750395977) (lf 53331750395977)) (node (lf 1153052362330144976) (lf 8707691956389057855526) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 1351843) (lf 1144019869408149568) (lf 1351843) (lf 1351843)) (node (lf 11511056563710617616424) (lf 100063880069172) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 761883) (lf 7674638242969750470664) (lf 761883) (lf 761883)) (node (lf 70926889558125) (lf 828759092620623920) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 128104984289447) (lf 900806791724957726) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362592313) (lf 900825486644019264) (lf 4362592313) (lf 4362592313)) (node (lf 1925315) (lf 1044913185855340558) (lf 1925315) (lf 1925315)) (node (lf 3244331) (lf 127550328651836) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3277113) (lf 1071986461069115452) (lf 1138823)) (node (lf 1400875) (lf 837756400431480862) (lf 1400875) (lf 1400875)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 15638241445) (lf 9002749779680795328532) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624270987) (lf 3211631) (lf 13624270987) (lf 13624270987)) (node (lf 97318524510351) (lf 9371783751342576058408) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 122606552858660) (lf 15772262603) (lf 15772262603)) (node (lf 15906480301) (lf 8781478931584518651940) (lf 15906480301) (lf 15906480301))) (node (node (lf 12282224791) (lf 95668450787374) (lf 12282224791) (lf 12282224791)) (node (lf 64325524332597) (lf 918828890305691692) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135043605) (lf 1099005866588143720) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727597867061) (lf 792726996932493354) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88858040197222780681601030) (lf 123156242038880) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 137451504222362) (lf 123153624596532) (lf 137451504222362) (lf 137451504222362)) (node (lf 6510321741) (lf 936823494652968968) (lf 6510321741) (lf 6510321741)) (node (lf 70927023841401) (lf 9002893910262034235440) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 9445669822222513602628) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 8265060166213724373022) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7822338331541218279556) (lf 1008918474770874444) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 936830091722719252) (lf 16577798375) (lf 16577798375))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 918826691014000680) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027432133) (lf 950360687853895722) (lf 14027432133) (lf 14027432133)) (node (lf 16040911023) (lf 8560172045895129923620) (lf 16040911023) (lf 16040911023))) (node (node (lf 3959676955) (lf 116561319460916) (lf 3959676955) (lf 3959676955)) (node (lf 34638307581975) (lf 8264961095818015064110) (lf 34638307581975) (lf 34638307581975)) (node (lf 1827033) (lf 6493992579054663139336) (lf 1827033) (lf 1827033)) (node (lf 16577880247) (lf 1044928579018129450) (lf 16577880247) (lf 16577880247))) (node (node (lf 8486322024707295297670) (lf 8264898036627138740254) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 11658900734477227950124) (lf 8265060179407863906358) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1827023) (lf 6272631653468280750094) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 8781478939281100046386) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2617368583) (lf 3424597) (lf 2617368583) (lf 2617368583)) (node (lf 130304007577771) (lf 774711498374479912) (lf 130304007577771) (lf 130304007577771)) (node (lf 57729796874309) (lf 1144037459111149664) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257833) (lf 8560036937906308562980) (lf 15638257833) (lf 15638257833))) (node (node (lf 401417) (lf 878297595452440606) (lf 401417) (lf 401417)) (node (lf 12953460909) (lf 8264925065921484406828) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297862) (lf 1004417077924724784) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936113) (lf 765703200144965670) (lf 17248936113) (lf 17248936113))) (node (node (lf 122056462254230) (lf 102265521143866) (lf 122056462254230) (lf 122056462254230)) (node (lf 1107986675685179542) (lf 954858786836348974) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 5973385289) (lf 9445480638052814864392) (lf 5973385289) (lf 5973385289)) (node (lf 8523849851) (lf 8707908131370195288106) (lf 8523849851) (lf 8523849851))) (node (node (lf 57728185999397) (lf 9371720695450234617886) (lf 57728185999397) (lf 57728185999397)) (node (lf 69823216705567) (lf 864793391358541882) (lf 69823216705567) (lf 69823216705567)) (node (lf 942187) (lf 792711603903922190) (lf 942187) (lf 942187)) (node (lf 3227941) (lf 1071957873766400056) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13490004103) (lf 3162467) (lf 13490004103) (lf 13490004103)) (node (lf 61026184060967) (lf 8264925063722461151272) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912455598217) (lf 1153044109281198088) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846250155) (lf 792723698397610020) (lf 16846250155) (lf 16846250155))) (node (node (lf 10182981059645083369476) (lf 1144021518340046878) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1089973376620322978) (lf 7379535393577343860780) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 127557509644348) (lf 114912858317001) (lf 114912858317001)) (node (lf 1153052362061512880) (lf 936839987327369254) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 1351717) (lf 1008916280780783688) (lf 1351717) (lf 1351717)) (node (lf 12953526455) (lf 900825483422728244) (lf 12953526455) (lf 12953526455)) (node (lf 1827037) (lf 9445525674049088651272) (lf 1827037) (lf 1827037)) (node (lf 114852675792889672658419804) (lf 96761184485424) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 101716705222821) (lf 1008893184392462366) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362575929) (lf 7822338327135587500096) (lf 4362575929) (lf 4362575929)) (node (lf 1597603) (lf 1152999578522845198) (lf 1597603) (lf 1597603)) (node (lf 3178801) (lf 140746078797884) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 1098986069003108412) (lf 155653)) (node (lf 128104447385737) (lf 7084369466302363254814) (lf 128104447385737) (lf 128104447385737)) (node (lf 70922862534705) (lf 7822347334334842257472) (lf 70922862534705) (lf 70922862534705)) (node (lf 7047258181) (lf 9002947934765865107470) (lf 7047258181) (lf 7047258181))) (node (node (lf 900812293645844612) (lf 3211625) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 25841409253391) (lf 954855485616848936) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035209) (lf 950373880114577422) (lf 128107132035209) (lf 128107132035209)) (node (lf 59930564993069) (lf 8707655926492527198244) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 1745045) (lf 1008898686447255592) (lf 1745045) (lf 1745045)) (node (lf 31339638579237) (lf 7527136367765052981292) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101206735) (lf 130856849883196) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 1153012772662378534) (lf 16577896691) (lf 16577896691))) (node (node (lf 88255274378863047984037892) (lf 112163273277516) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638710399027) (lf 105561438289972) (lf 34638710399027) (lf 34638710399027)) (node (lf 2056415) (lf 7674674271766769500168) (lf 2056415) (lf 2056415)) (node (lf 2089087) (lf 1071953475719888944) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335435) (lf 3195197) (lf 1153055653616320572) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 7822284265248361283614) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 97926681079912863791333380) (lf 918844283200045128) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 792714902304587796) (lf 16443547813) (lf 16443547813))) (node (node (lf 1417349) (lf 3482023) (lf 1417349) (lf 1417349)) (node (lf 96218744414351) (lf 8265006128515753967656) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 1062972118612672548) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 936838887815741476) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 12416360585) (lf 954870335063883822) (lf 12416360585) (lf 12416360585)) (node (lf 64325524299813) (lf 1008900882853265452) (lf 64325524299813) (lf 64325524299813)) (node (lf 9003002018649834406084) (lf 1153051261945249900) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443654372) (lf 8707655929791062081578) (lf 16443654372) (lf 16443654372))) (node (node (lf 100617059377319) (lf 1144037463741677664) (lf 100617059377319) (lf 100617059377319)) (node (lf 68723839311931) (lf 7084387493895012302902) (lf 68723839311931) (lf 68723839311931)) (node (lf 15101305045) (lf 8707800026287440527368) (lf 15101305045) (lf 15101305045)) (node (lf 70927023611969) (lf 9445669811227397324848) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1220741) (lf 3408201) (lf 9445831951809099235396) (lf 1220741)) (node (lf 33538393350187) (lf 927828392979054622) (lf 33538393350187) (lf 33538393350187)) (node (lf 5302198343) (lf 1008919574282502222) (lf 5302198343) (lf 5302198343)) (node (lf 16577781927) (lf 1153002877057728532) (lf 16577781927) (lf 16577781927))) (node (node (lf 927828394254614662) (lf 3506557) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 3288703017) (lf 8265096200508301541416) (lf 3288703017) (lf 3288703017)) (node (lf 15906480325) (lf 950373881993625642) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 9445669804630327558180) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10671579283) (lf 13087244340) (lf 10671579283) (lf 10671579283)) (node (lf 93696104730989123407757334) (lf 7600923345159537033262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 8560027915313891016712) (lf 2023635) (lf 2023635)) (node (lf 66528440393833) (lf 936842186350641194) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 57727112241189) (lf 774706000816341022) (lf 57727112241189) (lf 57727112241189)) (node (lf 35738356211759) (lf 954863184882860086) (lf 35738356211759) (lf 35738356211759)) (node (lf 106390194929471084095537232) (lf 8707601871202370748430) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3514795) (lf 1098976173398392882) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134610055) (lf 3424599) (lf 10134610055) (lf 10134610055)) (node (lf 130304007577765) (lf 8264916056523206393896) (lf 130304007577765) (lf 130304007577765)) (node (lf 99135754527527676485877828) (lf 950352988990685192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925227) (lf 6494019616045590200356) (lf 1925227) (lf 1925227))) (node (node (lf 1543675923) (lf 864780749256523806) (lf 1543675923) (lf 1543675923)) (node (lf 63225610018867) (lf 837764092583641132) (lf 63225610018867) (lf 63225610018867)) (node (lf 1712209) (lf 1153037514895786032) (lf 1712209) (lf 1712209)) (node (lf 17248919761) (lf 8560081975002093977638) (lf 17248919761) (lf 17248919761))) (node (node (lf 794655) (lf 927848738507571264) (lf 794655) (lf 794655)) (node (lf 66524279136309) (lf 1144009971320422446) (lf 66524279136309) (lf 66524279136309)) (node (lf 15101272277) (lf 7674611221371986198536) (lf 15101272277) (lf 15101272277)) (node (lf 17114816755) (lf 9003083058147849257002) (lf 17114816755) (lf 17114816755))) (node (node (lf 57728185999369) (lf 7527055295275178770462) (lf 57728185999369) (lf 57728185999369)) (node (lf 96111964126363120197550110) (lf 1008908579166224442) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876163) (lf 828740400788733966) (lf 1876163) (lf 1876163)) (node (lf 3211559) (lf 8707800052675719594040) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548871) (lf 3408183) (lf 1071971067906097212) (lf 548871)) (node (lf 128105521160329) (lf 819742001921966110) (lf 128105521160329) (lf 128105521160329)) (node (lf 12953518256) (lf 9371873836529263165504) (lf 12953518256) (lf 12953518256)) (node (lf 7315693605) (lf 9445795893325266255886) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033517067) (lf 3342697) (lf 5033517067) (lf 5033517067)) (node (lf 61026049810447) (lf 7084369471799921393704) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 950352990869733412) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13429720636300764741676) (lf 801730897652367396) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1237139) (lf 954870334929666092) (lf 1237139) (lf 1237139)) (node (lf 33538661834773) (lf 864785694777147436) (lf 33538661834773) (lf 33538661834773)) (node (lf 1008921229322191048) (lf 140751649374268) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16846315699) (lf 8781695105466144456742) (lf 16846315699) (lf 16846315699))) (node (node (lf 774711505958748292) (lf 113262784872526) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 94905178124558541550665754) (lf 112158239719476) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1728667) (lf 882780298319200264) (lf 1728667) (lf 1728667)) (node (lf 115457138711701987074490430) (lf 936845484885524528) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 1099008059235991614) (lf 7158066364012550996100)) (node (lf 129204361732267) (lf 9371810767442782191646) (lf 129204361732267) (lf 129204361732267)) (node (lf 125907840344261) (lf 1008916275747618888) (lf 125907840344261) (lf 125907840344261)) (node (lf 7449944167) (lf 801722101559345172) (lf 7449944167) (lf 7449944167))) (node (node (lf 5301723143) (lf 3375481) (lf 5301723143) (lf 5301723143)) (node (lf 792729753094504590) (lf 7527172394363048755240) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 12249124504285802504266) (lf 950352991003951142) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 13503584176538449985582) (lf 1098968476816998436) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 101165137297544) (lf 107214061666350) (lf 101165137297544) (lf 101165137297544)) (node (lf 1499191) (lf 1144008871808827436) (lf 1499191) (lf 1499191)) (node (lf 974937) (lf 639585917903945736) (lf 974937) (lf 974937)) (node (lf 16443539668) (lf 8707664936990316838954) (lf 16443539668) (lf 16443539668))) (node (node (lf 127005875364007) (lf 6420223629252828135454) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738221977645) (lf 7600923349557583544374) (lf 35738221977645) (lf 35738221977645)) (node (lf 1810645) (lf 8707908112678497615880) (lf 1810645) (lf 1810645)) (node (lf 70926620958785) (lf 9003074054247129382960) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 9445831958406169002064) (lf 13221666949)) (node (lf 59927477723179) (lf 954849990743326750) (lf 59927477723179) (lf 59927477723179)) (node (lf 15503843527) (lf 1144027563506499662) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 9445669795834234535956) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7600842271574514024582) (lf 3408255) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 97318524526761) (lf 92367299215400) (lf 97318524526761) (lf 97318524526761)) (node (lf 61028331806735) (lf 1071972721200316458) (lf 61028331806735) (lf 61028331806735)) (node (lf 17248936173) (lf 9445777891021384646692) (lf 17248936173) (lf 17248936173))) (node (node (lf 12550627467) (lf 1008913531129298998) (lf 12550627467) (lf 12550627467)) (node (lf 101717107859607) (lf 864786794288775214) (lf 101717107859607) (lf 101717107859607)) (node (lf 1826967) (lf 9445471630853560107016) (lf 1826967) (lf 1826967)) (node (lf 70926621024313) (lf 7674728333653995716650) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 31338833174537) (lf 7379472335485979164702) (lf 31338833174537) (lf 31338833174537)) (node (lf 69823350956079) (lf 100063880609846) (lf 69823350956079) (lf 69823350956079)) (node (lf 1153045214564942032) (lf 747675607630135310) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195157) (lf 9445777898717966041138) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3318163) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 783718697629237288) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 122604673794056) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040960235) (lf 7674611236765148987428) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013707411) (lf 927848736225869854) (lf 12013707411) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 94566053478444) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750412361) (lf 1098994319904112696) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248886961) (lf 801731997163995174) (lf 17248886961) (lf 17248886961))) (node (node (lf 319523) (lf 107215269593152) (lf 319523) (lf 319523)) (node (lf 66524816023605) (lf 927841584031383604) (lf 66524816023605) (lf 66524816023605)) (node (lf 1843417) (lf 6789194527430081380360) (lf 1843417) (lf 1843417)) (node (lf 16846250171) (lf 801737494722134064) (lf 16846250171) (lf 16846250171))) (node (node (lf 128104447402149) (lf 819741997224329246) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362592317) (lf 7600959383852160712768) (lf 4362592317) (lf 4362592317)) (node (lf 1892547) (lf 78069486813198) (lf 1892547) (lf 1892547)) (node (lf 3326247) (lf 9445831945212029468728) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1071984262045827132) (lf 1204357)) (node (lf 8560118005452542083208) (lf 7600896314765679738910) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140750441873584) (lf 9371900858127027437632) (lf 140750441873584) (lf 140750441873584)) (node (lf 15906709733) (lf 6789140490831622602772) (lf 15906709733) (lf 15906709733))) (node (node (lf 1663115) (lf 3309933) (lf 1663115) (lf 1663115)) (node (lf 61027123585039) (lf 9371765736944066543656) (lf 61027123585039) (lf 61027123585039)) (node (lf 1663051) (lf 1004403882979688484) (lf 1663051) (lf 1663051)) (node (lf 15906726061) (lf 7674674287159932289060) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546515) (lf 107213927415852) (lf 10671546515) (lf 10671546515)) (node (lf 64324987412501) (lf 900814491796176940) (lf 64324987412501) (lf 64324987412501)) (node (lf 1990867) (lf 134155384815678) (lf 1990867) (lf 1990867)) (node (lf 68727329415253) (lf 9445795906519405789222) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1026915284114751620) (lf 116561319755860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 102816283967642) (lf 116556554731572) (lf 102816283967642) (lf 102816283967642)) (node (lf 9224371956932425629850) (lf 1071931485487333384) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1153061708850118878) (lf 7674728336952530599984) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 4630585349) (lf 3522881) (lf 1153055653616320574) (lf 4630585349)) (node (lf 129205167055019) (lf 900806795214782494) (lf 129205167055019) (lf 129205167055019)) (node (lf 125908377247941) (lf 1144024264971616328) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449927719) (lf 9002839851673342902292) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938911371) (lf 3473785) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071953480082833550) (lf 9371846801737359360040) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 13758980293) (lf 950356289807319082) (lf 13758980293) (lf 13758980293)) (node (lf 16040943791) (lf 1098968476817014820) (lf 16040943791) (lf 16040943791))) (node (node (lf 118759605059720) (lf 109962102112308) (lf 118759605059720) (lf 118759605059720)) (node (lf 31339772698647) (lf 1008901980485484590) (lf 31339772698647) (lf 31339772698647)) (node (lf 974871) (lf 7674512142180183867400) (lf 974871) (lf 974871)) (node (lf 8523800691) (lf 93462649602090) (lf 8523800691) (lf 8523800691))) (node (node (lf 8486322024707362447522) (lf 7084306415907579953182) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 11658630518499585720364) (lf 864791192335286326) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1040479) (lf 9445795890026731372552) (lf 1040479) (lf 1040479)) (node (lf 17248821441) (lf 9445831940813982957616) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1543577607) (lf 3490127) (lf 9445804952201567518828) (lf 1543577607)) (node (lf 59927477723173) (lf 86869741076510) (lf 59927477723173) (lf 59927477723173)) (node (lf 1646665) (lf 1144030862041350228) (lf 1646665) (lf 1646665)) (node (lf 13282196222757367775272) (lf 6494001601647080685604) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 401423) (lf 3539327) (lf 401423) (lf 401423)) (node (lf 11879702697) (lf 6862972516317008347180) (lf 11879702697) (lf 11879702697)) (node (lf 114912858267791) (lf 116010288382000) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040927441) (lf 9445804912619148918820) (lf 16040927441) (lf 16040927441))) (node (node (lf 1302559) (lf 1008908582051905594) (lf 1302559) (lf 1302559)) (node (lf 828762948696850582) (lf 8265069182209072152622) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9076798002143725928598) (lf 8560036922513145774088) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445145505848) (lf 8560226092389193351210) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 26940786647049) (lf 8264916051025648255006) (lf 26940786647049) (lf 26940786647049)) (node (lf 69823216705591) (lf 7822284280641524072506) (lf 69823216705591) (lf 69823216705591)) (node (lf 942181) (lf 8707628892800135020558) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 936849882932019256) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4899282953) (lf 3473761) (lf 4899282953) (lf 4899282953)) (node (lf 61026184060971) (lf 7379481348182792060968) (lf 61026184060971) (lf 61026184060971)) (node (lf 128106595147913) (lf 1044957718224109576) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 9002776810074652622884) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 107212987891742) (lf 1220629) (lf 1220629)) (node (lf 133602945163411) (lf 8264961094718503436332) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436448841) (lf 122608700391484) (lf 5436448841) (lf 5436448841)) (node (lf 1153052362330144944) (lf 9445561719338782097446) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 1368227) (lf 1144021520621748288) (lf 1368227) (lf 1368227)) (node (lf 11511308765289750364200) (lf 864793387331960884) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1007691) (lf 8560081958509419560968) (lf 1007691) (lf 1007691)) (node (lf 70926889558077) (lf 8707691961886615994416) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 101716168335497) (lf 918821190502875166) (lf 101716168335497) (lf 101716168335497)) (node (lf 4362592305) (lf 900825486912454720) (lf 4362592305) (lf 4362592305)) (node (lf 1925283) (lf 1062927584633257998) (lf 1925283) (lf 1925283)) (node (lf 3260715) (lf 129749620342844) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1099008059235991612) (lf 1204359)) (node (lf 32438747504683) (lf 9371783745845017919518) (lf 32438747504683) (lf 32438747504683)) (node (lf 1630403) (lf 105561438748736) (lf 1630403) (lf 1630403)) (node (lf 16443613413) (lf 9445471637450629873684) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476885643) (lf 3244399) (lf 11476885643) (lf 11476885643)) (node (lf 131403519221931) (lf 7379562412976084877352) (lf 131403519221931) (lf 131403519221931)) (node (lf 15772278987) (lf 1004417077119418404) (lf 15772278987) (lf 15772278987)) (node (lf 1067481769849749676) (lf 9002839860469435924516) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12282159239) (lf 837765199141748782) (lf 12282159239) (lf 12282159239)) (node (lf 31339638464533) (lf 8265096202707324796972) (lf 31339638464533) (lf 31339638464533)) (node (lf 102762974726248130400632900) (lf 1153049062921994344) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528305913909) (lf 792726997066711082) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 88859811120685952419553314) (lf 123158389522528) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1126002723126591642) (lf 1144037459110920244) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 8389402717) (lf 1098953083654225928) (lf 8389402717) (lf 8389402717)) (node (lf 70927023841377) (lf 9445615768031868780592) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1122437) (lf 3227973) (lf 8707908145663846449220) (lf 1122437)) (node (lf 8633913990596238000266) (lf 918821193455861790) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412634141899923931268) (lf 1008918475039309900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 1044916484390223892) (lf 15638257863) (lf 15638257863))) (node (node (lf 113810124955783) (lf 3375485) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288719405) (lf 918826691282436136) (lf 3288719405) (lf 3288719405)) (node (lf 14832771277) (lf 116009885728810) (lf 14832771277) (lf 14832771277)) (node (lf 17114718415) (lf 9445615761434799013924) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302683) (lf 123156241842228) (lf 1302683) (lf 1302683)) (node (lf 65425170161703) (lf 7084387489496965791790) (lf 65425170161703) (lf 65425170161703)) (node (lf 1777863) (lf 6567779555349635563528) (lf 1777863) (lf 1777863)) (node (lf 17114783975) (lf 1062942977796046890) (lf 17114783975) (lf 17114783975))) (node (node (lf 1384489) (lf 756691606870229022) (lf 1384489) (lf 1384489)) (node (lf 35738356244535) (lf 918834387863830582) (lf 35738356244535) (lf 35738356244535)) (node (lf 2089183) (lf 6493992582353198022670) (lf 2089183) (lf 2089183)) (node (lf 3252619) (lf 9002839868166017318962) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4765048839) (lf 3473749) (lf 4765048839) (lf 4765048839)) (node (lf 11611234469) (lf 6715389554328785485864) (lf 11611234469) (lf 11611234469)) (node (lf 44535120437257) (lf 139646433460344) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241481) (lf 8707610890496253411364) (lf 15638241481) (lf 15638241481))) (node (node (lf 663561) (lf 107212987334686) (lf 663561) (lf 663561)) (node (lf 12953460905) (lf 783720901215895596) (lf 12953460905) (lf 12953460905)) (node (lf 8191291231262545068174) (lf 1044957720908464176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040730801) (lf 765703200279183398) (lf 16040730801) (lf 16040730801))) (node (node (lf 122056462254222) (lf 900825489529700416) (lf 122056462254222) (lf 122056462254222)) (node (lf 1107986125593821334) (lf 1008901982096457774) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901717) (lf 6494019600652427411464) (lf 8120901717) (lf 8120901717)) (node (lf 8389615731) (lf 9445777894319919530026) (lf 8389615731) (lf 8389615731))) (node (node (lf 57727112224777) (lf 783713200071098398) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638307647519) (lf 9371810782835944980538) (lf 34638307647519) (lf 34638307647519)) (node (lf 106994141370981130044981282) (lf 8560081961807954444302) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260709) (lf 1098979471933276216) (lf 3260709) (lf 3260709)))) (node (node (node (lf 110512261111943) (lf 3195235) (lf 110512261111943) (lf 110512261111943)) (node (lf 34637904994319) (lf 783718702192640040) (lf 34637904994319) (lf 34637904994319)) (node (lf 128107668906181) (lf 1004392886386851854) (lf 128107668906181) (lf 128107668906181)) (node (lf 15772246187) (lf 792723698531827748) (lf 15772246187) (lf 15772246187))) (node (node (lf 1243039680132456452) (lf 92369915904040) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 1089971177395601554) (lf 8264979109117012951084) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 127558314950716) (lf 123709085573325) (lf 123709085573325)) (node (lf 1153051262549885104) (lf 1044926379994873894) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 29140078370853) (lf 1144024269602144328) (lf 29140078370853) (lf 29140078370853)) (node (lf 12416639145) (lf 918839882200645684) (lf 12416639145) (lf 12416639145)) (node (lf 1810643) (lf 801715504489578504) (lf 1810643) (lf 1810643)) (node (lf 114852675792889672658419772) (lf 882802288551755824) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121808009) (lf 86869472083998) (lf 97318121808009) (lf 97318121808009)) (node (lf 70922862567481) (lf 8265060184905422045248) (lf 70922862567481) (lf 70922862567481)) (node (lf 8929278100447367282850) (lf 1044913185855356942) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211569) (lf 936856480001851452) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 548869) (lf 3277107) (lf 1153029265336860732) (lf 548869)) (node (lf 101716705222793) (lf 7527091324072197799966) (lf 101716705222793) (lf 101716705222793)) (node (lf 8657575985) (lf 8265069192104676802624) (lf 8657575985) (lf 8657575985)) (node (lf 7047258149) (lf 9445669792535699652622) (lf 7047258149) (lf 7047258149))) (node (node (lf 1138699) (lf 3228009) (lf 1138699) (lf 1138699)) (node (lf 61026049810471) (lf 1008898681950601256) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 1062972117136277518) (lf 128107668906121) (lf 128107668906121)) (node (lf 68726792233005) (lf 9002803831672416895012) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14295408773) (lf 107213659013160) (lf 14295408773) (lf 14295408773)) (node (lf 31339638579221) (lf 7600923344060025405484) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027432137) (lf 134154579509308) (lf 14027432137) (lf 14027432137)) (node (lf 16846332147) (lf 1062940778772807718) (lf 16846332147) (lf 16846332147))) (node (node (lf 88255274414891845003001860) (lf 1144026468625399884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638710399019) (lf 1144019866924613684) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826971) (lf 8707691939896383438856) (lf 1826971) (lf 1826971)) (node (lf 70927023726655) (lf 1098975073886765104) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 1597579) (lf 3244349) (lf 1098992666072973374) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 8265006123018195828766) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 97926681115941660810297348) (lf 918844283468480584) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 792714902438805524) (lf 15369543845) (lf 15369543845))) (node (node (lf 1679493) (lf 3391859) (lf 1679493) (lf 1679493)) (node (lf 131403384971431) (lf 864783495485456424) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 1098994318561935396) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538450182222) (lf 1044925280483246116) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14563844233) (lf 1008901984982138926) (lf 14563844233) (lf 14563844233)) (node (lf 64325524299797) (lf 9371954890327439704108) (lf 64325524299797) (lf 64325524299797)) (node (lf 8117540287063797563540) (lf 1153055659991761012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443654356) (lf 9002803834970951778346) (lf 16443654356) (lf 16443654356))) (node (node (lf 96218610196615) (lf 10939760760) (lf 96218610196615) (lf 96218610196615)) (node (lf 33539064504365) (lf 8264979114614571089974) (lf 33539064504365) (lf 33539064504365)) (node (lf 15101305037) (lf 8781587002582412951560) (lf 15101305037) (lf 15101305037)) (node (lf 70926889590881) (lf 8707908134668730171440) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1351813) (lf 3457353) (lf 8707908152260916215888) (lf 1351813)) (node (lf 59926672416811) (lf 9371873817837565493278) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893181639) (lf 1008919574550937678) (lf 13893181639) (lf 13893181639)) (node (lf 15503777959) (lf 1098959680723992596) (lf 15503777959) (lf 15503777959))) (node (node (lf 927837190347636870) (lf 3539325) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 4362477613) (lf 1008898683561574440) (lf 4362477613) (lf 4362477613)) (node (lf 15906611405) (lf 1044951123436044330) (lf 15906611405) (lf 15906611405)) (node (lf 140203773255855) (lf 8707908128071660404772) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10671579275) (lf 837769597188259894) (lf 10671579275) (lf 10671579275)) (node (lf 101717107957927) (lf 7822284274044454305838) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728663) (lf 8707601867903835865096) (lf 1728663) (lf 1728663)) (node (lf 70926621122665) (lf 1062942977796063274) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31339370061863) (lf 6715389548831227346974) (lf 31339370061863) (lf 31339370061863)) (node (lf 35738356211743) (lf 1008906380142968886) (lf 35738356211743) (lf 35738356211743)) (node (lf 9445746397716005191888) (lf 9002749776382260445198) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3178761) (lf 1153019369732145202) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3359067) (lf 11208351879) (lf 11208351879)) (node (lf 15906250925) (lf 774711502937882664) (lf 15906250925) (lf 15906250925)) (node (lf 99135164195684672269221896) (lf 1004399483054063624) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449976939) (lf 6789167521225479897124) (lf 7449976939) (lf 7449976939))) (node (node (lf 3422724115) (lf 878307491057238046) (lf 3422724115) (lf 3422724115)) (node (lf 63225878470707) (lf 864785690750517292) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523156041) (lf 1153044111965552688) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248919729) (lf 9002803832771928522790) (lf 17248919729) (lf 17248919729))) (node (node (lf 6510092319) (lf 954870336271843392) (lf 6510092319) (lf 6510092319)) (node (lf 66524816023607) (lf 1144009971320455214) (lf 66524816023607) (lf 66524816023607)) (node (lf 14564368585) (lf 8560054936911655288840) (lf 14564368585) (lf 14564368585)) (node (lf 17114816747) (lf 9445804915917683802154) (lf 17114816747) (lf 17114816747))) (node (node (lf 97318121824421) (lf 8264925058224903012382) (lf 97318121824421) (lf 97318121824421)) (node (lf 1581121) (lf 1008908579434659898) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 828740400922951694) (lf 1876131) (lf 1876131)) (node (lf 3227943) (lf 9445669815625443835960) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 548883) (lf 3424567) (lf 1098992666072973372) (lf 548883)) (node (lf 6789194545579406164104) (lf 9371765731446508404766) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 140750441873584) (lf 8265096213702441074752) (lf 140750441873584) (lf 140750441873584)) (node (lf 7852564549) (lf 9445831922122285285390) (lf 7852564549) (lf 7852564549))) (node (node (lf 1171595) (lf 3178861) (lf 1171595) (lf 1171595)) (node (lf 34637770711055) (lf 7600878305864728363048) (lf 34637770711055) (lf 34637770711055)) (node (lf 8560262138234951729288) (lf 1004396186398179364) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 110016824868412175078228012) (lf 9002812838871671652388) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1302679) (lf 1008900885470511148) (lf 1302679) (lf 1302679)) (node (lf 64325524299827) (lf 7527172396562072010796) (lf 64325524299827) (lf 64325524299827)) (node (lf 696403) (lf 140746079068220) (lf 696403) (lf 696403)) (node (lf 9224480056519836713138) (lf 9003056034351061729318) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1026915284316102818) (lf 113262784905294) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 94905178124558541550600218) (lf 1144026463994478644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2056395) (lf 936823494652952584) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 1062946276330946608) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1089541) (lf 3375425) (lf 1153051255569743934) (lf 1089541)) (node (lf 102815948431499) (lf 7822320294045380313118) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 1008916276016054344) (lf 125908377215173) (lf 125908377215173)) (node (lf 7986815079) (lf 9002812830075578630164) (lf 7986815079) (lf 7986815079))) (node (node (lf 3154370575) (lf 3408249) (lf 3154370575) (lf 3154370575)) (node (lf 1071953480082866342) (lf 7600959370658021179432) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12249124504285802504260) (lf 1004399485067329574) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 13503584176538181550126) (lf 1153011673150750756) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 118757323341960) (lf 1144021519413788718) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638441930803) (lf 819750793317351470) (lf 34638441930803) (lf 34638441930803)) (node (lf 729111) (lf 7674485120582419595272) (lf 729111) (lf 729111)) (node (lf 2023543) (lf 828755793951522858) (lf 2023543) (lf 2023543))) (node (node (lf 127005338427527) (lf 756691602306826270) (lf 127005338427527) (lf 127005338427527)) (node (lf 68723839311925) (lf 7822284278442500816950) (lf 68723839311925) (lf 68723839311925)) (node (lf 1810637) (lf 8781695088973470040072) (lf 1810637) (lf 1810637)) (node (lf 17249067233) (lf 9445795912016963928112) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13221798021) (lf 3359055) (lf 9003074085033454960744) (lf 13221798021)) (node (lf 33538393350181) (lf 1008893186003435550) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893165191) (lf 1008922872817385556) (lf 13893165191) (lf 13893165191)) (node (lf 13282196222757368004648) (lf 9003074038853966594068) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 122889) (lf 3441023) (lf 122889) (lf 122889)) (node (lf 106114751783085) (lf 1144006672785539112) (lf 106114751783085) (lf 106114751783085)) (node (lf 100949364644900102929465414) (lf 1098994318964588586) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960209) (lf 8781713118765142343716) (lf 16040960209) (lf 16040960209))) (node (node (lf 1269909) (lf 864793393975787578) (lf 1269909) (lf 1269909)) (node (lf 135802102669479) (lf 9371810776238875213870) (lf 135802102669479) (lf 135802102669479)) (node (lf 2023623) (lf 6494001586253917896712) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445950943320) (lf 8560172049193664806954) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 57728185999399) (lf 7527046288075924013086) (lf 57728185999399) (lf 57728185999399)) (node (lf 69823350956063) (lf 1144014369366933558) (lf 69823350956063) (lf 69823350956063)) (node (lf 1153045214564909264) (lf 9002758783581515202574) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3277077) (lf 9445831941913494585394) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3375457) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26941189349415) (lf 6715398561528040243240) (lf 26941189349415) (lf 26941189349415)) (node (lf 128106595147973) (lf 950373879711924232) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 8560054952304818077732) (lf 16846266603) (lf 16846266603))) (node (node (lf 12013723795) (lf 954870333990141982) (lf 12013723795) (lf 12013723795)) (node (lf 92487031319405306755432466) (lf 94566321913900) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5436465225) (lf 14160478268) (lf 5436465225) (lf 5436465225)) (node (lf 15638077617) (lf 9002812839971183280166) (lf 15638077617) (lf 15638077617))) (node (node (lf 352291) (lf 105564056027200) (lf 352291) (lf 352291)) (node (lf 66524279119913) (lf 954863182198259764) (lf 66524279119913) (lf 66524279119913)) (node (lf 1777865) (lf 792708305234821128) (lf 1777865) (lf 1777865)) (node (lf 1144052310303654074) (lf 9002812845468741419056) (lf 1144052310303654074) (lf 1144052310303654074))) (node (node (lf 101716705222823) (lf 837756396002246686) (lf 101716705222823) (lf 101716705222823)) (node (lf 70922862583869) (lf 7822320312737077985344) (lf 70922862583869) (lf 70922862583869)) (node (lf 1892515) (lf 882783596854083598) (lf 1892515) (lf 1892515)) (node (lf 3162411) (lf 107756703432764) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1099005860212703292) (lf 1335429)) (node (lf 8560118009301034123400) (lf 8264979101420431556638) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140750441873584) (lf 1008911877701107776) (lf 140750441873584) (lf 140750441873584)) (node (lf 16443580645) (lf 738671706776043540) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403045515) (lf 3342701) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122137102) (lf 7084387486198430908456) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 5302231115) (lf 116009483075620) (lf 5302231115) (lf 5302231115)) (node (lf 15906676941) (lf 8560118002699601379364) (lf 15906676941) (lf 15906676941))) (node (node (lf 12282159251) (lf 94568939749420) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286629) (lf 9371846803936382615596) (lf 33538930286629) (lf 33538930286629)) (node (lf 1728659) (lf 1098994320709419076) (lf 1728659) (lf 1728659)) (node (lf 64329148440629) (lf 9445831935316424818726) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 1368103) (lf 116561319788628) (lf 1368103) (lf 1368103)) (node (lf 137451504287914) (lf 1144030862041055284) (lf 137451504287914) (lf 137451504287914)) (node (lf 1810525) (lf 1098953083654209544) (lf 1810525) (lf 1810525)) (node (lf 1148555360443678942) (lf 8560172052492199690288) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 8707800059272789360708) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 9371846796239801221150) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 117111747289221) (lf 8265069198701746569292) (lf 117111747289221) (lf 117111747289221)) (node (lf 7986798631) (lf 81368021696532) (lf 7986798631) (lf 7986798631))) (node (node (lf 113810124955787) (lf 3506553) (lf 113810124955787) (lf 113810124955787)) (node (lf 1071952929991475342) (lf 7600977385056530694184) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15906480331) (lf 1004399485335765034) (lf 15906480331) (lf 15906480331)) (node (lf 17114718439) (lf 1153011673150767140) (lf 17114718439) (lf 17114718439))) (node (node (lf 118759605043336) (lf 113260637044788) (lf 118759605043336) (lf 118759605043336)) (node (lf 65424767508519) (lf 95665833541678) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038938879508502) (lf 6125057697579801018376) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 882798990016872490) (lf 8523800631) (lf 8523800631))) (node (node (lf 8486285992611741450374) (lf 7379454321087469649950) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 95509714830349899919687724) (lf 9371810780636921724982) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 778271) (lf 9445804897225986129928) (lf 778271) (lf 778271)) (node (lf 141304291655872) (lf 828760191998033970) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 2617319431) (lf 3375445) (lf 9445831973799331790956) (lf 2617319431)) (node (lf 97318390292645) (lf 1144001175227400222) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535120453701) (lf 123153624793184) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282196222757233557544) (lf 747687702123823140) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 663567) (lf 774708756708950046) (lf 663567) (lf 663567)) (node (lf 12953460911) (lf 7527055302971760164908) (lf 12953460911) (lf 12953460911)) (node (lf 131405666967695) (lf 122607358148656) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040927409) (lf 9445831934216913190948) (lf 16040927409) (lf 16040927409))) (node (node (lf 4228112399) (lf 1008913531397734458) (lf 4228112399) (lf 4228112399)) (node (lf 1107986675685277862) (lf 927837188803641390) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 1777753) (lf 8707610875103090622472) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 8707800044979138199594) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 57727649128485) (lf 774706005379743774) (lf 57727649128485) (lf 57727649128485)) (node (lf 34638576082975) (lf 8265006138411358617658) (lf 34638576082975) (lf 34638576082975)) (node (lf 876647) (lf 9002776797980024717326) (lf 876647) (lf 876647)) (node (lf 3178789) (lf 1044936275599523896) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 34637904994343) (lf 7527055300772736909352) (lf 34637904994343) (lf 34637904994343)) (node (lf 119311039013061) (lf 1062965519663857672) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943819) (lf 9445498667844487168036) (lf 16040943819) (lf 16040943819))) (node (node (lf 1243022085866012676) (lf 89620801880094) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 133603213598867) (lf 9371765739143089799212) (lf 133603213598867) (lf 133603213598867)) (node (lf 6510223437) (lf 116012436029500) (lf 6510223437) (lf 6510223437)) (node (lf 1071986469257216176) (lf 91263626346534) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1400995) (lf 918844288233209928) (lf 1400995) (lf 1400995)) (node (lf 11511308769138242388008) (lf 1008908577555300404) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1007643) (lf 8707655911099364409352) (lf 1007643) (lf 1007643)) (node (lf 70926889492541) (lf 9002839867066505691184) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 128105521160359) (lf 927828389891833886) (lf 128105521160359) (lf 128105521160359)) (node (lf 70922862583857) (lf 9371846814931498893376) (lf 70922862583857) (lf 70922862583857)) (node (lf 1990851) (lf 1071934784022216718) (lf 1990851) (lf 1990851)) (node (lf 3326251) (lf 130849266188348) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1153051255569743932) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 7379562407478526738462) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663171) (lf 1144019866925072448) (lf 1663171) (lf 1663171)) (node (lf 15906676933) (lf 6494001592850987663380) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624500363) (lf 3260783) (lf 13624500363) (lf 13624500363)) (node (lf 97318524477583) (lf 7527136365566029725736) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893197963) (lf 1044951123033391140) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 9445561718239270469668) (lf 1957999) (lf 1957999))) (node (node (lf 10134659209) (lf 900827139535339566) (lf 10134659209) (lf 10134659209)) (node (lf 64325255864357) (lf 954857687056285740) (lf 64325255864357) (lf 64325255864357)) (node (lf 102762974726248130400632852) (lf 1099008065611399276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329169461) (lf 7231916403891613597738) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 88859811084653856798556166) (lf 123156242071648) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1126002723126591642) (lf 8322482228) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6241820749) (lf 7674728314962298044424) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841345) (lf 8560226095687728234544) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 10000343173) (lf 3293509) (lf 9003074065242245660740) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 918821193724297246) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8412670170696942895236) (lf 9371954907919625748556) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 1062930883168141332) (lf 15638257831) (lf 15638257831))) (node (node (lf 113811198697607) (lf 3391869) (lf 113811198697607) (lf 113811198697607)) (node (lf 35737416622121) (lf 9371864816135868874792) (lf 35737416622121) (lf 35737416622121)) (node (lf 15906513101) (lf 122606955495466) (lf 15906513101) (lf 15906513101)) (node (lf 17114718383) (lf 8560226089090658467876) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269907) (lf 123158389325876) (lf 1269907) (lf 1269907)) (node (lf 93694038668630720082395158) (lf 8264979110216524578862) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 738665109706276872) (lf 2023641) (lf 2023641)) (node (lf 17114783927) (lf 1071950177185005610) (lf 17114783927) (lf 17114783927))) (node (node (lf 26940786663461) (lf 756691607138664478) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738356244527) (lf 8265069186607118663734) (lf 35738356244527) (lf 35738356244527)) (node (lf 1826975) (lf 738668408241160206) (lf 1826975) (lf 1826975)) (node (lf 3285391) (lf 9445561725935851864114) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9597689991) (lf 3490133) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 6862963506918730334248) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 950349690455752712) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241449) (lf 8781397866791225835556) (lf 15638241449) (lf 15638241449))) (node (node (lf 5436219401) (lf 819744752982736926) (lf 5436219401) (lf 5436219401)) (node (lf 864788446912544936) (lf 783720901484331052) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 8781650092566125297806) (lf 1062965522348212272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17248919785) (lf 8707628905994274553894) (lf 17248919785) (lf 17248919785))) (node (node (lf 122056462221454) (lf 900827140743299136) (lf 122056462221454) (lf 122056462221454)) (node (lf 1515577) (lf 1008901982364893230) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 765686707470549000) (lf 6510288969) (lf 6510288969)) (node (lf 8389615675) (lf 8781713122063677227050) (lf 8389615675) (lf 8389615675))) (node (node (lf 31339370061833) (lf 6862972508620426952734) (lf 31339370061833) (lf 31339370061833)) (node (lf 69823216672815) (lf 8265060181606887161914) (lf 69823216672815) (lf 69823216672815)) (node (lf 1892581) (lf 9002803819577788989454) (lf 1892581) (lf 1892581)) (node (lf 3309861) (lf 1153022668267028536) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11342520453) (lf 3228003) (lf 11342520453) (lf 11342520453)) (node (lf 61027123601455) (lf 783718702461075496) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595131529) (lf 950352989393338382) (lf 128106595131529) (lf 128106595131529)) (node (lf 9224444023324234301610) (lf 7231916400593078714404) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1220755) (lf 837761900606865448) (lf 1220755) (lf 1220755)) (node (lf 1089973376418857106) (lf 837764096744439852) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14027448525) (lf 129756532932668) (lf 14027448525) (lf 14027448525)) (node (lf 1990771) (lf 1062940778772791334) (lf 1990771) (lf 1990771))) (node (node (lf 24741763391493) (lf 927853686511222860) (lf 24741763391493) (lf 24741763391493)) (node (lf 12953526441) (lf 954868679756480564) (lf 12953526441) (lf 12953526441)) (node (lf 1810635) (lf 7674647250169005228040) (lf 1810635) (lf 1810635)) (node (lf 114852675792889672658288700) (lf 936845484885508144) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 128104984289445) (lf 86869740519454) (lf 128104984289445) (lf 128104984289445)) (node (lf 4362575921) (lf 918839885153534016) (lf 4362575921) (lf 4362575921)) (node (lf 1876069) (lf 1098956382189109262) (lf 1876069) (lf 1876069)) (node (lf 3326257) (lf 1044942872669356092) (lf 3326257) (lf 3326257)))))))
set_option maxRecDepth 524288 in
private def p33212 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9746b28da50c1203e46c7877920e6223c88687b90fde43e2412c173009e189c0c942f182e618940238192801b20946bf90b92232097400642e5833e016c697400da2320bc41018da303d2354c3199105104a35fc0de8d6521f643e417287f10f761f940cf800d223a36943009116a23b09a488cc0472231446e37f8728a23320946bf8173032a18946d4830f1b1d1ef63de87e6a22f444c33487f7220717743e1888085e303e46b9817304820bc48818d6485e309041018da303d2354c3199105104a35fc0de817305e2369c02381950bfe188431386251b4a367c6d4866708321c042ee887d1b361eec19c87e503390bc6049824103d2354c88288251afe06f40b9867904760aa46978d9b00b60ce40cd87e30fca1ee43dd88391106200c43e90870406368c0f48d530c6620946bf81bd0bfe188431386251b4a367c6d484190e02193c2ee82f10e3a1a140028428a20b20946bf80f9220a426c0f490b9a1723612882c26d01f235cc0b990b91b0a07a46a9827b04f2369c6978679013243f612e823aa1730c0c6c7482581f235cc0b990fd1a6a012c85c9061032a18843128da51b52441488a882504da443411d80991b3609f4697511584a6363a412c1bd05961ff43dd88251b1e1de41dc51138cd20882882c0f91ae6363c1f58d9aa17343f469a80ed009606f407c8173220a359485c91131b0a07a410190fb1aa6426c6d1832d21f218cc82d87f10bee1dac3dd87e5033e0144016814d0735444e87e8d3502e6444c82d87092175444e85c818b05e6363c18d91118e4a36a2887c66f0ce2165287cc24121f144366b2910ba21635ca85cd10521fa34d40768173219a0be46d4832d21f642e46c2510b84e2366a87dcd65048206f407c90faa20b43f469a80ed01f235cc0b9825f1b1e369488290cd05f236a418d87791b0a0de46cd83eb17b5441612f8d8f03160904076804b037a03e46b9817307260e44114822f0462366c1f591050bee1c240168da900a20c6c6c281e90406354c6d182770c66067c884c2cb220f1f8c45c87faa20b03e46b98d8f1b360fac6d2817320b614846d4831b0ef236140f483791aa609dc5a6452182e6416c076804b18de31c488281b1083e1654290872a836317f401681b10bfa00b43a0811d06b544160b9837d20b543f687e90bda17a438a881c2472203369486ec04721b943fe0b986250e12065400a82fca1fb062c6c7832721b143ee0f482031aa6426c6d18633033a1f943dd87f121f30884876c66904d2369286ccda921971c2439240f982e6098c8658d8521b234d407c832121d943de45d87f081f303e487ac1e721e1435e0f38173053243cc0c885df0bc2435a879c011002606dc2f4823aa1e3098c877c173031b011c0c650ed9b52189484350eb81ce0ba2859c28321663592874c143073142ce1368291051e42ca873c62521c543960b9819481f303e46d4862504c6438e0b99087808e065207ccd5301f2098c8658d850f9b0ccc6cd47bf8836013c313843c86eb106c0278627087d03e66a990d91a6a098c8658d8501f206f40ff8da30c061d2c31987cd0a32146c6cf841b009e189c21f84550ca622243df881b06e91f366a9826302e61f346cf804f210d1f3607c81ff1b4618cc13190cb1b0a1d2c30181bd02da436469a80390c9e220c44287b90f761f8c3e68493001603ea1bac3751b0903e686c8d3504c6432c6c290c71b3e183c01c851b21c6368c3a58633039e03e43e8c7e30f72220c32740f99b0a073c319816d1a6a124c005864f110a1eec3e680f88f831f043e850e384c643860b9861b031d437e45c87eea1b3098c0b9804b21b2369486ec6210329436e3f288bb100543660258263219636140b981950c4a36a486c8d65217236a46c78779049a2bba86cc26302e6012c830818d01260b5411d50d7836e006c11d50d58a820d6a869c56721a316b429450cf915620f2866c70905fd432e02381fb219305cc0c650c782e6013c3138190a18b224c861c8ab0fb543063068037031142fe33e809f047942f63128da9064e363a85dcda921730c6c6c750b78f7a21fc2ee50b584f209ec859cd2f1b4e0264858c679047542be34690ad8fde22e444750ab8b4a15942e447d382de016c142819e8197232c3e940c98192006c06550a98e121ca2853cd431b1e0c8c69a50a582f204fc0a182fea147015c319819ea143027c2ca509f8e12427630b8722906722c44598832908f2294423509b9aa635cc1378d64a133072c0df8d44a0f716ec83d509782da05ac0b78e52a12b11f42378554a12719ec11d50918eda1dac2fe508fa0de0584846c1470059124e31981a0891b124c29e848ca117106c2918623088142260b990878c4e065233ac6770cea1652842c13f028200b2841c56f0269420643886579182216232ac6570ba2195283fc4970955215624f84e28f8b1f1442a507d8b76111c24c84fb09b941ee22384e0a0f31da43c950778932132283ac7690e1a0bfa1cbc679047d04de11b823b028619ec33e8594825b04dc2a0812c872b0e5c2c98394a0e719a434550718c5a19ac355506f822a05140b0506d855606ea835c14902b541a61718342a0cf419c0b48163149d419e5148165182d419609e815aa0c7024404a8594a0c317d42f0905f8096065282ec16f05160e1c110505b81da0bf282cc16b0309) (ReplayFast.packedGroup 6 0xd1c0bc81d71b4618fc0dc806b00da00746378c7105fa178c38585550ade198a390cd730e42452c87c826d229143e61a38179001a350c8a3914d0376190c6d38d8f1b36093c13f90f8a29b0d1c0bc801d05f9451e1c1834702f231c42f581bb00d6019c69791471aca0e440ca8d9b02c209f40ab89dca28f00346a1816b04e6090c044821f0fe622ac3ed9146a0bb19ac82e514b9ae61c841a39115229300346a18d9b1b1e093c87cd0f907d642f288ac17904da445400d8023037617ac180511584da05e48a481bb003a019c1808d2f0be209cc88a514984da17a4321823f1b4e09d46b247219ae6354c39082771b351c866b9872111721f5c8a3cd8f21f300346a1816b049e44046d4870921f236943068183030a429c01d8d9f228b188c2918728a1f305e438490f9001a350c0b58c6f18e218748908181030a429c309860720b6367c6d1834b083601342919095087d448630e800d1a8600bc01d80371b3e34d420d8523224144060b58611064a060a390cd531ae6440439051438cce1a2a880c7e3001a350c0b5832d2202066c2e88d9b000245040c287d911761ff489a5141801a44fc6a147219ae605e40068d430e420bf43848da9227e00346a1861102d6366c6c783eb064a44f60c190bd8fb222ec454c7fd05951c866b98179001a350c0b58023002a00ac07180f101da34d401b90bd227a0bec2f185f10dfe1c343848da90c220ca40c387db0fba22ac45088930f9e22a48a08d8f001a350c1948611228636943bc87210d1d450e0068d43065200dc6378c7101f6146428d8d9f096611028a0c00d1a860904121823d1ac944f60068d43227a44fe1278d8ea27b0e0c0068d431a6a00dc0b58d9b1b1e429c1f5913b030142f60068d4301da34d401b87ef0fc6354c6b9816b0ba6175c0cf800900b634bc85e83831b36363c853824f07d6061c89dc7db227322ac885c827076942f60118d7302f2442c85e8da4a2171994334910b222b08fc6b250bd801a350c0b586652222359412190bd043d4446130823ca21719a43338d650552369a880c00d1a8605ac19683471aa606fc0ce50f9869203bc17e50ed8c320e041a4834b0252438e84a85550c7a198a865c617219543662b38554a11700346a185ff0c224362843c63f02ea00346a1816b031217fc30686110c2636946d48d9f0e12106c571c6950bf92a2e6cf85230e59221e03681b88f730134845419582ea00346a18d8f214e0c2c1928d7f1b520d1c07cc70920b5003607c8d73151606f488a8ae31aca05bc00681e91b0a06544438d8f07f2366c1c387b921f1221e5718d6501f2442a3e6c08f018506565718d6502e606543e68d8e829b22ac443414b829a052c01647cd81f235cc545800d03d236141fc8ae31aca05bc88a81bd1b3609c41c382210f731fbc3dc87fb0595003607c8d731b1e0ffc54581bd222a2b8c6b28d5301f2426c00682031b4618cc84387cd0f721fec1658d72a10f2b8c6b286691b4a18840b9908715c643b46b247bb8dfe44420cac669220100360068d8515c603e484d8d531aca05bc54581bd1b360ccc0ce87e50f761fc40ca90f9070e363a40bc61b21c51f360b787e30fde067c10bc009044500366c28d530f9a2a2c0ca8d5301f22b8c84d8d6502de06f4006800903361f943dd8d8f0fe242ec87c400d9516175c6c28ae301f2426c6b2816f222a06f40068d7304461fbc3dc88171b360fc41b94195808e03e45458173042e186c0ca5137919622b23e9c7f30f7a1f4a888c701222143763358da6a16b0a94033823b0bd206ea576c27f05952b8e12e817315c6186c8434ae3a16a097486e8d85222a2a2c00680f91b46085c0d28d9b15c60cbc6bf90ff1b521d2c57650b584ba2a2c07c8173216a354c0f68093047619cc33c86f6a1bb097486e50fd8e1236a286eca8b040603e487e817321ba1bda87eca8b0406368c0f48d530c6605b488a81bd01f235cc87e8d2f00b609e40cf87e30f721fec6cd91359b1e0fac16550fd8cf205cc04c82a921f942d688a800d01f235cc0b990b515a544ce6d287790775445607c8d732256188488a8da4a26309b40b68333033a066c31a805b1b4e0aa4697512f8cf61652896c8ab112544ae12090e2a25303546975127883644862628440a0bf1064307851b085113060b9905e8967130425985949517011c5454801917220025c4c38707691c8639084a32241064e0b9861b03252a2e6c782f11b5200340b988250326186c3108da3091a36943bc8a8b171219345cf4a898e962a22892c1730325448e3f787b910460ed2890c5190a3611046cf511f80d2155288ec41b088144660368554a22f019c0db510d91761ff2882cda71a5e43ee04c8396a0c318fc6d1422f8c4a063e0b9818e801b43ec87390fb045e00346d48d8f21760c9c6b28d3520c208bc006838302e6024c11e50fb845e003412e8d65217b363c85dc3871b35225e07690cc8f871f0c44b452191721f8a117c17302da05bc0b88d531aca35fc87d81e91b0a42ec0c58d8f06320c6c69a8da901da4334384822f04620e4c1c88520a17705b46a990fb03d236140b990bd1a6a012c0ca8625217543ee0b790b91ac906360b9818ca1730974877400d82e6003485c818d8482063285cc00d02e642e431081930096363c69a8327061a36a48658d7ea17300341788da921de)) (q (ReplayFast.packedGroup 6 0x70412082248303060c88081810c1a36a48908da481f303e46d4508781da0be60bc82f88e43022414282228007090412c8d650006354c07d8d85001a350c0e0822582d6099c6d2860d1b1e0c5c0c187d711721f8c3f78d9b06664532001c0fb1b0a00346a18d8f062e099c6d2860d0cca09646b2824102d61c840c480031b360fa41c3912304491c866c782410fae22e43f787210bd205e40448d2f00ce0a7c16c81b68e4319940068d4302d642ec11244b3848203ec6c2800d1a8605ac0c481810c0e07046d190871aa50eee2d28528877305ac0e0829103390d260068d430532354c6cd81c1226103ee1dd837b01f5065604c916481f7363c1dd83471aa6366c07d82f306960d24196872102f200346a183b9096635940ca824104aa3694049867304760a7487d508b91721f5c0c341958966359400690a71b1e0e0c6a1816b032a1f5c3ed88b911561f8c413908b1b5243b48598ad3053a4542876c25b2265422e0068d4302d631bc638908b1b460714319819d04b242ca0cac00d1a8634d401b90a702d631bc6388194896700346a18d35006e429c6c7816b18de31c4124917311721f5c0cac189032a18446d1908b1b510ee639083b904ce0ee46c780fb001a350c6378c7122d2367c2598d65049231c4637872101f60ee48b48d9f096635940bc83bb068e354c6cd90b31b1e0cb41c1800d1a8605ac8b988b90fae457c0ca8da3041243b28afc00d1a8605ac001821f0fe2131445d882922bd12ce30f8391072619cc259869ca2d30ee46c783bb068e354c6cd832d0e4200346a1816b007645a46b2824922e21f5c45c91738fc61fbc8a65171832a45be3718da2a2db00346a1824902d6417410f8da701120a8c6975169877203ec6378c7107220e4c8ac804522c50ee61dc8da49057175c0d143b99b1e00346a1825507760d1c6a98d9b01f60d2419683830e4205e40b583b911561fcc41582591aca0a0c88943b987760d1c6a980fb05e60d2439081790fce363c0068d4304aa366c196838302d631c441582591aca45343f788b91046050c1cd876907da0ed41dc83250eee36a46d587b721561c9a415c00d1a8609546cd90b31056366c63885af20d60fb44e58165161604a42e4482b808a00346a182551b360e0c0b5915f105622843fa91131aca458e04980aaa2bf0114055808f1a5e0fb41f2c15707c9422e30b908a877700346a1915f1b4a0eec8abc2551b1d0eee8af8da5001a350c8ab916b1b52184407d838302d6363c8b187790776457c6d2872122d209646b2866922ae45ac6d48d8f0ef2458c0068d430c2203ec1c1816b000608943f987ef115622e43ed882303060edc0de83e7070145a68af8da522ae45ac6d48d8f22c61de4577515f81f645a40a1915ea2d705e438482fca2d3455c8b3c1790e1a0bf28afcc6f18e245648af483f90da20fa8b2c29b0475457e390826722bd458e0bc800d1a860c9487e82fca2c314843eb50fb9b4e366c0068d4318e21b8c37382d705aa368c6d59079038a0fbc3c38aaa832b00346a1860702d606521ddc1890fb622ac41383ba832b06240c2819521f5457e8ab817905fa45762f185f10d39455e011801501e2455c6c7824101f600346a18c6f18e2092412a8d651b4a0e4c0559159896e131c2ca5157801a03b469a80fb05ee038c85391571b4a45648718da8a2b300346a1803702d618448ac515b889212428abc0ed001a429c69a80e3001a350c0b590c10fba22843e7803701ed43ee0e28d52a1c71874392508b8412438a17ac6170e4903ee8ab8179001a350c0b5915b065a0d1c6cd8d5301f60bd48458da30c0e18cc0e281850fae22e43f181a1033a016c1368283052234bc6b290fb1b4d422e8ad834b06921c840bc8c6f18e208248458da90e12433430b80ed21c71ca42d6856921c6149a845c0fb001a350c1928d8e88831e1c61042f582f200346a180371a6a03b48668d8f064a36a207dd15b068e354c6cd834b06920cb48ab872102f200346a1816b18de31c407d82ff219a178c2fb870d1b52184417a8189030600bc01d8037038a367c69a8da3212a05440a7843d096a165217ac5f1001a350c0b587d711721f8c17a8da30c660714249819d00b609b41418d2f1aca026411f42f58fae22e444c86d70dc61bb46d38da51b5618d4333829105cb1e1c35440fba2b60d1c6a98d9b06960d2419691570e4200346a1816b002a00ac07180ed05ea34d401b84411b520b94395851901f61f3c45087dd21160622172c00d1a8605ac2f085ff0c2e06246d187d70c66071445c87e305c911060068d43006e05e40b5861103121f5c3ee88b911421f8c3e780fb0a32146c6cf84410bc218646d18633038a0b96172819d05063592220c00d1a8605ac6378c71088210fc84a8da30c6607140ce80a92165456e8ab8179001a350c0b582fb05f21c2407180ed1b5234d43088037065245660c487dd11421f3c07b51578e4205e40068d4322a635941248d8ea2a7363c0068d4304aa454a8aac24904aa35948a9cda5012619cc8a451518536369c6978635229f016c0d1514d85060e1c110821f0bae00240d1514b8c7617f2172c179001a350c0b582e5047e008c04c83011a5e0cb402d81a085cb00346a1816b04da0a6c172514984b208f28a3c44b005943e620c851b084d1c866b9800d1a861c840df8d53037a) (ReplayFast.packedGroup 6 0x350c1898d9b04da05ac19c82eb100e22843f487f50bb634bc1518da70cd618d40c045db8112016c415822686a3000c6bf80071b521c040068d430626366c136816b05360a6414e8d2f1aa6369c19c805b0c6a0bac86d81a2800f00346a18351000e183430383b5a2de36921a8c5d706a2369c1da86d11b490d460018d7f1b361f9c136800d1a8605ac1b98d530bae000c6bf8d9b067219ac6b2829b1a5e016c0d187e51176200c2ed835086e70a6415090dd1ac9001e6cd80031afe001c1b9832d06720cbc6a98d8503de0b5c1c0437386e6369c1508d530c661b5c6d143738bb2366c13680031afe00346a1816b0c6a354c14c829f1aca34bc1c58089044e1fcc455880506a3124c17540079b3609b40018d7f001a350c0b583511b4a0ed46d38007110220b43f687f706e6359414d82991a5e354c02d833903450ed66cd826d000635fc0068d4302d60a7415082a31aca354c69783730672016c3f987bd0345001e1a88da51b3609b40018d7f001a350c00388bb0fb21fc440183731aca0ed43f3c3851b1d0ed60068d4322ae000c6bf8d9b0532354c19c800d1a860ed4249c30b1b1d0ed60b582e9000a06221b9c16b0716092c88940079b3609b444d800705ca36aa003c0070dda368a10bc5eb0e49001e0068d4302d6363c10b8007007600dc2ee8d9f1a6a1bfc8a24351a2421b8c6d182171b1d08863f387871156227435442179b36000c6bf800d1a8605ac18582170492359414d82991a5e354c02d8339038a124c8b08186842f000c6bf800d1a860c2c6cd838504da05ac0c487d711721f8c3f7822106a235946a9829b0672453c697420f8be21c920c0c1a30012089a07dc32d070103e63088da90bfe184c54540039b36083c13683731aa603e4411881903021f5c45c87ef0fc603ec6c2800d1a86000c6b981d302d60ccc898819d033635942eb8216841f03ec6c2800d1a86000c6b981d306e6083c1da909b01f2208c53643b5876a366a1b9cd9b06e6206600191411ae50dce0018d7301f20dcc196911501f636141f88823001a350c0e9882686e703ec6c280031ae60fc407c8823001a350c0e9817902d60dcc13688191aca20a46d2860d04a244f2414c6730126444240cc373000635cc07c8823001a350c12181810fae22e43f78819055644a240ccd73001a350c1218da720ba363a1b9c0031ae60ed46b280fb1b0a0fc40068d430486074c07c882303021f6445d881906e50ed607d8d85000635cc1f883b5012603e441180fb1b0a00346a180031ae6074c0bc82370482209e85e8180877344343ec43b581f2000c6b9817904fe09f488240f981f636140068d43000635cc1c18d9b07e2363c18b824f227603e21a4c3330c6a0ee210fc63f20c1060607d8d85001a350c0018d7303a62bca07cc0fb1b0a00346a180031ae6074c18b8180805f02742ca4003843e03e40068d4318de31c40a18d8f04aa09246d28d650726456407c800301f636140bc800d1a8605ac0498d8f01560c5c12a802f009236946cf86730c2608ec14c83491aa61f8c0e0908a81f303ec6c2800d1a8620a407c435184da0a648b68d6481f3087c07c889707ce0e0c6cd800301f636140bc800d1a8631c40a18d8f076a209c45587db15e607040ed8d531b460d442598d2f02c2055c4e240f9912e087c57c81bd07ce0e0c07c8af30fb622ac8858d8e81f303ec6c28179001a03e46a14af9912e000c57c80fb1b0a05e40068d4301f2296a57cc0fb1b0a05e40068d430382076c6a98da30c7e0b5c0da4af38302363a07cc31d063e03e469a4897801a350c6cd800301f636141f98ae710530c5c6c743e5a14a165210fc8231b3605e46c7908f112e087c6b290a7000603ec6c28179001a350c0e081db1aa6368c31f8b88843f05e484780fb1b0a0fa4001800d1a8605ac1c38a5f0382076c6a98da3096634bc1448089043e1fc445d882915e60cb41f24af394be2bcc1b48afe912f2be40bc8d8f211e03ec6c28d9b07d2208c00181bd05a606043eb87d9117222ec3f187ef10320dcc44b832d066635946a9838720ba2b546d382890c8634bc830c06703752be60bc8d8f211e03ec6c28d9b07d2208c0018af9070e359483081bd214f06043eb87d9117222ec3f18819112d418607d8d8507d2000c0bc908f15f20e1c6b2800d1a86298483081c10472354c2f48b88a11f00348aa8d42a0c30fa40068d4314c22be40e083871aa60a646b24b89853208dc00d81b6912f208c6cd800301f636140bc8c71069208dc11c801b0026008c01380990be219e41808d2f1b4e0cb4089829506e6423c56a83c11385208e07d8d85001a350c18e831f1a6a36a41dbc179112d0896335828d0112088a001c2251aa6000c033829f076e09646b2824101f636140068d431b1e0c5c0c087db1156209c6cd83e9171112ce14f863f03e6445a1dbc0fb1b0a05e40068d43037a076c83081b6800709646b28d2f00060a246cd400384b2359404480fb1b0a00346a18d8f062e000c1db4181801a350c0b58180876f09040068d4302d6366c1c3821f0fe622ac3ed81830c1a099c6d2400381f636140068d431b1e0c5c1128d53000609646b2824102f205ac0ed8da30c7e366c1f48387043e1fcc3f788ab11721f6c41184b3076e00ec1338d9f1b4a106c30c877921fa17f2112c2591aca03ec6c2800d1a86))) (q (q (ReplayFast.packedGroup 6 0x5d410f422582de08920cac177032943360ba911685db05dc176509382f2433283cc177212541d62de907890ab16ec42a4d4382f241d21cbc177072d10e620d8438887f106c21f40f38a2e03ca0c8c173032106e60ba81b8837705d40dd423782ee08da2e6c5b90b9917262dc85c88b8f16e42e341b782ea06da0dac175036906ce0ba81b28a4f144429344a1883e128221dc41b087510f620d843c89bb16ec26e45cf8b72173a229c41d08a508fe0bb823e847305dc11c423d82ee08f211dc1770475137e2dd84de89b716ec26d44e18b761382271c5bb09c51e5e2de87968f1f16f43c747938b7a1e4a006c00d1a850bfe0bc82fe860305e418042fd82f20bf217dc17905f5416e0bc905a82bf16fc0af415b8b7e056a3c8c5bd0f211e562de87948e1f1ce4387482982ee20a2259c175096542fe0bb90bea1af095c86b506f8b7e41ba8a7c02d100a0434097510589ea44128a6c5a90b7215ac28585c8a28b04f408d81618b7e0582832c5bf20c945062c08152a27f11242aa513d829205762df815ca27342ac3a951378c76198a89ac553026144ce2dd84470aa944c619083291d2544b60e88e56a25311d42aa483da25a20f2891c85f118944860cc8f04a22b1544248511186d21ccc3a944fd8b4e13f4264510d915e1d3a419c8330811213e89b884e8eab1d5445688c9919616d4464878aa2171d8c2da83d50e6e1e2a882c64d00ea108c23540e78b7e039a2e5c5b90b9503c62de80f0a20307946a650fd825a04bc08983809713111c5c450fb8aa204ba42fc87910bd42562dc90949ab301a40634d499b5e35240e28d58a1db232c427487f82ee21fa86ec3df06890ed62de83b4a1b716fc1da434583320d1283dc50320f51fe645287f8917f1d4c1abc357117d20c63fa8830a1a726ac3a9508f8b7e046c0a48160a0d312642ca4357918222ba1aac3550aa60d5a830c75f0e3629ae1d4877e94d31ec42084a65820a044c2b4813094c316042c1839894bf143c38c851e8fcf16fc3f348818b0615ec440480f901e297c53285b90ada172c83087b514c126ae32b88ae901f203c4d585a902ca2992407c5bf101e046c8324a678e3a1d4a531c7310fc5297628890d294b70d0c415c38d101a2076460881c904f1d6c413480f94be29942d485b914ba41744d5810b14d2423c8348a670ada172c3d98a6b0eb60f8441388cf1166203c52d882a916f00f4055482b94be299483485b90b5215b42e587b314d641744d58a5d211e29a43ad88271192232c42b88b714ce054c41580f514c6143c2ae85a10a3d42c685883429017232c4054a5fa0ba05944d54a5b8286296c52f50d1821e2be285dc5ad105542ce36190a6a16344dc4054a5b9b46296a855c8451159218646588610a6d429e39c873d0bf9423e3cc908f14ca426e2dc85a9212b15b42e5508f94ce1e9c534508b8a22434241ac837106941ae07a8152a0d32984830d05d02c626aa82ec5bf021e419245bca670e221c6445b4da991a2214e45288529b4f1c6c3a94da38e660d948344823a122208a6cfc13d110d366e28a859490470e641cd82f3104522de5318511116d3616831802c9aff16fc8354d538a96154c83543bb8a220eea69ac3251d2134be1a18c719166203a637c8cb10160d0a5c4c6bd09b52bfe2de87910b26056a57cc5bd20c92bce3b387650bf91c3e28a87650e1d2a2e1468f8494db16f43b487968a53144429445258a22149243bc87910ed22de0828528915716f435f87948d8b1b0c36285fc913f1d7c1d2877e912f1ac435b85fc910f16fc440c11b02b521662d48152902b20dc40a45d3875e174a3eac7d510b121fe339823a90b721bc422c8cb119120ae0828152904f16d439b83e10f15208e11a85fc903306b41ae48078e6e0f243f14805820603fc0164803888e12423fac8c1117d1fc642d877f1166230a3f7c859118221123f4c8b310b51f9e08d906a8fc716d43ad879f0ba61e2c3edc8bf0fab230446645778aee1dfa3ddc8790fa91c0643b8879116d176e08985d58e7e0d622e9c79f09271d6c3bf43b5821e41aa1b9c5b921550d460a3815a830b00ec0c242ef8ace16b429342ed81260a9c85840f98c8e19142aa40f18ed2039e39f8790801f05d43238886800f17c42fa80f105fd00162fa85e900c206da001c00d1a86001c6b9913f05da001c6b9800d1a86000c6d181d715e61f6445d87fd1b3609b489a400385da00346a1816b06a2000c2ff8619031200ec6cf400385da0d4400780e71a6a0dcc0018d7f001a350c0b583b505de001407c8188876b000c3dd8d7e86e7001c6b982ed1b36363c1f5800f22722012073c2ed06a2003c6cd826d000635fc0068d4302d600dc07390c1031236942e885d30baa0bbc40388a1113e1b7c3658dab05ca369a1a8c2ed1b36001c6b98d8f07d6003c89d42ed800635fc00684931a85060630c90950cc5003e6cd80030fce35fa003cd9b04da000c6bf800d1a8605ac0038da906261844380800f07060e2c6b2817705360a6414e8d2f1aa6369c02d83390c6a068c3f187e5117222ec3eb880305da00148a98188801f000c6bf80071b521c040068d430c220c4c136816b06a235940c08d5305420a7c1b98da71a5e022411387f311561f6c402887f05de001400781890bba092c31683b483030d446b280031afe001c6d48701001a) (ReplayFast.packedGroup 6 0x1e4a926c5e305f5492e0c392498ca2491e43687e0a48b04f42d78152a4871d8c46452418b1e132291fc5410aa2123a91ec60720b245840cf52098be21ca28f1c731241120561868342828b442c40a91e2822b051408a815aa4772c2421250a3828a428a91cc2431ed9457e09d83a90ebe457a91bc3d30216368c09d88130f76056291acf9101b63672919c799082548c609e8152a45f1da46a9879089a7125c269522d84520e528a1c1192285457e17183d31056368a2d3c5830b02457c3c845098b4e1422915c56b0a16173a6d1c10b1b4548a609f8152a44f050c0a944af8b3e108c2574da387a6368a912c7a70b3a477a911c73323cd48863b38796a43f1afc35e80c68f031a1c3c0521d8e661cc45e851df8e36477a90dc71b0e322e4a90cc24304a2093c79e52178492092c7c152158096484e31290e4a423013488e485b90b61712907c59f0a3d18ee31e863b0aa948362cc851ea4131e84904416f82de090c0c251ed8492093c7944d35a3da483469a8fc6a41b0c3c1898eaea3db3b5c8f69024919323242e2520b8c4209a487252098b32462a903cfb501aa383a902c55d24071c742cf918a9a4f34943bc8d26a403448c2494b3987c20f8c59c51ff8e3644e63ad91390b6947f63a987010b8947ee3988733179547e638c918aa3ef1c2c82d51f58e12416a8f9c39920f20e5283fc42320fd47c628285cca3df098443f4ce9995634441858ce8a3db0c2c7e751eb84520e6a8f4c2310bf9205640a88d4a3cf15748f2c7190b42462a284c5090b99478e1ea8da2a3c3164c8a051df917e4182697c7371a5e233a8eec4470a0612428edc08306fa044c84151d9828646ba177c431020e0bba8e0d1c10911475e3e1868ca3ab1afc3c948c9919221ba8e9c7190ea5474604c802c9147026445151cf8182138a8e6c679054e08ea8e5c0930475472636091c789fe137a8e2c4f709f22c3a8e1c2fd0046005405551c1808644728dfc41f0b2946f63ce8b2aa3771afc83a51b98d7a136a8dbc71f14d546d611981ab005946ce579878ea3631cc43a94a6b8ebe29aa8d7c769073146ae11a839aa3132bcc3c85157a19e1092586c1d51ef12c2642087e0960f1e6484d49cb8c3e10f2426c84d020a272a0a3c147016e05824e5c9cb109a2c1c2d2856d0a4e14a431185110b72462421880ab234a418a229c4530aa92c1e4e5884d160b16942b683730976149a581c5a90b952b9e0589156909b2c244e5856d0b521724426855b235e2c0a426c9cb0ada16a42e48ae70a0a2c1a257c51d109a12ba573c9cb0ada16a42e484e5161a2c24573871f23562c1483f84230a162c0a83fc59f20fe213428e51af8a16272a8d6c75f10cd46ae4e591a98ada469e2d385090b91231e29b88ce9043208446351a58e0e1c928d1c3650ea5468622384daa33f01e4088812ea33b14fc2a9812ea33718a4585c049087502ee0248623087d02d605a80bb005916ce03385b293972c2c0b2905d139546662d7908502a541de27f9076a2271cdc88951978c4e44728cac10f02bd464e2be8152a323154c09a487590a621d28c7c111229d463622380c48fdf177c3f7518ba1a6147a8c4c527230f012421e51858e1a416a8c1d1230ef536a62678da90f11460605e815ea2ff023c055515f8aa6056a2bac50322bd12b625685750ef5175608d85d4a2fb1cfc3cb517b8ed21e428bcc75b0f1145de29a8752a2eb418c05548bb8aca22ea8b9c5fd22e3127435984daa2df1a348b6c87d110945a63ad87310f1145960a481608fdf17ac391467588d61fbc28e44d98cea1364250515f888e13728abc44509a14556021843a823b126c2ca4117823a045a8a9c75b0ef54206840851c909b213442e51499016368a85ac5990e3a42d28a1c115005944c639891138eb616d2882c623087926ae4d5851c8e5b126426d47278e5a178c39350f38b521722875c49709a143763039058a18316643d38719216b1714840851ea147045407950998ec616d2844c619087941b60d2835a9713125c26748cb807e010c29348c180c6155245dc5a50b8d045e08b802c826f05dc09b48b98ab64412459c73721b90b9631682e49163011c84448a7864e44c2452c503171106163098184914705dc85a48a18c02450a44cc17722911c860b687209123072484c417182e243aa446c1d1214521e60b79112906f05dc879478b82d643020cdc16d033516ce0ba906c85d705c417542e982e20ba20cfc16d033d068e0b681a2833b05b40ce422382de088a113c16f044d109620c8424884f10642134429883210a20c1c16b030506260b5818889a316cc268451f8a1e147a28ec50f0a3917162d885c48b6b16d43c541598b6e05623c4c5b50f11133e2d984ce89a716cc269418782d6061a410c8371041212643c884890d322ec434483b917620ea3ecc8bb0fb121f645d8890909b22944264537916614da43dc8b31161202645988088e072304381486591822192425c8c11095219e4658866905b20b4451486d905a2232420c82d10811f2643687c89037228440d47cf91421f3a2eec8b90bb921ae45c88988e07229c38145dd90f61772434c87d0bb915e6435857890cf219c2bc486590d215e229bc8650a6d218e4318536a2a318cc0d0c16d0341445e087815a8f1b16d43c643518b7e0d42177c51105dd417e01c905e843f)) (q (ReplayFast.packedGroup 6 0x4afa1a0c1db1ad90c861908340a42f090c90b53098f464c2265fc599197d3f3633c8fcc9f9701047e548a58b7a22920c2c16b03091df62b2877ca6131d8c1e185b58e6216d292ec4e109be113c92e53078f62103a86cc51121b1434e38c84d9a1a6147204dc5110b5a165404d84d8917f1cc445f84929cb7106c2fb85e50b5a396a982d3050f561e9c4b6530592e21eb44d449979eae3e84122900a928b25144cb831b064a3a624cbcfd9203a0c7c75449459fd63b4418b901c9277265c49d87191289265e38e871b132d1fc638f87f09e1b15642d087190f4e1fc63f8851e922b1e9c48a4ee58bee17943954e5f919a1fd43bd4d4f8b5a353a27ec41b083e13f2292c5650b4a14926aac41b0bee17942b285a51cb535266aa8d4903a2077472f4ec9883617dc2f285691cb71c9429247838e321e0a6d7c1fd032135566d78f0d03863b22448cd371dca224472d81d51aa903ae27a80eaa5e74a441355239a4723a32972c5bd0a261074860c73f218125de4bb84e909e625e24bbc97f09da25da6a7c5691a9d4a6609e8594a373107c20e91b89dcb34dc6ba8e8303863b928c1c1ff21c1430608985549333046c1ad4987a46e24fa4bec98712fa108c4cc48998126226265fc5590b891e0e2d091830a3d1df62d285268ae31df42b8878295b302c40578ad8996f15848604c93813219e494c4c8f992632dc65f824f191d32de12292f29927335c6498249196d449e30b866299e30044670c01b015532969728ca5049e09546704ca59926094c6524cdb8092187c8934cd9995634441278ce69937326c678824f19b1327666d8c9ca6071aec35a85fca6031a9460452ff8b7616fc05792fd81662912965d2cb15a14bee6928d1104aa32aa8f7c09323dd4be60bc81770739332e6658cbf04963402665c24904aa332a446c16d111933766368c99038632ca633cc6719b94bde2f4823a99b7336c1278cf8a5eb491c32752f384863262972cd0119ae094464c52df812608da961c63f0369334e30d8205194301040c84c9583f24b9263ac5870b0a47aa634c22d04564bbc96181b898cf319c63a81d51941319e0eb92de98c331a46308c9303b2319a630c1df03a63182634ccd3192a075463452f1890a0212977c5ed035e00b266ecc9318ce077466e52ed8c7e06e2975c06100be0ac2974ca250846287a95dd2bb14594b9e1ed8ba4a5cb18fc971c06103714b863348222a5bf078c63052dd9832059451550ada15a089296dc643036932be03381b299170f8c5ee4c6398c632bc63381c31925318e63181bf03923182631cc6303aa322a5a2c0b116894b66333868ca5af133483852d58f362d72969cc9919ae06fc65952d1807e0212967c061036d349e03081b29a4318fc0db4d099a42342468887731a01348669387770eea3482965d2cb0f3a4b363cd8ac6a5972b343d08ac8952b4b2c4e083dd15294b2e1f183df13614b26563879d159d4b1e8b092a6a58b0f3c1e483c314054b0e01085fca5830f6c55552bf87c20f5450852bd80ae4a9295dc3d317b94ae632181b6a56f0ccc0ce52b580ae0682959c7ad0f52316a958c4610ca14abe2dd85bf011e3d22956c66b044530a627b84eb09ea30a2955c6070c5a49240c152a98c5a1942953c05b05264a92431c6670eee1a2a381c70310c529c65388a8107b626b2952c635033d4a8e04780c4a54302641cb5031954a2a842748a9e9f63067c7b2c65110da1fb27a4c05f018933ae32190cc84ff09fc6758cd303ae32521a0c319063a3ab213fc27f19ba076c649427f83a60784650427184e23e44793828b1f6109c6138903104ea3d22138c27104fe3d9219fc3410a6a0cfa6b6c1d703ba35b294fc099054a08ea94ec03320b1096e339825b03294a6e862868ca5330aa411d52978ba2175c3464e2ba52e38ac1918e8aa52f0c341858e14a52b154c3c8444d8d72113426d51318f3644c2257c47f0c32010c21f40eb8ab612ba04bc0eb012e00b2949c55f0b3a1712295c06724d5133e46888d310a621dc267852b0b894a46049823ea51f010c30c847f08793f3614e823a9a9f04142934d379a9e075c0e581e31a6d353e7e681dd038a353a7e6cfcd1a754a369468f3b1d4e090c7c0528da51a09141278e6ea51b3a0c1248f22a51719e48e552898d7a143437e528781da0c02942c6d108254a0e7ae82491d994a060e281cb1cf539f678e8e7d04923dea93fd27f25023ac41298ea0a503093c1288ff4a4ff39f47c782551ef53f3e1e983d113b93f360e88e549f9707f48644fbf97322f941718bc69f733ee47df8fcf0e963f327dcd27f1f961d247dc527f8e9a1d1c7de527d8c42063a2d9c6430b6549ee2d285650b952e7e5cf879d174149d693a92798f2649de3ca873d15e549d635886b72313429c8c451dd8cc2477284cc731213149ce2f285f70e4902f605e80b7005949c6286926f8dfa135c37a526d82ea05cc109526b83761cf43218796a4d3159c8ee52678cb61aec37d493382f205dc1ca893288d71084235526585f61c343858790a4c71c943118526a4c316042c1839aa4bf198424850ab8ea642ac3c4525d893e00b292dc567092149663d88412a4af01140248526a4ab0eac5cd5185873646141ca5253a4161854109508d822a057c0ae8119211949468538794a417011c905524f811e031a859c7912166) (q (ReplayFast.packedGroup 6 0x102c1bd837f06be05543d88867174e3e445df80a1246a038406a90271bfe017c7f0d3230a0603125dfd0ef177d16de2b78084894b16dc09d875f09492f8e18690b08f07098c7e5438fa32e1c9c3c1838e8fb7017c06147838f62486c251840d05ba0b6c37387db01ea040c8648be3173a2e4c575875b0f052f8e9b689450e621a1c58e880f06de48123edc40d025a4e6c9ce438f8f62465c393840d05b61f6c9ba921b0b461ec43ed9361071e3f8407a810321924e3c3ad938b17c615743f84fe18226168c89a812d02620d6c2ab856f00c202140209390871f044c3ed921b0b463f848ed80f501fe30ac9e181a527024e149ad838ea7870d6c1aa873b05fd3f860899135025a0d6c0f581a527023f84723831d1d694d8690d8867174e0d947f0519789464d82027c04f232d4f0607a9226887310ec21c87bf0086186410c45798d9e1e3a29bc5370af14efe07682fea77b113c2aa53bb836606d403580f8a77340747d6824f1da11df62b283bb220a1df29dbc47b119610f29dac623230d4ece04f823ea763093c7695029a052055c70453af8ce608f29b1c3e307c22cea5d3cba707b60f4c5e54ba797d20f845d347b38f664d8c2e5508988f24222260c62709814eb6169840c94bf157452f53ab82864ea63b4839aa74f053c2ca53a58c4a09748d2839ca74700ec3098427107e1f7c0c283b3030d1e0e3438782a7431c1c3b7420f8bc2083a72fc75b1cbd4e7e3988118a73b4984913539b807a4e6612c9162a72f188c9cac04922394e4e39f87949cbf397c898453b8a7616529c1c5bd217e024c2ca8767047941b62db906c985715742b18c2a977f1c9c90d87db22be4db45f183e10aba4dfa5dcd15f1531219e90d85a30b6e2e9c5b89383178604ec3af90610a1e157445e88c510ce217c5df851d08462ee29c8d38f117e4e2c1b78a98a71f2c9c565817d06de3a723c6c49709d21a94267878ca71b112c248534b8ace4772872c62121c946d63d891ba90134d2c3a9432b876615c40be88c310120caa483c17714fe241c8da538b8b464d6a2b8c687076615c29c4c5df22494e1e3129124a70b2fa45f191310faa297a9c1cba716e24d6c5e55381a7020f6c1f18b3ea7032fa41eb8b60a6ff1cc48ff537587524dd29becf431e52093c73b537b889e138a9bcc5ad0b294dde7e58eae871f04ec5b083d7071d4dd61d98afc8fb7168c5bb8b9d15d60f6c3ed536d964e4db45655373834a08a415752638b5a422e931908a935719342cf842313550e3e3af85a3164e0e3c5b04bbf892a125c4528bbea6e3026415a484b817e00b2255c84b09554dbe2bf859102a54d6e38d935b14d54db60be83b31d594dae2248648a6d31ec40784b6f8e321c6c5b7438f8f020eac10e838e8f031d7c3c050d58a7e4352944d2890de94d0e2c087b10f26104c93086bf05b64a2a3edd1310eb61f6c3c04821a6863d6a1c7c821071d42661ed90988f030eac3c051538e321a1c8a9536785ae104a98ac50326294d9627b88c881d304f4832815d011e03a29b1c53f22f54d860829360a3471ccc8d153619a9e16b42b4930f1d9242ec024862326721c9498985f9210921960308084894b1fd432b85a30aba1c6428e84a510c942062798423210217129afc39526bb0d1c157535b917a0f6c4229130894b12943bd44ad8fea212c2d1868709594d662b4930ea6af1c7428f5355843a0e3a977c1052672232c0974ba9878e0f045d452c5a58a4bbc50e5353875e1c6c3bf53518022004c06148038ad61404401534f85920b1c407534d8202041c016534b86ae1dea9a4c65b0cbe2bca9a3c6bf05693c9674292171e494d167b0901d04923b428f5c7691ba93f263998731176d3cb6796871b0e322dfa796cb850e3a304a6eac14323d537166fa8dc5049237521c4cf2d1e8e3f241c48ff49e5b4d1479e83851e594d161c583871f854d0e798874b1ec14d0611e933f8bc2439299ec41d0a2615524d5c55d13553eae99e8fab0dc23eba99ec6eb0dca3e9a99dc2a10f2d4ce66a78569220a4c3a8c7c541231d4cde14c835aa66b14e42a3812ea66717842f48662a66304340794e7f9efa39fc12a8f98a65f14e42a38130a26b14fc89a532d822201ba713ce2707ea0fb47c5cf7d1f0e146c7124e27a6560ffc7c88e270a363e2a995ce371fde146c7fc4f8d9f1a0fd41f68f7d1efe129c7c14f8da6520ffc7c68f8f094e3e2a994cff51fde129c7f850fb8a7a43ea201d32907f6100c7c453299ef20ffc7ef4f739ee60fce1fd83f308063dea7b9d3291ee60ffc7e8532987ea0fb47b85327889601ba977c3c125dd4c96248848b0c324472988c5ad0ad24c42991c05f264300f4042531f8d7e29b298ec16902c6294298dc16302d22922533c55d14cd4c660b1816913f54c5e466881d07192196287859f10c91d463a8852d0ead4c5636091a0a35b1cc42d1871b075e1f8a4d5c9ab0ead41b609d91ac8f0715743c148e18e7e044c1be906c91bf237c470802c91ef23dc47c802ca627044403d812ea623353c987862324ae10f2119c233045202aa26cc5630b3e108c38e84d8a61f0414845530b87860e9498552098bc24822986c73f0e720bf2985c7310b3e1c643f141198b46108c86940e9823203a401652ef877a0f0c50752ab83ae4aaa8f1c56123c542d62b090b4a57f05d49774d6d8792) (ReplayFast.packedGroup 6 0x469439285f9210a462a249c3e125cd119e08481630ae2119c7e48519019615b42d485c90a1614142688f2d0aee202c24988cd104e2eb42558baa89270424065856d0b5217242b881630a323cb440584671f9213442bb859f0aba195c3fa850f094a483c249831916e9119e06581130ada1d4c1af813500e204c407a81630ae2167c2ae85190b52172427281090a161414796851f10ae21743f490ed108e230c405885300f222d42118467088a302c4b1896510bd22d62cf855d01ea147c3f488c317ea25744af885fa2a62014050884c90a7214c57388b91541214e5bd836f15391d4e429873102c615c4065856d0b52172408484d18b3e157428c85a90a163cb43a988af0cae13442118bf516f6477c2878bd290a7058c2b88109170e1c742b8810902c6032c2b685a90b92202e285850517ee30342118ae710a613423abc42309a115de5c28365176915c606585338f5e426a287c1430aba195c835920e8197058c06544d18aba167c28e44958d7a1afc5aa446b81064772232cc5124362e6a21cc741227d046612e91628197042421c8bb102161ccc08c8c190b4625ac4b48b810e360d948af8bd708ca11ac6078a67240a22b445780cb10161fd42b8884d23d62d2405783dd02b215dc1a1446b8ed216f40a1856f0a22353c2d68105261e0bbc311820f0e4a429c384933108d60284401802d02224362235c4a322e911960848439176230645c0915f17ae050c1b2871b02161ccc08c856f0b46306c3db83e1104e47fc72f88cd119e157434387f518e2303c42684930686041498782e1061a0c2c9d28e1c887304245c08113023215bc0848c1902aa1c6c21c8bd708ca1c9c235873f01e24c7c5368b490db21af40578c07019213ac702446b82121194607855d0e4e04642b7811308722f5c60c871b0b46306c3db87310eb6476c552836f1fda47e49bf90ab117e0c8c1f1869f07663b5c5a4884d04c609749af4465821204642b7811308722f5c6a7930f0c464694392870921d110e660c871b0b464d6c5358c1b117a16f439f90ed0872303c287906d092a125c4528c068873144486c913308861344603411982122e040848bf10ac63064251871b08ca2a9421c8bb10e660d9408c9311181d119627a856306de01d432689ab0eae303c45a8d4f108e11aa21cc10918321c6c5f884f50ac6168c251837d08ca2f5c2998c0f0e4e108c28e87e9118615c442682d90872411481c88498f6e1b6429ac73f14d914ce2d68569020a4ce4465813288cb0df438d84f50ac6168c084838302764d6c5358c1b117a231446188e10196212442f887b16922cfc05781590a6614d4532875308ca303a8c5c595012a463a099c11306fa04ca8bbc19916bd227e2d1889e98a3486c38e8c5088cb158c2cf84230a3a1d2c23244d1892e02c426844ab8b3e13ac24b842315ce12ac42851478d82137a427c56315ce213c3a9513b8736444633e84a09a3f21ec8bb44d189d61342573c4f5092e2b9a599c71b0e322cca562cd0719c6094c68f4803883a451a3bec71b158915ae2d485658aca495c3be45018a02111c2b591c1100542c630f86150911428639f88aaa07f028408b50358f5e22aa816c7af23e12f760d282d5268d2f4e5ea8bdd273e2f4a789c6610ded3ad61218eae9cb72f5460a938b16fd394685081369c9f1ccc1b387528f03168c3c04e4b879e0f2c5b04e47834e084a715c73d0f2d36ce2d6872696770f2c1e38b3a8aef0c342bb485390a6217259fcdb307960f0459f4db397ae0f5c5a44da38bbe085a6cecfdd06463a7268ace2b1d263edc1888e3298df396c92b90848213042462dc7b52135314e7d680d51c152f8e07c81b8977f17b42fb87432679127e20f849f10092e5e1bd840c958b1c645cb432b86d22dc2084d19702120cac6288b9b0aba1c74534835f06fe0dec5648bc922221ccc4569205101603d46d18be72686489a195c32b232e1c9c90d81550946104c81a82db05ae055c707808f0186219e00880aa82130cac8cb886718a22e6c62d8731021203d4902835f06de105c16e8ac882130cac8cb872718a22e6c38e90250e6239440848319061a0dec5338bc9115a042c1f08c6e90cf465c393832b243610441bd8413206a0b5c727481589c61b6426e438f811e1f6a195d197065631445cd871d0e4e167c2ae87b118b61cc440a810901ea462c1b78ac905ba1032084c7311736465c3938c5102120e3a40ac7310e3a15741af837b14ce480c5e488ad02160f8440588151ff104262b787310e3a1574096808302622b24084811306de2f2453392031fba0f845f1438f98a22e6c38e872709462c2c617842309b2401418c8e4a8657219c0a19197071e486c393840b06f60dfc1af87b123f62efc07a8129024a46148f38c5317262f0c562832b07c22c746898d151f22367411481c927763c225dfc7b110ce0e0c8cb838f24361c9c1bd83e7244e4e742c08bbf04823754130825d1b66393c7fc8e471d6a0c8c89d878a9c9f4d8c5e583dd16c136ce8168e4f203a3b449b1832317392efe1c78867273a489c530837b0f6247ec8cb921b0e4e102c1bf835f0b46128c8b18011002a00f4023804905fa2efc2f185eb0be21d6c0dc869d1b661a1c57a83e1246936ce4048f131f5a40747688db3207e15742b181c927452efe9b68b9c90cf465c1c7921b0e4e))))) (q (q (q (ReplayFast.packedGroup 6 0x2bfe3da8508807f043c88b815f15fe14fc01f4d5985c64c5c88548818ebe0eac9aa40e781ce164c443411d823a17f226ac56d023616e439f8887110246541a8858d0b92155426a8d58a7df07e404253ed8e6647729f5c5150aa943ce2b690f2a7d3044403d9082a7cf407c757824b1e854f9627f907722e211343e9c6970bf91c863e98720a7c70a9431f90cca7c3186421f53df894e117421253dd8ada173a035c541069a01aa9cac6192729218e3068862a7b718fc0355129890e44a2035c00f037201ac2aa53d98bc2178c11e87430d7e0aca9ebc3290f15218e12a8863218a0622982d30512d626843d4899ca76f11fc9db4b4d969a4f5c5ae87a916914f5e3d587a716952d365b18b5f0f5a2d32963d2c7030d38be5f884ef180d13463d384d0862b0c549eb93d9064a0c2c7174315a7b64f7475683151d194f7618683271d1d4f6e7098e17061e386a9ecd3d71c5a0c4c72153d786520c8c1888fc49c734f5c01b803b1c714f5e70b80391d454f561a78c94a7a7017c9e8d05d01894f3e3088329006e061a9e6c607030d4f2e0e08186a7931fb43fb93c7833e002411153c58b2605828d9c6bd214e46ca9dbc6190cc5122e2b78803005a01ec2455095a12a4edc56350958b52425482e89bd02c61ed455353c380be493a9dbd05d276705944de4ee9838607547744e31a63227c40b28b809c3b4ecc7188e1d061a3a42718c323061638c29d9ceaf1c8a0c447e353a59b32117c80353a3804e0064055539f804a005c055539b893a138a9c8c01d0046031a54cd23715314e3e52b879d14a94dc63d39370a7171e9c38d873309a14e169dd81b50c7e319a9bac825224a186c2475373813208fa9b8c71b09a14db610c821100c206ea9b1c14922f641d42a98c9302c1025e4628877197d00fe09a813100be00fc04b53618082064a9adc199150d4d5e04c8236a68f1e843d38ba282b304ec08583d302b110b62d7842ca563180431992b0a67b1814446842510761f9211cc23926e208f2851c08f005a428c3ed52b7838e4ada98ac67b04794c4e9898e8f1f8a0c5c7de5313a6263ab41828fdca6270c0c1858e9ca61f059450752e78b7e04f48364a6586f62992962c13d22fe058214bc199052d4896339866f0735483e26d84df089e030a906c01b036d480e02d8279033d114e07c8452a3ff02fc28651fd8cf608e2770c5110a2a1caa1a2c73306d20d1271ac0f10e7e08fc33d878e9c671da43c74e1f8c2e368c3314e1586460c941858e1f1dce47d47704ae188be109256ec25f21c92b567198e35064a3852569cae115a60f9c8fe89c3021e2b548d68adc95ab0f0c6bf8ad4a3fb058c42651f98fe214b43f151f18cfa08ea8eec5612449471e0a180a3015247ca427caf3109d30d661a879d0f562fda8dfd1bf0f56471a5bacb752589476e2ac920c9f9315647e44c2b8ac230aa8e9c56f2625472633e93b298d305d463446758ab619d25abc0b1015e2d5a61acbf50f4a30d28e3cc1d0f4a31728e0c5170a2a0bf28dfcc1f0f3a30728d2c49926f5468e3d891d4a32f186437b45778b76126427f85770e592f162b08bc49a3f347c4115191849e3b128c5c55106b519063208742a15719748555153808e046289fc769028616f41cd8e5125161514536513187c644c2875c71126b23cb2869c59d20c142ae32c85fc966f1c7459b506d8a2646fa835c6bd1cb541a62788beca07340747a082471f0d15e63728578a05b0e9c5ed4fed8e3a468a5e2c59926ad2dce5b78bc50e3a2dca7e4c5990a39369e1b68da69cbf159c2444e5b8932471a6d4c5bb20d1366e24c93149b0b12648e4484b897e12dc26d40b98172212a68fc1ad0569314641d888489f7126427d91a0885b13fc24c844d0b76111c8b887e90d2e10b483b47e98bfa42446cd47018e3a32fc38087e8982b151c0888d848f1b166c3c648978e1e225a602c53f23212fbe1f18b4897a7187c88e4baf9ca2027411d44378ad2467c293843700592eb6019860d030d2eae41687ec8a53149c8828528975303d489a4b8781962ae23aac7310ea92e1602590c896ff21f444d4b7ba33a1e5a5bac3cf17512d560e492bc969f4d3452e4b4782f205dc1ca4b4380964e1a59fc2af05662b9e03381b8868b042c1ee834494cf1c6c8d14a5f87ae2d3a4d5c3e316851fa61b787e88fab44c43ea880a90131cc43ad90d30956129c404495d80be00b2465c55d23a522e61468226916b12ec585485f81622d6242ec56f262600b2429c0670185214681686bd0a0a15fc2c084db0a9e1e3a427c6c522f9212639f835a908f050c85d480b8b42297a3f4c64d0ea11d4e2158d4e8aef150c2ca4571820a04ba2b2c49b046a19fa21ac7270b1e16048d284350c3a1322287c82d0fc113462ce84ab8ac247f2252c84901e1119e35f917c888b14bc68f43bb89d243aa084c6bd0a69032e0658109020a128c2d485650ada04142518d4f0b5217241dd8623276e106c28882ef0ada04bc08885a90b721292084c16308ce032c84d8109088a304c3d78e5a888b04240b1846716fe3cb40b1810908ce032c2b685a90b9211145d7873306ca45345f7884f0a0a3012222c16308ce042460980cb0ada16a42e4909b229a2fbc27287af0a0a1bc436c8c15180a1cc43ad8ae7092e111442788511b520dbc25686a5154621349b98b46894b) (ReplayFast.packedGroup 6 0x15844c783a90e361e9c869859d118a230c43b887b0b8a13941bc8fdd06de240c7648113280216ac4bb4379931a106c20e835f06f21d44481864b0c9a397c4bc47f1a4e626341b28733083614944c591dd131d0b3e01585f705fe254c4c680190bda179401085190e3a3b943f8894906ca0b8c7de837f120606e48928eef1d1e06640df817d12463dbc16789088fe326342ae802b0bee0bfc4a9898f0b421d7c1d4837b1f8a03d478687f1160e262a7e2c5191dca263438e8fdd1c860c1c7e25119840a4d82862c6670c1a1a2c862929c8d5f19cc94f46ad8d5a175c3575115a22a46fc62c5115a56630843d38c1a95c71a645715103853e4332775c82d0fed37f6841856f22292d9e12b8dae96cb08049c34b2d8976504204bc59d012e46da594cd6f164b03546964867811e219c9274b218f364dfa58dcb1b0f421e9c5b34b1b96ca1e745b14b178f3644e20b6c16d0c6a440a58ad24d22492bbe69f81c91cad27668f9823b0be20bf2428c595096245d2415c59109911ebe3d7885089b313644158b2489b346a458d8c5b109a2ca42b685c1007e14cc2d4914d01962cb457d8aef13b21cc41b684d9021e4bbc5904b118b5e4f0257dd14d15f52c3e285837295f7426c57d87b510992bee5898533162e16a42b685c1007e469c5878b150196273408792ef1afe2c449858afa9b9b458494e403f960e00fa229d11908a5246614d935689ab042c26a4917822204d2487c2e31f7900fe01f91bc82b343140c2403f921e373448b891902b21e6401f816513b1379e13d8eea9b9b243c5924ae18e720bea52dc03515c12456358867e92272b546a8490f94b6244c5698911121e05643cc8b23007e2754057891515fa03c483a8af50d7a0f740648de706ca2baa48ac79914b6244c569890f02b2244401f89d5015e2c8c1eb891515ea044c39f835b27261e4432186bd15e603246f3874d0e9237f430b8dfe922b244c3cc890f02b2244401f89d51646296c6e68ad292271e9c3cc891302b2245401f944094b70564a1b884d05ae4c1a3ddcee31bb20a1478d44d585c604ec1d48a5a82b348dca1f9443160e50d44078b2309aa2bd43cc8ad3033241744ea834507ba204c3dd8159160e46f2a21d4430f4e20ae0b2905d13b10cfe415833ea46f1354a1a83809b9b02bc91b8aea82b302bc0ac8afd0ed241d471586bd01923732a21d05d288305944eb543f8f324d9a489c90f12261e9c48b49159222245448c415d82be05742a985930f2150f628191a0a877185c39194398bd6198a962c13d258a376e022815289ab13541bd884c95b32bfc34e44d5a87250d44078799287a42842e08ad3057e0f9c9c986bd09aa50ec1e580c905be2b646ed44d5a1421352a1ed43d0f3e1e8c5945435960e50d2a1ecb2b0f522cb2a1dc9d70f522762a1ad43516462c943d4943aa86b50f4a1a943aa87b1eaca1dc37f109946f68de943b164e1e6c592543b8f4e1e8459651bd964646f45945439a86a50de3d587a9164550d659287ad165150ce90780c8a11312ec84454318c32461aa17c2a1257150b60188076a85715541a78be2a85318b432888830a420a1c44650f990d61aaa7b2c1d11ec90a8e01e808f26460a8c9e984fb01553d96319845f0c163d944464039807243e2a13c6d7056d3ec60e2863300b63ec2a12d359095d508e23d9410a84321043e5807694bb012421e8a5d2239507e445941d8f9201daa0dc6330fa136be0208daea833010c4e55417841e1a72a0acc510ca9504e0b1905d1481504699c843aa81f0a7c429540d8c26109c584cb09030921261bd8848a81716642ce8b94a2731c643989138a147337c66a877919c541fe02f803d214519de2b1871920fd128633b84a0a6ab04f49aa518fa31e04d254dca9b07ae0f644e04a9b93660f8c54d53c794f6059482e89aca75305e40ba835495c31814570505382924ea22ecc5d90341410e31a866b050e4f1a7a6cf3b1dfa0a146f947d18fa2067a6dbcdb720a6117c8214d659e9a117c6b24eb988be3ae2715c1b525b638aaa04c5ab08561322a03d0231e860a1c782540581821e5c2c7859309c615440b04a638b421c645315403a382416c3868594a803020c841429785820a5a968c067054a06ca8c0c1112301452685f8673005e08f2860c01f004a031a796cf2d13fe0e944f74f2d87420ebc50d4b378cd21c8240fcc11166d15ce28a82fe888b0184968438d8ebe1c6c1d7836d05c61ccc1c6857326a6477c45e852f22910e36399838d14b6111440f4c15982227f259bcb3713fd250649d89409823304452a871f1495304638d871d14992d6e0b188f4966f1c644fc4b338b7a4302460c111118126a61c09134932b3cb460e8c110e3e2e0a4a0c99512821c7c4d44adf82ea05dc1584adb96662cdc5ad4ad7821a3052569cadb0ada469c56f8ad70b52172c3da87af15a6213290bd4012432485c78d54019cf63aa41238e68a7ff3f7c75781c11e094ff60658b529b3b36743a68749202d3676812874b20312b560ec81cd1cad229e56a88a71b393a2e1928e8aa7f70c3c98953f9a7f20c2418f8e8ca7f33a4c1898fb6a7ef0c844538fdc9a871cfc2ed8d430f2119d62118674a7eb1acc8d052b580664ad48b09058a7e709ec35553f1a1da21145c485310f114d562d4815301d30114074531783e63482915c7b52455)) (q (ReplayFast.packedGroup 6 0x7042c6858b0a2a145c18b839b060232e41c282e905d6002c2ec495d807a144c28b808f12b926464c78ca3049a32324c7c2550492332229dc5390a7526360e1898b8c6a4a9c4bbcbab0d5524be9249058925b14449bc492ba22a229c3d0879b1831249661987ab1859229e453911492133f9c808831b2099229e3d287a30f3e315a190c8a712120c8470b831f1c85230e46193f92625230e9fd88c29213229c19083170636386a475c18511be400246dc1f111d5217e39d914a90b7116c477477b829246ba3abc0af10bd13f627e88da8e9f16742b0885b12ed140638c875689fb008420e841f0a0a136c34f87af125e17941b9892b125a2494398879b0eb625dc2ae87190b42233446786570fea21ec28e877b0e9e1a0432584fd0a022422494c45f1b49236e494816520ba236a476c08f09ae019c47648a18c0218b4450916d0ca101ae2a9806a871b1ea41c64989806a4cf2477c03b11dd24563b38914930f00eca064849822621224c2c60b27bd25fe1b293ec918b166c46249038c26240a46ec24711b9183e24e93f48073183c01c49778f3645a24bac70505e925960208b6492b3098c8c1426984d249f204fc09f2221255e04f91f092a346e401044fd89fa00824a4c2c3057a213249fc2a5219a17a494f45ab95be347a21bc5ab086d06c69d481b092771ea46d349238f524d4a48fc55d1fd924462d091b690331d0440c4493879e124a481c03b085123ee0658a0091f306b41ad43f787ee2bb247ac5af0b5a4472477c61324760612475c061285d23a627a868c91cf012466d84c524b6272a471c2ab19d5237e306905891bb09cc04492e0915f3a7c74b87471d3921d62df85950a8e056a42bc18f21921784009823c8f67430c363c60d2539174e2b78081025d149e15492a089db0b2c883819c894b29245288719149d0de65158a250e3228a2167c6c7280900ae4b289a080430de427684a518b600ac0aa88f5059e009c01080c50bee179442387231276149a298c0cb1305149e0588df902ca26844c180cb09d61e643bb8e051c161ba420944ed8bee23d42f284a5108e1c8c62d802b02aa0b3c01380210152031449d80b11bf205944d08911076624fa1bcc4a5005623d41bc853112e225ac293876912ea1e6c48144a58056215c27685d30f6a12922e9c85712a214c60b1802a89db00ac42b909b094b05944ab437982ca00ae82e802a819b354c536402b91ea0de4479802b0f4e23e2015c2cf06f223cc47a802b0032008401380cd11be158420d8d4f09e223bc65f887311ba21ec7f640cd86f223cc47a82cf0ba6239c29882cf11ea215c471837911e6174c939802700421da425280f108ce14d49728923019a236c36d856f103e23a427690271c0a09f47d1453191f61cc43d6841b1a9e13c429888ef11ba166438e84aa8ba7215c471936911f60dec167837911e6009c0108b97082223e406286db129223aa1bcc8f91aaa23d41bc88e710ae238c47787190b421ea4293876911f61cc429888cb115e1fd42e988dc8a630db446e437990ae238c47a8d550b5223bc91387b311f2157407a88fb0e621e6c1bc91e48a5b13a42cd852d0a62171443a8b8891d71d6c3ce84f111d6238c49086a511b64e8c168891e9243166c24b84cf27e21e24437852d0b89247e11482b292132484211891e91eb256447a890912b223d40b18c5b12d9256642b90db12b124260b2899c90af242442b899d02ca417447a485798b6215a4b2c7191325253616d80aa9213259442b8c5b12120b3c01580b112ee26943d88979130e25324bcc37b1a8525de0b2890892cb215c4848155059e009c01080c502ca02c41ed8c5b0836353c2fb85e513261c8c4d087191bfd242642b82cf20ba316c479896511f613c44844965a0ba106c6a78857059e17dc01385e50042031447c872312c9242620d8d4f11de316c47987a111f2025c48449658836353c47787190a661ec447987a71c1e481c05982d711b5254e79c8f21049e39b2484d05d11b91dfe38c877e91ef15bc599485790ae242429985a9070617cc2fb909b0f3235543b792e723522d6c2d485f7070617cc3b792e70b82006401580270042254c4c280cb11ed254e2d485f7070617cc3b792e702c623ac47d930b11dd242642b81691211252637886e7101124e67a18f89048e407a484c85720ba2422491c513083a15a4599490982c623ca42bd05d12da239c42b8165121225aa42bc8e7160e215a3bfc77f0fea4432484c5c11207032c8d4896091db0aac06348c58ab24202461d31311863a2c9fc48c3a6260c6c9fc485782ca25aa404c41b083e1d462d784c88a4f16e42d4814320d90b3e167896502c6417447645258ad2149a167c98f131a14944c587a7059e1d441af87f113121c6440480f523c6479c4c8872f0ed21ec43c848098ea20d7c3f8898d131214944c582cf0286054c2d7897f10124d0c4c848098e3216743d3856110111fc620d8d4e8ea3106c6a782cf02861d4407a81530b5e4e8c16d840c8ea326344c487190a4a262c8ed8857108a32dc2fb85e50e461e9c2f98027004229a44c887d522d2103416b82db1246031c11d80d70516375a292c2cf131a106c2fb85e50b521ecc913899101ea1c94398879b0a4a26248f3837986be1ed420842cf9272254c16789890bee17943f889490e4a263420d85251316) (q (ReplayFast.packedGroup 6 0x332465e800b191a14441008965024a20946678c8919861de41ac40fb8016323418180fb040232ea018c00b191a098c01840fb80163234186830f19122d0c6674031801632340ad822f01f631940058c8d02b648546448031037a079c0fd81ff195a32ec66380570c6605c4661845f00ee1f1c29081a1065a0cc487f8cb882e3002c4588c8c82b703ec0058c8d199e056c0b881bd03ce07ec0ff8cad1976331c301874b0982331c3198c6500ae330c01a845f283e194a0b8c00b170a32320add33501f7002c6468fcb0016098c646400b801632ec17583eb0a2631fc07d80d5196903ee0058cbb05d6081c2898c7f006e12bc663815b05b605c465681c500b60ba43ec87e501f645420b8c15b05a2002c65d82eb040e349c6608037095e331c303815b0482002c65d832d068e32e418881890fae20040b88385197918ae31992028a27144c66782eb0a2a144443187288a27056c1208037095e331c303832903121f8443687d70a420bac0058cbb0c56330c2898cad0f82081c40d47c1895e331c31981c505d6010c3f0886d0fae14842888cb5240631fc43187c1087d218e2f3895c903712bc6638633038a206c63f805b033e0a3c660481b85d6010c2578cc700be02143e0c4550d45144e289851705d6010c0ba8061005a02840ad46a38c0e071440d462b82b6090401b84af198e181c35144af85d6056c1208511095e330c01d86130c5632242e88ccf0d47146c19481890fbe1f0407e462b85d6002c0928cba8b8f16348c942eb85d6331406e8c6485d70bac65a86ef18ca331c2e38cc718ca00cc0ee82e90fc221b4303862b198a1a8c9548ccc8c57319401981dd05d21f84436860705d632d40ad800b1976034c63f826719924ac43288cad0c5607bc88146a385d61b7465a42eb98ca0bac63288630b8e1a8a431cc6510c61a8e66386d5198e319466686a30dd63342431c1d500660ba40688c7f0fc221b430392a9199a23b4656881b8c661942351c03303aa0ba43ec87fd02b609041fb8cc08b1309ec5aa42e982b60904174905887d70494644415b87d616240ad857d0a721bc42e445c78a2222d21f5c15b07d616242c585450f6e1b6c3cb458987d633442c485c70bb324ac45391bf182d171e2c585450f2116262be85390b950fee22f898887d70fac0ad800b197616342c585890a8a15f42058cc10f220e6c43a8cd1197a1dd419289ff17460f6c5bc43eb999e1444393415b82b632d21acc51b1729056e0ad8cc703ae32f4127800b1976203c1bf83ff1099056e65e824f001632ec0ad8cad037e203c1bf884d07d633020adccbd049e002c65d858d0b1607dc40781d518ca32541a38cc1073632e4185838515c9002e0058cad02b60d6465a817507f631fc06d895d18c90fee06880d918ca33141bbc03d00c207e4978435982b632d40e98cbd049e002c656817506be05ec1ac826b101e0ddc10c435982b632d40058cad02ea0d64632837792ba035463f4359998e056c65a8cbd049e0d7c0bd851100e208644d0845f19b6330a0adc00b195a056c66688db18ca076465e835919a20ff4368898f007e0b6c6688cbd19921ddc16c8aa886b3056c36d8ccc82b7056c0aa800b195a33040ab8a6918fd056e34f83fb02b6002c65683590a86162427184b3198e076c1bb858d0b16151465788870f2e27021fdc15b06b20fec2e385d918ca07644318ac315021a8c40d86ed198d218e34f858b0d4315143cb45d982b60fec2e3869f06b2002c656858b0a8a0184967863f198e076c3cb8ac30de23314266924f18fd171e34f8359001632b42c5854519a21e3c2e392cf0c7e331c0ed874d159d171e65e8cd10d3e162c2a2878f0bb2150c2be853918ca00cc0ec88631586332437486e3198a171c24884ef09e22ac21fdc00b195a0dde0f8835f026b151c29c813482b7056c1bb8cd106b232f40058cad0dda331c0ed862d0d4222240f883fb14e522260ed881b8c0e176428888888d431bb4663862d0d42206a444cc6500664f343f0886d0c9e19443a5845508be333c05d8cc29037076c3038cbd0bb21bc43738cc5131e33240c187e10f8621b4474865086ef0d6465e800b195a0ff41bb881b0c7e07cc9678c6503b229cc3528aa09037331c3a6930116950dde65e83fd0d3e17640058cad0b12150c27184b3198e181c0ed874d0c5a193c444881b06ed056e6608359197a16342c585470f0e0e6c668815b142a0f6416d86e7131e270a534c08f281d285634f85890a86277c3528a150de2136a4d2c48526410d6616b8cbd001632b466083e90b1a162c1cd8547053e058463f82a1199a151499d85150a2e0d6418081a502ae26d451681db0f0e331c3768cd086b333041f4835f0a8a151c65c8359070a0cbc5d248b588aa117c2308cc3116a33124d0c5d9001632b495580d1199a238c63f4611998e2a2466745d9862e32f22e8c6171dc10d6e06d8c6485d7037c66242e98bfe18447708cce8017144400586130c1a330c66d8cc88017002c3f287d90a8a0d7c2a3819706b60ba40e085112796060c01d8cc319b6263c65e400b8a8a0d7c2a3819706b60ba466083330382144400588010fae0bac8a881a1198e17449e5803b0066330c2578c6485d70704288800100ae4f2c9e68c650c26331c2578cc285d30c148e08cb8801732f466083330a8a0d7c2a3819706b6) (ReplayFast.packedGroup 6 0x23cc478910d1a9e15a42d69359020a42ec09f8141276a495c42e510d894a392a87fcbdf01962f92003c0070b29434e5e383d31ff542ce5dd915f1715422e1b78b8aa11342240659066a113058c5fe4a35946a108c526508197fa032c60b506f87b60f3c5ed506d81aa37ea813cf8901b636627f6c26b25e647248974a6f94de3fea3b7c67b0edd1dfe398875b0efd3f469748a209f9f330485f4fc38392398a025c98f2192012c09648f98e8223e27d1c3df222531c675483051f8531768488fa29167233c63888b28e3b1c7c38e8c5c9c971c9c8124e0b9c96382c5294fc782c628726aac1bf1d5d12560c58d54816302bc05884949f8b294450b838d13f53ef633580570c6a0a1c7dbc19f17561aa2727c74b1f0120ce1b388331c9d3ec63e984c89f4747a41cd4de38166378a490c4e912412cb60248b2c89ab0f4c26a4f258c6a4fca789c1c3256935663b18d58982b207c60a4f0d965e49722b2c76d0ac93c2630092d88e9f1e9c3a74b178aba2c5a035c54700d53bbe0e892b09c0b1074702439f8ed20e7a3e3c0330f8d261601a89849dcb0124844460f8a06183a770c6b70d621af401085fc9db3177c9ec4ec9a7aa509a75ac49927c93a5e01b941e9d1f0744a1444d58ebe135256bc54d15ad35661ea8d589d17181c7d84e858c3a505a33bc28d25ad0ef62738676871b0ef41c64e798e8239e2401c80309212d6e07c8b5a9cf3153c39d91729ce31334149898a96af2d5c4f480b3148532f63738f7a8d67044c65e449d8d6608c424e4e058bca17dc7024e6595e61e5a2bcd0a70af132b620e841f19591b1636290b29bcb3f6c797828d1bc9397e5ba8ffa9c874e448374e378dba404208ed0910239386e94887289c232d4c5dd81991571383e0ba8177055911ae2b7846a9c170f341e789e69c0b2a2420f91cf0041375e8048ea5038a3bea28fd2010a3d369e35e907a9b4b293c3d58a549aab177c32f936c9aa73fec1f88fde9a871cfc3b487d09a3f41bc17e49998e7e2662167c2cf0182154c0af4ceb8f261d9c9b94a8b9bb22a2c78d43eb87d63762668c7950f26154c9e24ccfa2f6154c8b2439f82920e7a666c4b1097a1652664cc7f04d50bc6178826a90c73edc77883391fa120c64188862998f4d6c5b84cc5837e3a9224ec49d0cfd330e0cc8f089983163c2c88398997b045405a815e9977004c11f47d38d261f4a65cd1ef169532b627180209873141c7894bfb86fe4eb251ccbfb14712d0e1ed813b0ec632b2484c90920223f9c18b83191d8a2d0c7264bfb97f6059461c4bfb97f628e682e8a3897f7058c62d8bfa996b0dfc2064cad875235623a1c45301f21d0a64fc34f069a114a584cb09120524060b9817524da1234448890109f22412646c2fd062932268968d3e98ff011c0c94c7382f205cc18a4c659b323abc0ee901898bf3cbc1428de4974b42545d28aa7154a1e845554ba58f5a1e8c5654b5584863d025a8ce11064e3a1a4a9c95316aa09245a84b5596aa3a925d1c7050e852e562f19438971335bc1248d5c96cb3cfc1408dd096b72a241574b0d961a3a7c74481df1a992c365868d8903a635ea586c1d916192d564a982451d012d4679c82431efd2d2e9be8b4b1d6a3e225a5d1ed048a3a22597c41d083e136c0104aeda42e2bb4597824504a639c2597ce85049a3992576d217243209547924adf84064382567cba71412285c1ea8a529587024c11e4a9b99261b044ab84dc95332a647498f2f04863dc254cca991e32093c7334a998492091473c4a959ca639541228e56951f2a3c76d82431dc52a3e12782491db12a263608021260529be537938113ce0f645294a8184f23b6a538c04121c929be9c08a1694d312642264a3787aa0f844f74a15808207ac86449e38c76198a4d0c1ed21c1263e02090c893130bec17c85f1004608f24bcc25924c124ae3b287050f2d23a607c92ce876f0e548b3839a863f3f4475088e9063e0c747fc83b71c6d23a67e88ea1060a3f0245aca9b14e10cb654a832d14dd229e2ef85e924a122262c0878e910f2a1c5488a99137521d63b4839e90c70dac15f840890930aa402f84d710370264063480190020f341e789e290032d441e58a368fa31e5c36d87908f8f181c0ee9058844719ac14382228f8330fc3cf8c3c8e5309ac90b803e8d8b1d943b386c524a115ce7e7857313d9194e6578dfa8c2318cc390460386424efc46145db9e860a0c78245139ff6144c7e345b782ea05dc157433f86c60b8c19f457387a60f5c597451387163d0a19fc3d103320cfa1adc35b1aa1105620a939289db007400a81310b6e04b220ac37b109225e42ed841501da236c09644c180b618cc13c87d086b70d6c77e44af8ad2422a1fcc285051a3c021f5cee305263e121adc1dd1cad0d6628b857286630a949ab432d95020f844d6417184f605c2186c47b22a90bae5478ac307c226e2174cc9703ae33ea13bc27703ae0754639427798be078c64f422f839618aa0d0c277256d0676316860303c21d2c327418983d64b3a0b8c6350339056e0f082ca81f709d4956403198a21942005c58d0b160e6c28a851705fe32e40188cb506b600c465a8cbd001632349058cc904a6011c0b9911912ba331c63f80fb02b632ec1fc81e102e207ac656863304f20cc42764171806232d466381e1001632349c3861082b7)))) (q (q (ReplayFast.packedGroup 6 0x37ec03087211e09046601e93991e8607c416c8f0501561c8442e40e580aa407c1b885c11f1203940c985d7037a00f46868d1102323d0c21c9019039607842eecf051fbe0184241c123010a11cc241942a887319a424289a50a1a4c8c03086d5099637ec782902311ba3bac79241938b82064c01e81191e861bf48088f89203e4a3c1029007094e1be47e284f114ee1b0455b41939f1200f408c89390326115424285dd20d9064e01e81191e863e2480f850d09962fdc6fd819311ba406437a87f30d721b043de81890871064e1028cd3134a1b5412e80612046501c32940e59f1201546868d111d5e03940de81d303ae06fc7ef90191e0a018464a93d5069a44a499040e5a03e3e24757805506e2064c072862e8c6303646fd462f9f12175e070901081cb1154128860d1a16343c272847b090a401c80c803b030a261c3ee87e10ab232fc3e787c310da21bc43986510caa21ec2eb862f0c621a2c4308cb71196039418e80f68327407c7c48eaf04a2064c80886fd0e8b4a3c80384a709f223ba0c9c5c10a1a407c01e8f891d5e132c0c99271168a37ea0c9c251251e1b548039023030a199c3eb886b1e4a3c1403093ee80ab01543a281928ec306f486447459b32407c4ac901904c6011c9cc80ab1e86023c6fd90f51e0a0a147b287359162401a308c1e7219111c63088f04832b034c808419380aa011c6cc83711f1206540de81e3032640620cac047032a09048b18938884f090440b41959f1236642e0847100b23e246cc842708aa06542eed01f203218047c48047011e02ac12e8f430cd2120478288ed0de9120613786330ca221b49e444279f12109c6cc44719f12366480f80591f1217046cc85dd090211c422a8ee5200e00d402386d520461cd478281ed26e91cd602b8589283a1faa2eec61b008e143436a84cb2046199c2af8f0503da44922afc58917563c9202acd9906e201545f444278a1a49bc0cac0d11bf5016606f901080ab3abc6cc901f1a1a34442af824104963d0c0498055037a31940e181d91e0a3f7c31f829925be04dc0da834714c1015680f8eaf0abe092c7a1809304823f34811860d1b32015422a805920224e6402280491c8a1bbc80c923f25523a5c02980571bf63c14832940e80b3092c7a1824109ca01640698dfa80b3024c7e68195053619f48d0886680ab407c0498fcd2046199c306803302d617046858d0f0e8a40449cc850d008a012437784cb1c8a401c80c84191fc2117c3168883110a3a5c2ee886b0fb220ec02a80590d4e2eb49e784270e6a1d8418885590e051d160498fcd0e8a401c3b8c04927311d1659d901f09ca129c4c28aad10821bcc3e5939921020114722455f9d5e18346cc8ce12022422436390350fae1f84772804910d61f0c436901927323d0c2af84552105157e33490110b82441428690250dba132c83990230b3a1dc431692a920e2193c353855f05161d1446450898dde3192841d2a90dba408a840c1f31e0a015ca165035a00e40446cc860d030a1f844368fe18dde1b7480c902308be4aa2670ceaf1b32343468884e51fc2401c0249035037a31940e181d9286211f42378f051fbe4c9431f806b21b20d3c9dd8be305a2338281ac0490c1a366436387e10f862fbe27b939917de1a327f0ceaf0c1a366422e84a7130a23bc41f8c65112a4b6436b90229f8b09cc1378dfb1e0a07ac4714daf848222c2132c62104ca36ba72fc2411f95384612090e4985b116c2124bf78082017c937820501092fbe3348f4296a7187c8c34b3b88c2117480c9431200d26ae0e2901886670ccc8a84371a1360dc2491c505018921760478dfa8ca73c14333898a8c730dfc20b44a5943e26ac5fb435786ae248a201c4550a190dc61b890db0805017631c805d033d10e61178f0488070dc4201843902c64202201c4390ca646ec2018f891476289c5298a510b4612944038a09185a354a252c71126b21292329c4031f1210e4329908105862d4a329c9e70586289a21cc85d0807100c8dd82d708723fec84083cf106910e60a190bb2219100e59d82dd17de194c21c8bef0ca644446fd8caf1e0a384406590950332100a329c65318370dec20846539376282485981991b323c14067865297df279c5a9cb5301962d7259dcffb1cbe2cec0788e0b17de306a59dcb3b2101397e4f38a271c160f140788a0899a31afc6684be981b63e225a2c0d51f112c0e12080aa929b4f0c6cc45a7827a05742d3815308260114047894c94df4e9480c45cd8cf64dca1b8d05d06e10f465f48bcb07a22d821b8c5cd06e1235646a80af1689235651180b313c120d661f80cb18b1100e5dd80cb178d0dc684d9089160629bc5138a53149e285c72f83c32612235441a83711f12100c616ca2705920df44dd437185720b54204837113752c0e8448a4f144e2c0c8508fc514112e1e16a83809607285c51389e7077e3fea2e6d09b0b9a29bc16b885d9f12105c1bf80e101aa036c8088dfb1b32017c0478fe088730dec532841705b60b7421c87af970e425221ccfdf08722c2c8038c2d0196422a21cc1131a1a34442b793e90872420c0db898f27fd173642e87af0b522c0c29f85cd206a03246fd80d51f121b743ca50b3937628244f38d272241217620a885d21fe434c20a885d21fe032c8598c3c985b30ec6278423185944460ab8ffa90bb) (ReplayFast.packedGroup 6 0x67e12c91ca8117022c4ac80088117407c811800900aa022c6cc820b1d5e183433384a3033e3d0c1a48dfb215e08921a4c60d2646115423f900725b200ec41e8424833f3abc3068667094634346888259012616bc09b826d05360a646fd8f050c6a1bbc80892d9099a43e4447408b9d5e1834811800900aa022c7a183491e0a501c02b81c30c6a37340cf43498c1a128c2598dfb044a1fdc3e192d881171834004825901163c140e1929d101e1f5c10485211fbe0d247fd408b8126002412c805503e60a644078237258607647ef8347238d002602a84a31f12409c00483712022022c26080410c4211a480c8537048206440de81eb1e0a10a42629006885318cc302845b0ca2220c4428521107608bc2128dfb0002324c214453786e2404423490190982022c004902700aa3e2425184c504d2401c0de81eb0402181422d8f050a6e18cc7a186511f8a16ae44188850a4220ec0cf80010849130604583712022002402a8eaf08d24064260824116960bb464984c523de3c146fd900704da149e22d8e8a89833abc7c484692032075c1b890110012015425184c088d30024365808b86e24044004902700aa2cbc045824114e2408c7c484a31a1a34447578b4b098a401c01d861308d240640eb808d88b602342124469898e12dc414867302ee47bc049803d098a18540b782b500be052c8ac87e90ed618f475a93d282df18540bb91ef00c23254238816e81170dc48088f89204600248138055011611a480c85271e8619ac2628269200e06f40f5845b0c0a1204782452781160024813804115b9022e1b8901100123e2402a84a31d5e022c80c81d70983131442d900681173abc1b890111f12022c318416f807a20a40a585aa81173e248118009204e015425184c11e0a06fc262808b200e3d0c477845502dd022e130880f041a022a260c371165e002481380551a1a34440fc8c9502ea00f40479323022e11d424385550d261cec855437186e20022238c1f927c5002623886fd08e200248138055203e40643008f890082128c6868d11097a12ec80386f50a4e090449c809305da324c94586791e0a37ec11e81cb045e13040a187e510a220ec3b585d712ca08045c2902520be39122ebc1731fbe36743128a888a4f18047c484a30a4e3c140e5863300ba3d0c12e85370402203a29bc25d0115149e020806103d6141c042450f84824322238c00908d34464813419b80be021202ec66904de475c9e440099f1200242eb405989f64f4a004d01f1f123abc128860d204e015425184bb200e00ec004901903ae237c58487e10a321f0c43692970d22193c38c8e4a80133abc01d901f1f1209443068d0b1a1e192c1bb8f05037e237c4778b090fae1f842ad852121be1f0c96c902303363d0c135826f101e4b8402e820d001201647ef419b89ca01c46858d0f109237ec13c805b240601740cd863708d2210c430833b1ff510a60cf826f1e850dc625f8054866f190c33c84d70a4e16cc07886c882334e9452d808d98a24aa2045cf891aa6103c42640598cd2182c3eb87df0fc2148486f883f0f86066c970887908521a3c19b8335011602342d0875f0a6d01561b880550232099c02c803d0156023c238901101ae37ea238c6e90233482c08c44398996100a08cc059023240447c4803d087202ac04786308873016408c90111d5e3e2401e824104c202847a184392032075c287845508e2401c20d8cdb0c3e23d431785dd1e0918be0eb826f0b1117760ba8061210a4d340a945898c0e18cc3518883110a14843ec819f00024162287c1d72832401c22d8470887309847a18241251e401c21c86cb204510e66868d110872115423a848708e2074c0df8fdf1e0a4f54091855488e313dc4774439807a05bc0de81bf010a0184782416f82de1f5c29090df208608947828dfb03f24c8a08cceaf1f1200f42e0843922c6046221cc5c104c204667a181190dc2406430381d70872115423d92a9200e22143ec816e887309d4370901903ae1434a0c84cb200e41c4287816e80b3482c02c40e5899a262a02cceaf087240643038c6501ca40446cc805904ce34346888471091a012430f88f522ea19bc34e447188c22d4c3689007204618b43288885107613dc52d44398dc60162072c6e900b3482c6cc8f8900b236647c48eaf03aa00cc37090190c0e039422a84390f8e061c1208b4b273e458c9d1809323de4ebc00a80450286391470e831d279e3f7c812916b0c3a1c241a3834b10462a249b544398c0e07543f0886d25520466367902281cb3abc3038d991f120754367902316a6401c9d292a91106221429087d9030a03441208b4b1bf61abc2c48f0480ab0dc402a80e50f06407c7578119087211c480c81c51e0a236c37944719d5e10e480881bd007a4e647a1824b0c1a4a3c803803b094e11c422a8425107e22545f74471a51e401c253803d27323d0c33493230dae37ec34690ad204510e60de803d1a1a3444377901903b607142ee434f869e155208cd01f007a4e647a1824b0c1a04648088745203210e422a86f311b63c14351888510fa2fba21cd0192022407c01e93991e8619a48e282d90de64c8c46d84711bf5046601e93991e86092c30686690dde406408c845508f6401c36e81852046064e3f0886d255104663779019007a4e647a186dd204618b408c9323010a)) (q (ReplayFast.packedGroup 6 0x1dcc11087271e05087e77282410e52024c0bb8331030a087c3f087c30c5d0cc66c68ef90fb6017c13d84fd100a48c210fc60d0cce09040c284a90fae1f843ec852110d61f0c3fe868b0ee608846588cb3043d088631a827b02e20b2c40386a8843f1ca40498d510fb604f486d8fec81171bd404982a500ce4f8c10f81f7011501560048055066217742518e7b1f063e1433386370482335466b8729012614dc110863d8b5e04da110cf830cce1ca415282211dc514de29b8f7e8c6302a401f45dd8662175c198800900aa02a42ee803e8663002402a84b1097a036c2518e7b1f063e14333863702fe09047c1866719aa335c3948093066218c477146378c1a4a6c3634631844204da198c331253e18940a4912e8c5f183496c405580aa1bd22eec2510bb910f622a843c8c4b0a94429405580aa1be22eec0df2015175e06f8ea48a6f034c6ec451981be03446f8422381be3bea02ac00900aa036c111803f1f063e143338cd519ae1ca4049822125be04dc83a85a90983104c2ec4457a036094475542218c6a09b495e822124fd10a631a897725790ee60bb90912629088e772824101b639ec7be8f831f0a00cc475860d0832199c3f0816d0f861bfc17a833c832b1a2c354879f059505fe0678dd880ab0024394817f007e065473d8ea91d56395c31f8055127e36fc140822324fe1e1c21442238c7e4b0c0db92df106e29dc00e8687120d015673d872900aa09920cac00902fe00fc3948195077224fc1114429a2c600440dc90a115a21a1c55f43b9801200fc39480550447033c6ec82511be9065677182511dfd015604981f7054a228c02a886682ff00240bf819504450cee0c283b907ed088e19d82410446002219ecf831f0a3e1c33387730d15088e7728223030a1f643fe80cf06790dc622a8662867b37646fb83f71bd9065639493e3032905fe0bf819581b63b8a0bfc17f03290cee73d826581a236fa111cf7d01a237ba0cac0cf01b637620c1c50d0bb24c148d9417f83ee00243948093054a019c10f808ba49e015671a8505081e1762004c05501161b4400440e581ba404202ac08b0012015480f80e5203205fc757826303063f2c6cc418382fe3abc13184a303063c1436e90111dde221441d8a5b0e69060e0f388e31bf6034c71b417f82323d0c33484a3049605fc6cc88db1e0a071446d8f050c6604647a1824b0cd21804346888f11261484861814d11be060c3278001006e45447228365024a3f7a0bfc60109464a6c3e34119853a19e40cf40e581161b5c004408b80120154811808b01ca09946cc8119203205fc78281d10c5a366425184c5200e4e9430280318062296a0bfc009011603940f3826881cb022c02a8eaf023240640728f05097e13140bf9011200e20fc22d888b0d4505fe30384a3097e13148089007007630b2072d023023240643168eaf0c0e022c0048055094603947a184bf098a4044803803b08b6109441c883f10d6222c33b86511bf60dc463240e581ca022a08cc08b0dc60022072c009053247ba045d0230012015480f808b0482039408c8f4304964dda08cc2411f96090480f8667094634346888eaf02d6183404985af026e09b414d82991bf63c1402d8635023240640e2941b04464a9480387e5083221f441d88690d12240c38985191c95046675785af0482024c6868d11026e0a647828635053637ec02d8ffb04da183433384a31a16343c105811902fe4ffc377812b0246404431d84cd0d56227444d87bd219e21f40d1868906760cf419c8195276e401a0cac16b0832240c21288690ab61c5422b875d0e05046602d860d0cce128c95287e50232088c8034119907618d40b584190076240c4348429258d039604582412046407c00480550946366407281951e86011c4ac90190c0213043b081188983256480c90c70976079c80884699e0a0d262308e8e832b366480f86670012015425190d71e0a065480c860103a20464111cd0d1a22088a0cad183001103966cc808b0482408c80f8667001201542518d0d1a223abc306824b1e86065478281c301ca406408c82238976088c8088e711bf5039681186350386407c045824b1e8600cc30682410cce01541a48dfb05264b1c95387e508d2401c25d80e5202111a641d901f0c1a05ac33384a30832240c43484298a321c5c37f909d20490d2600480551a223434111829b12ae1bbc3a842238536024c1114195a03e022c757824b1e86024c3068d990482408c0048055094634346888299032a406463282230233366408c9006832b00242598dfb0dde0652111c4c3026d022e811901f0cce002402a84a3011640643168f09111e224c86f886b219e0d242148d9908d23c142608f43280e089411186ab1bf6021c26593d2898307f45b382570c4a189c812900720be2e147224469808207f46868d1121ae01847a182251bf6440c14f80851a4e044c2b780f888530d24811805509463c2444990cf111e148452d900708523c1444682911ff510a600481e704c6431a1a4d02300aa128c78488932186223c86f852100123abc3e38d9906923d0c1128dfb06e23c140e2904286e30a7c0f8805f249e13ec991434980aa128c784889321863abc3e38d99111e14840bb83491e0a071446f92a7030a00dc6fd90070126391402f841b10090d2675787c71b3200240f88299000a) (q (ReplayFast.packedGroup 6 0x291a394c79b18791a4619b800900aa210c98286910e521dcc7c387610152439a3b0c6bd0d224c143948f81169a1e0c4298f710e9a216c05987611bb1216e6258c090f563112429c1e90ec21eea3b9cf811f061d1c3b9883d98ae05a460e47298d7a335466b883d0e5220ec049928b02861da405280a92512027c2ca8151010615bc8cf914e8d234c1441e86909093308c61287a7184d210e2ec800885e34e1c65d82f0907b05cc0bb872890771ca433c8e1a902f205c0df81cb1d4d205e72b81d71df91ffe77d84a71df1036606c8dcb037e36fa3fec09302ee08f49d187e88f874d3c4a482c514e51b260c890c70bbe178483b86c882bf450c0af478384ba4a2a317d14302c11426552816513690cde02a8009066e18bc35f8413015200fc28482bd169918be19b8009082614242ec43378826002402a83370c5e1e0c35f909b057f0afc5a647838d7a1afc8a9878303d64f0c137909b16991e0e19e87618d7a008435f817310ce062c93a46b9a19e00e2137c6b91ba209bc6e5462f882618ba35cc27315011a2e68492ff190518be0048519a1361762250c92d0e4d0cde004805508260cda10fc519043d0cde84d8729012619e498285d90b7a1afc35e928b25e62d342508769028624b415f86b90e4e0cda15fc68b057e18ba345c2c10f050cde37e85d925121ca433c86bf25164bcc5a686bd0106084c19b8ccf05861a2a35cc1770d23197c93a44178d721a4202ac76100aa1bd463f8203082d1d8602a800921361d823e0c62f0f072a943178aa90f4e2a9a3b0c6f50c3605cc3aec5d9260a49d23a8c6351f6d1d1602380a921911cd604c864b818a192c88f47178a8a162c3c747158f422962312c0990c491c4e09184168e0730d45f846b98f821eac3d28c428d233004601879d17f91a3e7818ef90a363882345c99511aa37e2329c6671ce1192e03280c48c632c6c5b092d516bd18be1658ac70f562b322f9c79d1569177686f904286ef0ddc6c881df1fad0dde0f181e11b050cf606d8b2485971ea43d68ac881c72d9413a82731bed01666c880d11be50156004872900aa06f407185dd05960cf477192811f020ddc7bf81bd00b2120e06b8dd880b3024c02c932286ef335466b80a909050cf62ee82cb001201540de833d0e510b2e37c85dd01c639ec02a81bd05963b8c94081c11f023dc44d2805f06ed0b2e07185dd19aa335c73d8055037a0b2c19d8f8103b63dc22eec0e31ade002407187291cf601540e18ee303ba3e040de93e302fd038e02a82c501c5120e049863d134a017c15a433d80c200f40498177010a13ec0108265900a46620e9c2512025038e004803f015201540de80e303a6099472b9281038e3a9c749833d1b7e0ddc202c0d91d490cf602f89a50b2d099600480e303a6325c64c8055037a1ca41658ea703c23a4c19d8ea5080a17720e9c00900aa06f439481d703a606fc132833d1b963bf4778837708af036477d4377934a1214031909b024a14349b784e2867b0024394805504ca074c0eb81bd059637cc1748cfd1fae0cec06c90088677018401e848285970ddc37c4265837e075c0de809326460b2c77e848508ad087e69680d91b1d05660ac8d3f03c63a9a0acc1d703aa3642071c0e302b205b61328d3e82b3038c02a81d51649038e02a808b001206f43948093054a18949688067036e046c2f48d7f047d022e57781d5037e354202ac00900aa038c6b7808b0df209040ac8cd519ae1ca4049863d01261bd41bb821f0569056601e91630e51022e37c805501c635bc7c18f850cce39ec0ac808b1bb21bd477283771efa0cec77141598c1a128c25d868d02b23df2045c05501c635bc004803d1f0639ec30694231efa06143f087c3067a038c02a8d6f001200f439494231efa106473d8f830c1a3e1433386f50116121430b8ee302da4ce488d40e381c61be22eec0d91b7d165e0708ea488af038477d442581c2402a202c0930597417431241958e9a3f6a071c00901c601540ca84251a7e10141654425994a0904394809304a233fc6c9863d080a0ad41bb86f4880f07d420744058e52024c10f43f78c2600ec2128c510d45087e02f84ff27a10656004863101c5060e13d92a481ef056431740e3832a038c06a8df681c701540ca8d9500be00243948093007a115c75581770dea3b9424289a52006196c32f820d0076061499c909b082e1f743e781830be600b440280e31c8248249fb80f6830705dc0c14195801201543948195007e458c01e8d3f04a2364a0cac195043e0b2e06a8dbe843f01540ca8d3f00be3aa4333800904821ca437a808b090a269472b820d0c6a09ec84d8e930a1a101426582cb0d5620b43ff41958482002402a821f032a1bd2198c62d0c6a3bf2110c0d51be906567728221066206546fa900106774a9c8b08184832b09ec31a8ee50c1a06540c280d51bdd0cc677c8dcb030a0a043ec87fd080e0b2a110cee506ee36340c287d90ffa0fdc6c5421f843e01546c9805f0482002439486f501163b944d28eff2002083413d81851fb21f6420288a8843f1834120800900aa1ca437a8ee50116088410f826d066218d40ca818511be3fbc00083f7220e4a920cac6670fae1f843ec886b0f861ff40ca43319df20cec77b42219dca183433382410b2e16b40a88e3911d61f5c3f087d90a4221ac3e187fd0d16) (ReplayFast.packedGroup 6 0x23748054965819e035c00149499e6a3a841258ff491db073c0e28e9289b72afc55e879b1575021e043885304c6011c26d82dd219121f653e886194f61e9c53f44db810e011c42982630156023c9cc885304c6002426d82df03ce1d861fc8b4c89b7214c1e8c263008e0b54864435b9d5636fc14a8ea085cf017c40242278ec20d6a0d9d07519d5068e496872a82bb06cc0da801b25ed030e83a91fd0f25021e004885307a21bcc061815d04da0b4416a82d7007e4e8c9cf8cf110c21e149c991bb10fa240c48c9097111a136c02d803d284602ac0428023010e115447688eb120e180420c86331d163aac73486670d52227444d87bd216e43dc0d186ff044e0b9c1808e8c92334e4c45381b890fb00fc14f82a309b71f0443e84db111b223477f49079d4e092c79d48eda0263aa47458efe911342ec88e476190fa136e0e281d11a7d0576061800910a6136c0ae88ec8b4f1d5c4f5448782ca26b20aec2dd07a21bcc678939f274600fc2d389030ec24e4c0d983f902ba121c01e94230d0d21560a9913511111a1e6a7872924f1121e6789393036641d401f93c7090e1a1c0ab89de8d0f1e4c24385810b261d940ab8153250e27944f5868707111d86678863107f206cc0db8d9f0c8e02bc05988550a06290c3b08a4490ab143427188550afe16446ed80aa920723bc6fa45a785ba33c43e68d9f195e169c1458630907730d441d879f186123b626d80c300122d34476890320363cf41468df49207030c004885309b623b45a682df07f207c444c803f019e23be6df824b1ba123b62ec8cf1011e1f34055813d008a00f40a98581233a1e3a464c60703ba4bd43e348999abe36541468d2c90fb3a9c6c881c31df90a2e43e828b1e020a0c79f487d9e6a3fdc1438ef689b7214c16c82db018600242ec8b4d09b60fe441bc7170b7a4e4c3ca853f2775136e42982db001217645a682d90f82028406183d109b61bca3ffd3230a064f0a394c7270c51198e77e8e5703b63bc226dd393195e136c991850327a5136e6a4848705170a441458eda890f3fcc77b81d11b15030e42982590012030c16b92df12ae0f44379848710a64e64024803d008a136c286923f0ba5136e87d84e2890f0b5c67890db0f99030e12c80930186176420bd1bb262a1e4a061d399007a011412c92df0bb24674719406592ae246404c80c300ca01a426d8d7f01910f463778b2f082e406c8058ea90cc63cf4335848705ba0b6c16b803f273e33c46908eff0c6a0a1c1e88df501121334738898d0d5605f40e08d9311363f6401e90f7211a0dec11385731fe90f4616d8cf105ae402c80d88c90f9a367c09e85a707363fd42e1878707a1121e79e866b0dde402c6808cff0e5209b416882d519e21ffc77f88371bea1334738898d0382364c7ec803d010a11d424381231d92155241bc26d0546364c7fa81c300ae1e1c3a847ff85aa4bb43fed0a10bb11ca639482df03e61ff2394c6ef20160b6439487fd9dfe0a1c5a64729896618fc9678df501a6364a331c4171d521bbc805901b012609649cc8cf1007a364c33182dd05ae20dc0cf92df12ae3bfc33280c3038639c46fa46639b261bbc80587fd0536034c6fa44178dde198c20b87ff05ba0b6c16b803f11ba1e4c678803f0e52196431881b707f2023c43387cd015650f409e8045109315fc0a94729a86223ac253884909f230fc3948c3a8fff198c342c7930bb1105e377809304b24e64678803d082e0b7416b883725be255c83a80c30c621ffc44786851bee034c6ca47ff9df635440698dca8d0b0a441498dec8187206c06184db0aa235fa20bd399009200f412c803f0cc61bbc3fe826d05360a6416a8793082e1a1434393290ffe21f42538ea3200636346f784cd131921f680680031d4a1e1c0e18ad08ffb05dc3778b2f033e178493c85d88cc71bbc2c786630cc2468432e86590ffa21f40ba939f05b60b445a690c107f30fe47808edb051a372a43ec7fd165e2bcc2ec82db05ae00fc67888c90c6206dc477888c8ffb164c2c785850b0219ec12c87fc8cc721f42f385ef273e0b64331487d8b1e1bbc43e87690ece226447682db05ae00fc46488dd09be22a2476c7690ece22643778b2f2692163c47682d1007e237445484db0a9e1e52476c7690ece22642c78b2f05be2d3405280a1116222a426d84df0a7a113c991914e9163403479c828d050e37c42598efa90fb21f445843f991da0fe41438df691df23b4143824b1d5523b679f82931ba123ae751824b1e6d237679c824b1d4922c62c786ef0bb20b7416d82d7007e18c44588cf1036e223446484df111e22a661488a8919333c42c78581249e023c06184db0aa24b12458c03f089a18fc433888d111e22a427b868709ea30ba454c84909f213bc61b488fa01a0a4c6f8488d9cae092c76d487d8cf621e60cf886185ae176242ec45f1d15214e84d8054907730d4617477380b6506a36ad28128351a460e18d6e866f3c6c1418f7a80ab104c00480550ee61a4419b80550daa00223c1c7ab18811b5641d86d51f02176435e8b4d0f821e0c78d88531bb20a247bd485391c64f0c77181d11add1b5636a8f7f0bb21af406e8d6f01ae4f0c6ec483b907639ec2ec87c10d7a03c496d922f1dc603240e28dd91f02035c36a8f7e8d230154004869108261dce35f85d88d23104c34847618f36)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b40188507001202a401f805500060b5c05185af0dae13ec043868508fe4f0c26483f90b1e1e4c318408780da00c428380090152014c01f403180aa000c16e806d014e02a4864806d00aa000c16e803105ae02a40ca808725be05748e383470821021e05480a3001200fc05382dd10ca0b5c34280870dba238c4304087850a0a3c16b82dd09461bcc27f84bb09b6021c4818a5b08be20e441f886b112a0fdc0ee8ea91d560d6c75082890d060b921fbca7501662aba144cea91cd219a4344419580da02a40518009007e029c02a800305ba00c443282d70d0a1bbc2598861266608ea018c05500060b7403680a7015243240ca805500060b5c16e800900da02a401f80a300621b5c36e81190d7a0a1446e85f3044e1a142308ab109e22aba018c19500aa000c16b82dd001201b4054803f0146029c83a92df051213fc37784bb004200c4042801f0d0d0a26054803f0146237406e868526460a220cac05500060b5c16e806d014e02a42d781950d9201540ca81190dba1b5c00182d705ba002403680a9007e028c46e828507ee17ce99188a887ef00fc113868508c22ac42f98ab2832b015400182dd00da029c05490c900aa01b400182d705ba0024054803f014616bc0ca86f3097600c499183f725be489c092841087ef0fe4318403189461a1401887030c7a32cc64c8cf507ee33f2381ccb1192e33cc67d83f788be0fda0cac2d705ba02a401f80a70b5e1bbc0ca93230512255c96f84c9108e4f82144c8a911b90656054803f0146029c2d7868500a608ec4ab92df20f2019433284c902864f844968cb319ba341467c8e711905014e06e88dc8063128c11380310d09000e004806d015200fc051805500061b7408c80530542236c16f81e711ba1a142ec86bd01a6136c481405380a601b402a80030dba1b5c00480a9032a176435f82df03f607f46fe419580da02a402a800310861afc16f86bd0232002401f86d7050a1b745a68195040e4f0c481828901661d3442d4195801202a401f88dd01460374342405380da015400186dd02321b5c00480a9007e028c02982d50f96079c46d88dd050a1a14230870303291f2e02a805305aa000c36e81190012210c35e8b4d0c323bec79c82831fe11c0e35e86198c3213e4277885b188e1ea46034619911e2fb42788bf0832b20ec3814053800601b4054805505be1afc421400380da02a4004805500a6141c40486f30cba198416f800302ee047636285d8800701b4054805500a6141c379866105be256427d8009007e028c46e80dd00064f4c4544053801201b4054803f014616bc25180550c321bcc25d8053037a0b5408e81e703de07c434281950bb216f438b8136832b0a14043828f08be296c41f888b0ca219543168194823b015402982d500da028c05380a9023a1f2c99f823a8f9700243b0c28b1699047602a805305aa01b430c86f309fe008400480a90146029c2d787cb278601e43b0817704764b7c842802d108617842f485f10a2e16f408e47cb80aa014c16a81bd00da186437984bb001202a401f80a309461a1401880c3108500c6142888d010e0a3c319845f0061014e03686190de612ec00480a9007e029c251805505be09b44298299053e2194864894912060a140438a43006a014c22f8a5b1072210443587cb00ee07747558ea90cce0b92429c06d0152186405388532646465486488b08cc7198c4768fd703823a9a458c06d0152015416f826d0de612ec004803f0146128c3e085d90f0a105c142888d010e0a3c4768633038a04947558ea91c72199c3549067113a19348ab485390a601b2447c9250f5a1ea461748538152186405388532192089a429c7c100111866004806d015200fc05185af00aa1bbc4ac861904160b543428b4d0bb216f438b813701ba22c2342cc6d18d618f4521461980121a1430c88530bb1218646e80d31205214e89b87948d0b01b402a86ef001216bc264858f0d091dce755824b1e7d000e02a89590dde002403680a9007e028c6ca800314860a6c6c584171a5a36143c384cd181a31343d58c488c23223c77d44db80ce493a043c8eb200101b6429806d010e06de16e82db21dd02c60588fff08c23632058c45b08ba3642043c06d10a6098c0238611001201b44298263010e046405882d5036d0a2662f8ef0836f011c055808f169a0a244c240b180da43c4429406d8012214c043806d05ae0b6c16e8cf125720b6c01f86dd0232237416b82dd0dae02c448384db0d7a219c0db88610ee5136e01f84db11b9241e01f803d0156023c45448f789ea13dc5584773911a0a141478903036e1dca26dc4db09ee2b249668aca816300fc08c888d050a089c47681c5007a048c7348ea101560d44141808f0b8618c448180b113cd01b60048853010e046403682d9007e1b7446e82d50bb21af443388a981ae240a147c6010c0e3aa2142c907202506de4468903050a034c6af406d8f820a3c2ec86bf0d6e06dc03692db0e7e236c35e86d70dba1e442c5897711ee22a24bbd0091d4a07746c7428f8dba176435e86bf0dae0a3c9e187c102322d347a68977038a3bec06b8dca851f1b5c11387c085130a246e582831ba10a2614782891db5290e69f8d930496357a183c98b1d1a0c1c70b498b860a0c7471649859bda3bdc1428f3492ef39a472b82851b7d23b6476866291bb) (ReplayFast.packedGroup 6 0x17b40ac86c51749038e07180ad01b2019c0ba8639249e176498286bd2726229c0dd411f802a0114646411d81621e1a071c0d9015a05d400182ab01c607e40fa840f007a023c37d84bf0bb24c1405586990d89038e05680d905560a940ba80030826038c0fb81e90bb24c143ca86c50a7e153c30f861d0d32123c01f928d04220afc447874717e5038e06c80ad0556104c0ba800301c6086430a86e1165e0472071c0ad02ea000c310875c81b302b408f816f01b207c446d80e303df20dc2ec40e382de02b408f80d903e2306c69340d9815a05bc08f80e3259e190c693800327260362071c11f03de101c5a680e323de000a0f7c16f023e000c3678407169a176435e91ef010618647bf8f3904e637c20b7c11f015a000c0b7826705161b8c41b835b0dd209a40f7428b84ce05bc08f8003043e47bc13486e101c61b5206cc0d90c6107ce2ef868283df25dc06e80d71a5905be08f80ad02ea000c0de817f03e607bc1338cad05b21ba416e8b4d0bb205bc2de871723de22646f2874d09e633c41458899091a0b2c22f888f17e5099e0bf86d1000505be6f98d9101a6402208fc16f015a047c1508cad02ea000c13382d50bb2246493c869719e105be16b811f82de09b405680030af2104c13487c102b21c0c1748061007a21942b785d9067a428437d8be306764a5408f859310a90d361a6834e85d30ba466a457982de09b40568003080e4c142ec833d0df646ec668817f03d607d44148579007e4a3454c874d20cd15e634c869502ea49dc2bc4407815a101c0bf470399fa335c0eb8c9884231c0c946845f04210a2e30f804911ea0a2c34e46cba72617620b7c0030d9632b437086e3015a087c0b782b28e0708bc6b746d582b221f2341c5e90d3913ce25184c50d060b2e8018def051a3cda15fcf8716aa3ab2137c2bf09e613a45f6422f9abe090c69f42119d461c0c7be40d9a3de038a056c00301b21d8435f86bd015a084434c869710cd08463b080d90d7a1afc05680030d9e43044a886b70cda4622056c0d900061b2c36882cb051e1d8435f91ef0d7a1b3c137821114f629e42788f7f1be2402475289531df602b4303822f0f5a1b52108c00301b21b443b086bf23de09bc19e80030596036436586d106fe08423ddc4eb09ee301a3d2c2610a6d1e8e07782f88f0f40246c7845f1ff91d8600185d9250a0362389c97312d21e744b7470384863cda06cc00301b21c0c83a882884b7096c656817724f11c0e26080d9000619cc43c4655802a0be229bc093116d139e9b391ee8597482c00140d98006482c06c42bf97e2139c60340d981b2104c3b080d9055d0a2e842910e81b3036416a82dd0ec1036606c828b055e036415f82d705170a2c43e42658146099206cc2bf0596022c15787130a6e036457c838e81b3000c165828f0dc2195406c84828a6f18c416087028597000c15f86e30dd20b5c16d82271bae0a2c2e189270c6200f459792750f2a1a5c29f854f19e242c404242bf859614dc5a682bf0e073b8c78d82871f0919567bf8cc51df50a3e40b8ee325023e02045c28f01163b8a29bc2af05970b2c001826705bd0fe627b8a9e85970b2c3e082d100061b8c151822685970fe45a683f900061b8c37485371b9637446fb8dbf1be237cc31a866b0c0e071432a82cb0f0a2e92165c6a9113a0b2c0a6864e8cab1c0c552453780061ba437183f90a6e1e1c32a8f01202a3aac02d86070596506a32ac3f90caa3bec7528f392012016c335860728361e8c3a84655899a19545608d8520f62ae427a8ab08cab13343d287ad09f21ab444e814d0f7a19549538efc8f0f0fe455287031df63a9479c900900b6181ca0d87a1201a19ac3a8470389ee13c454f8e5b154114de00186e30dd2035c6eb437780c2048c1bd812b17c5038e0718a8a83cb0ddc7c08f7103ca35ba0acc1591cf635bc0ee8f80843f087c29b8d6e8d9307b4242804110c90a061408d2c8d23190c90691cc8d170a4c33387508d0f37d41238dd08d0b1804777866922dd05fe0bf8b28867b176435f8b4c82ff0cf40bf468388be505452d46118d8e491c77745f381ba402a117c279221208ba1fbc12b024618ea137c26f0f750d6e96592c90f4e1e6c56542e78f0e0a443a842958b0620aa147c08b0d2239ea144d0cf20bd06566008bfd0f4e2ffa043c1c31b3101b628d8e4080cb236c9c98d2680ab3cbc7ec824b1d25014e02989131de1014e02981c315aa3a4a029cd3f0382360a018c0671035000e03680550152000c16e80310a0e014c043806521c2431c37988db0919021e029806d0062141c02a800305ae0b7405180a90b5e0024176823b12ae4b7c49f85e10be2502483a87230c621a2c09b8d0319020a54677406580a601b4018850700aa000c16b82dd001202a401f80a311ba021c37988db11c60192043c06d0062141c00480a9007e2374029805500060b5c16e80a30cb212cc96780659206034c342405380da015400182dd0152029c864806d0062141c02a800305ae0024054803f014616bc0298fcd0476255c96f80650de617842f89409099241d4391847f0c621a2c342861101a6320409b405380aa002403680a3015200fc00182dd05ae00c4283880911ba021c02988a90fb6491417381250b86198c482405380da02a40518009007e015400182d70d0a00c42838052810f)) (q (ReplayFast.packedGroup 6 0x2f1a297c8c3210e0c8217bc07d2719052e848814b005a0e6417b8c5c89ab01e448b42f185e24bca19fc53511c6423a195cecd1fd207646d8427786de0caa09dd3e90f9a41f204bd05d012e04ec1bf89bf02ca316c564413b86f60dfc09d41458bc2062c2f6413b812e09dc62d813b135e26f44dd89b112fe26ca09dc16515222b1c5dc8a86812f025c09d8a5518b6059462b413b867e025c0a28a590276190c62d8a5082771cc413b8a1b0ec60dec09d80a9141a158451f83d50b364d920a2c2db2466025c0a2433f85b649620a2c1650277316c054881e827335ec06a8d32812f1c5416d8277015248cc1bd80970ebe0d7c62d8139178e293c7df8b9902761d741d484d5067e31643978b5d0f6222aa09ccc5b24b204e44fd8a09028a294a09cc0cb106a2e2c5a18bba812f170404b87a707ae0ea4297409786f60d7c2ce868302ca282c4fe8a57147a0ea427b8d59012e04e485d8a4a8d0717043d88165105627f22cec59d0ebe15840b292590d061cc48ef89ed13ea28dc9b24807820a0bbc40b471598b61c541bd8277015220e44038165140520e65f28a1701962f7a403c80706be20e427b81652716286241cc165142520ae1d48008903f29440658c3c902f474c842480782ca27ba3e5d08724520be23e1c1651435195632a8b148f5f0f5c80c47a182ca26ba297c16513f905161ea81450a5e2c823b0cb990f362e7236ac6d5178d0e167c88f87070a3dba318c7610c623ba47e1477da4c2050c0a9837b23091db6398879b23cd09de62d82768ec318c46a681bf1ab51d566ee8d2b03ba36f2318cd7b1dd23a22255d0a722f509de86d837b0ec20dec13b85af09560dfc31887030e2b0b6c9194631895609dc53082e10efa18c43b684128c6316b41af8799081618c44f38a530eaa2942318c5af0b5a18c441a83e30e2a1d745e38b1717851e1e70a8e548c632d7431893fc84ef0dec255814306fe02a491380a1230a0964052826104ba104c3cc870304ee1dfe5288715987a032c62b47038f5e26ea13bc8470e4e04a4092871525861c0c13b90a28e2b211c39380ff0252049409087990286461407a8b4706be318c4488d370f622efc37586d3005a1dfc660839928661d64993871513ce294c3aac7c314111c563c38755178e1c545ae4755a3f630ac3aa91e716711e1e5b08bcb18b2486c3d0477f825204848e0905b28061c2c9de809e89570dec2558761845249841ca8dd50ed6134682d92268957436c1bd84d106be1d840548847177a2f342cd8b730efa18e490e84aa8efb1dfc92c476189a21d843be876106be059452c88470e6e29540548a4d182a28fc2cc84ab89ee12aa3b0d1d90ec21e648bd873920b61e1c20947618ed20dfc715816513d626fc52a8199108e207c3b0872708163c5a3d0c3dd19851346268876d82861e1c3b691848f0f25e4913477f82861da41cd876d8462067a268c4d10f0a0dfc1af884701521db4196877f0f422a4a3bfc79d2226233c43d93b30ac21e1a3b6c35f0eda1dfc3d0c79d0b3a1cc45b784ab09ee0594503476d8f3a0d7c3d0876d0f871c9c1af871507be0b0460a8f908f431cdc3ce859d0ac21e8456d91b1095622b427b8845104e27923d0c71507be2c5c59089f889a30d7c42384d08f0f1ccc53388cb15091346054925909a24c3a3bec1650c851346268816514ad13463be873309a213dc0b28a408eff0594505476d82ca27a23b0c72703320b040b28c151dcd1d7608583e11a5e209a38ac10b1166209a381cd2727091b565e5879b17911b2e17e88c28d2347bc2644683940225fc507467586d2232a321d38f0f4e1c5231cc6390f4e18e43ce8bce8c732f443d08bcc8c334d1c5cf45fb93b20eda2f6c69925e5167e6ce8fde835306a41538e648423033410890528b13167c33a457983e201921bbc37f06ed0cee0fa833a8ac707142c4455b8086508a071c79b01c5064e3cd81928a3f0c5c4c5451d84821f0a279c601255112763b6849c89b70a9c3484031854a00c2260c29f09b501ae2a6806a892713145a944158bf63812207c80f05ba2132203c4e512010f6e149898c81832a3c54a40b58182008405a43d98eda46aa001c0031f110f5e3cc800286b716bc2bb435789e22fe2145c3c305150d3e09d834e86a31ec420a434f87ae220219ed08f1a3d0b2e2d182ca85d307146ad42cb8846156c38f92010a390afe2b181e883f32dd40fc42ab82c63052150d14320c90a2e1ed83d913c105be0b78c1e84e726d49608a9683f307e495d8bb684cf30848378a2a843328941ed8bd483f3124c0fc4211992644f20fccd6d140907be0b18a3283d31d6c3988357127506ee2d188068327157438c85a10a3d05be51680cb1805038e2d087190aba22fa06cc55d0efd02b630381930f8d00260048003815a0364071829f000605bc36881ef0006038c368816f01b202b414f806705b217649c981bb0bbe191c37486d1053e136c42591710d3905be06c800301c602b414f80670da21ba416e82db220632bc2ef85e90c8e1a7439680c9018e046c1a840e3815a036403380e311c605bc0f48d210ffe1bea0f4c16f015a0364071806702ea104c957895d264615bc2ec90a11156154c5f1416f815a036407188e302de20dc260416f882602b406c80e311c61b2c00180e304d202b406c841300ce05d457392ed0bbe) (q (ReplayFast.packedGroup 6 0x5cc1eb840700520c141c585131d1a092c3738388805300640bb8179072a17e42fa81730052005c01281750bce0a0c169891d0a62102c18f81b1128e0cbc431453187ae05dc0ba85db0055101e04b803f015605dc0bc839509fa0f5c0b98407169513f61d983a712b5101e0bb8173012e00fc57685e70bea1a7425f8953098a05e41ca80ab0bf21b7c8718c730c060494203446b8b86267a216c097007e17d40bb81730bce2b6457642d3850605dc0bc8395012e00fc0b9817505a623fc0be8ea11cae0ce44a3837b27510a0e0bb8179072a025c01f817302ea3f047958eed1d1a0a0c216817d123a0b4c47f438b860a02ac04b803f074e05dc0bc839502e60e2c18f840b213600aa182c0ab012e00fc1d3817702e605e47958e69060a3cbc205851321360f5a216c17302f248e2055c9431266025c01f80ab12360af40bb817302ea0eac10e8edb1cd23c6c16e88fd03320704498837b1e5d02ae04b803f02ee05cc00b802505ae2bb405584bf15fe254c49e84f109f224dc6cd89348143028401f44239baa00fa20fc5a9246110768f5803e883716049204415803205dc8e842bba5064062015c3d71ff500863418ba080331fc401080190a0a43ca00cc021083e0064982802b057610544b8896d12ce258438c88c512be2294a1e87b70d3e0aec0158019260a17dc2f287230042106c822841d209a1d3c281897c883b13dc015441582d200aa15dc42d09fa02a401f82bd004213fc404894108d500ae00c84150b5e2674015896b0042106c054842d20ee00fc27e82bb08d5105600c930513262674015896b0bee179439180210836107c2988983082a13f4161846b083a16643db88a512a225ec37884231f351666010841b208a129c211904d0a0625ea235c019260a17dc2f287230b3211ac7da45998f6e1b944a8441d80324c142fb85e50e46415c7d687b70de22542013c74b1f59006604b8019004e02ac01084ff0b5e2cbc404841d0d9a104a298c99d0a6223ca26cc2551d1111ae37486d1165d1076010841b083a41dc368884a885b008427f86c1165d103e41a89391e5209347d743ff88020f5a1e6c3ff1eed0f2e12e8394874b0e944ef8b41079e2cf21d2c3a50796322a1d2ca1d079a284201fc42d081e00fc1d28d9f08d62bdc86d8b0109b22caa235d0d1085b0e940b2840f074a275c23589c7085a272426cc97f09b110b64eb846b138e1ccc2078365074a13649b884f709f213c4216446b874a05a4426803f06a2276a207c03f15e20e940b290d1138904ee8e98878807f103c426813b10820e9401f905d14ca211c0b289c71392442c46688d30fea21dc23589cf0ea620ec4e6446ba6b21c441d2803f0b36271453584d8827704ec426840f82d20e921eac8f9104504ee42983d51b3e103c4e689d7027621c432b8d9f074a0dec089856f026203d45e289c48277367c1d2803f197e13dc27889cf13a20dec6cd813a87ab1664437884508d600fc38083d50b3221cc43d886f108a11ac39b803f09b23e8c4e18bfb101e19d44eb43d5a1b60f52380c82709b1166601f83a5197e0f5420783a502ca13dc27890db085b050c4e888d7139a236421689ce88d70f541d290db0e010f561d283d502ca41744e443d590aa1cdc1d285590b3200fc1ea924309e20e940b2846b20ba2742235c3a50b32156439b803f07aa490c27b81652216233c43d840f10b611ac01f8ae9123e2c4a42dd05d139d11ae1d285990ab21cdc01f83d52486035c0b2910b11a21fe427d869f1b3611ac82e880f052e270a42ac3a502ca41744e3470182ca271a207c85320ba275c82e83a50b3200fc2ac84f90b8a103c4e3887310f6247c4e2440fa0ba0e9401f84f907ce2e5c20789c50e02275a429c165074b21541d28c5b10990e960b183a49087045405a9194874b0e9482e89d6874b215426c88430b4215741d281e902c641744e243a5874a050c42d88550ada21640b191a70206276c8bf9194874b215426c88430e32216c01f8afb0ada469c1d2941316021404891889e874b136442185a10aba07a457284d907860e94429485b8a66215642d884d20ba215242dc85b20ba275242dc85b15fa00fc5758b2309b2457c57a8a651082244445e884521320d44593485b90b62bd486d89d5108e210457584d910c22c8a43cc0a704c9216e42d8b9705ae2b4c86d89d5108e210401f84d91646032c58c85af244e44fc07a8b2707c61f52430c03f01960d9458c8b112445216e42690db10ab058c4ea485389b2298c421c84115f611542b5c105160a15aa420c84110a6210c58e85a9027a054c486890b01d12106426884110862c7458f803f01962bfc51c485382c6274a421c165108341744e9483b89f24a4c26c483984a6091c79d8f410e963cba41ac939048a094c7b1482ba7ce20ac769824d1ced20ae12482551ec5207e0829230902f36c40e18f10900f201c729828d1b71201e14982871b751c5604290fa8d8709346dd459d95da024c96f823d262a1b0c8be451f8b3a26ba18ccb990e2a27ea181cd150a3e0c641818e128ec30c3c7b5475f8ada1354402439b82860e6a3aec0a5207d1cbe9b788148e2b032c5c5468391f62e3a321c807217511963b08b9a85b717b4232409785b6025a2f6c165182916762ce836f06c6282a2cec9ed06d227f204bc097081909de13b8b9906c6) (ReplayFast.packedGroup 6 0x105602f8414923322dc48c920e92e725cc7d0496d92ee25e44b68d3a92f309441298d3e92ef35dc6a3824f1b2525ce12a8e8092e32a7427a8a9e92db09546b7496b8c2a1a724b3c2ab1329097e46b825e92c312fc2628f94917319ac04488b892bf023c033802c92af083c11d4955840224023d1d0c311bd046e08d87a281f3048409480f892a3172c719494b8b6a1e5a4a3c28b0749250e73b8e2306523da24a0c1030bca23043cf493f8b7e4a6249ecd4f0e4d0d7639f835c92773b1482683291c9924e634c8b5b0fcd24de2e58a6c926b4c6c5128165181d24ce05c8d84895f041425749318f522f1a493d10f0c3e1a72492c1bb063d17b638893590bd9247e388935918292476300863303a2194248dc6790479210648d88411f1e09147a3484184a6210248dcff51e6a091c7bd48cb9196414a48cc679047516861eb8d0c811b181404643cf875e0f3a120c2410b41245e1208ac2906b090441a43cb8482457201fc3cb007d1676120859c8ebb1d7401f42f185e200fa0a5c14b007d05160a2803e892b125401f4913a45a00fa025c2410095025e04b803e83e709040f9490d848245fa2fdc2410bf50846120821089b7090426d40c38482030a485c24119e114de1208536920f090465044178482105a0aec24102b924161208fce8c7b090431e43b984820ee224ec49d007d21fe120887e9207332401f49018482263a47fc24115bd23f61208a9a91f7090487348f984822eba479c241134123c61208a1491db09044c448eb8482452246dc24125bd2366120893e91af09049d748578482215a3f3c7e7007d234e1208b8490cf090443346af84821aba428c24110a123461208e848547090415148cf84823b62465c24126c523161209314917f09048fe4239848208e245ec24126ad22de1208956916709049cf48b18482484a456c241227d22a61208e50914f09048b148a584824e0a451c2412681227e1208cd291330904870489798d200fa44acc75007d223e120928a911709046494881848249f243ec241242921e612091c290ef090445142ed84820bb243ac241218d218e12090be90c3090483c425d84ba00fa131c263007d0986130803e814b029401f425f84be00fa12bc257007d096612c803e845b08b401f4231846200fa115c22b007d063e120818e832309040c842df84820b7a11bc241046d1a5634a803e85b30b6401f42d185a200fa34dc69b007d1a76120869c847b090411e423b848208ea0c5c18b007d1a6634c803e826f090409b42cd859a00fa114c229007d1c06380813090bf0f5c7ef485b874e00223adc3d71e85168611c82ae8487091c1218ff524163a821e7c5a10e3e0f3c3ad91f890ab05945d34265814e0992429c00b10a609141218c9690a733541248c90909f141c246484da4fe20a473e48459fb21d2c8094841849a3c7241dc84110763e9a420c24504a63d6a013c0271082093481c8e4f1ee121067938f190e963c8a41dc24d1e45177629085dc906b38a471f803f049e43bc70c482f93f62e741f08b70904f0f5c80f482382a24e9a410d00b1d4a09447bf413b8f62025c83a91b50d6208ea00cc01902750f5600c83d48ebf00643af46438032190a3aec0190eb9052e00c814a8173006405c40bd803202f2255c0190955203e00c884e835300640d44265803209921dcc0190771057e00c815e8c5f00643174809803239e2362c0190d89201600c8fb08d67006435948018032225a3e9c0190fa51fc600c92748fd3006442f47e780322b8a3cfc019231d1d4e00c93548e9f00645a7470180322b5a36ac01920fd122e00c848a8d0700648d94675803242aa31cc0190fd110de00c843681d30064074461980324d22301c0192699045e00c81168bfb00648cc45f78032453a2f2c0191009176e00c88228b97006485345b580322bca2ccc019210914c600c90908a2700642fe402d803200b227ec2451041009e7d380271ee9076669c8e53039a399a0e0c25503b2361c0e08d5683b307640e18ef2894b129476382491eb5129612a824d1cdd0cae19584a503b607746c444a5a2023a7a0e9c4a51d4e074c7c044a5894a093c12a8fa6894b3b1c1298e8288cb091469c442d849a3c7a204ca490196313a203c6390da90e7e04b90ee87173ab476882531d0d0d8e5a88e7a86b30d8c1b78bb285170a2c52f8a2c865f0ecc1d68aa8865b2cfc196431f8146029c150c0190541001e1ac8006860f200425242d38c32119207ec03701f9068e2f085f1034506ee82e802905a623940b281ba860b05dc0bc814310e902a6054803e85a705a40dd428382260d720ddc17702f206ec1698283127a267c0b188f1073e0c144aa894b071a266a182c73f02ea05e408d835c85a700a44b482838a6606ee0dd82830573426c37890f2837700a44b489a305a6268c14182b9127a00a44b481bb133e0ebc3cf875b081220bc42285b513350b4e1e783c9078623c44a587e712a90a0e14189a3133e00a44b4893d02ee05e4182898105a60f0c1ca8954860b05cc0bb80ab00520a0c4b489a3133e1e7c34d803f06071edc5a542d3a35a266a141c17702e602ac2d4856d0b921b942e5426b86060c1a0ddc36d133506c61d781ba815709ac576803e805300a484d8029085a02ac2fc81730bce05e42058725118500a604b803f015605dc0bc839509fa)))) (q (q (ReplayFast.packedGroup 6 0x1b9c0e6851f116a1b0c047838f281e014a26fc59321761c9a0ecc31f03b20b5c5a392610736489c2c780e90eaa1bc426f479b814600b226fc6db09bd1d5604786db0de2483a18fc2d7012e236c86d809701260b5c0ec86f1123107660db82d708161b9c3788097063e1d540bb88b711b6067c2f0835103b2211c2d7849d087e1a423aac0970e631b0c28f431f863e219a361c0d703810c7e06490c1063d17b601482648bb74fa42f245c3a32a0c7c486403588be296c01a94208b3f36b46c8824d1acd16262f0912a89bb015426e829d04aa3f6a26ec055053a3a6a05fc44f017e13722b9cab102ca26da268c8c50b2901be2a385430a2e01ba1a7cfd51fca095474a41d986a24e620e6c34f129107066e288ef04aa1342029c05500a6070427381d9039a093472e451f91ba147c12682551cd9147e7ab82491d81139e69c824d1a8d13463618dc4894b0184132449da7d209921f3c4bf21e50f867af901b04923b3a142d345049a095473a4237894a0a120aecdbd019e34ea06cc59f1b3a3f5c3a38fdc805f22dc45f802f046d008606c8c5b004104ee0118015160503660ae813b072a0364386839a81b3057409d839501b2416c9ce4319849a394a13bc3e71695090e0248d4e82bb09dc90582770276008404b815d06323cd401582431979057682e80d90042057416b83e1196a417409d80d902ba008416b82b3011e0abc03380c5012e09dc0078ae7109607ca1f0c02101b241740ae82d704ee04ec04b86cf0d7e1b044a98acf09e227dc5b683e117210c6613b813b0042025c24e8e7d05ba1b9c010813b012e127473e82d706311276121824f1cd50c6613b813b01b2008404b849d057a213437486d1063209247a58f4509a23b742e18cc689a3349c6578d6101a6374a18cce6b1d660a341438dc1195e396213bc13b20ba036401080970632057442082dd031a09dc015834f869e09341248eb0869f39ac12a8f4684ef008404b813b01b2417418c815d10820b740c6840b00aa09dc0b2851e863304ec010809705ae02ac11cccb50319057624e857313de0f745b4413b8042025c06c813b11da0c641bf885704720b140ae905d0126236c48b88c505ae468c93f8acf10aa17b4107838513dd04ee01080d9012e04ec16b8093069e00540a185fa8277008418c837f012e0634010809704720b140ae905d01b249fc049813b105e211c2f687271f5a3e1c12a838a8473008418c837f20ba08e20aec02106320dfc82e815d04731e84543415d80420574366928482bb008418c837f012e220433984d10dce1b7c372815d0472224409280970a6e131c913415d8042025c162831906fe03640dd815d10ee139c4b2875489cf0494030803d0bfa14da268c4e700410c66010831905ae03641a78351807a0114096434f833e17c404b88db2732471c2d784d08633103401042d3a4aa2dda13bc277150d03666cf802118b616245cc8b9b01b2008404b835114ca0b4c5ce8b93063216bc2ed849d22620f8c46687d5103a03d41a7922716ed176e16b8b968b13059406cc02101b227ec91580d913f600843da89f324f6176c4d7807513fa193406c89fb235227d427a89f9182a162206cc02106f61e6c01087310bb626bc04b835114ca012c2088a0113f2502c37686f10dce27fc4fe891f0e4e03647658ec31da23ab40e780d7049a39846e388d91ce903660ed80d904aa413a3cdc0210e62176c04b835114ca012c2088a0113f21b9c4ff89fd123e1c9c7f580e304aa3a72398cb970041176e01082dd172d008601085db16fa46a439845db8f361f8c010841f0bb62e023f1c799004227c40b280cb17051e6e01085db21362e021f3d20b081d00861f385db00411dbe82e89fe8bb7170439840218042176a398d05d1c61008639891a90326107c58380208e6314cc2edd05d263112a61d883a316f1127624e81631662316c2548b348ad7054c02288a68953059424ed05d13b912560ba897c84870914121414585b20512240c2d9092903663cd80d8823f011c08f4417a52202aa199c1cf06650fce386876e87d305d44af43cf8d2a12721e6c5ad103d0ef61a591f685972d1c2ed42bf82f21c24289405d848e0172155c1cb090107be35f84168327426c155841f0286064c3cc91a90b8207bc065873121e6453442c93110a0a03d4165836d240a293451785a3057d0b2e4f989ff13f20ef44fb41ef82c6107c4fe8193083e29540f784550f3246a41d782cb2622292a155c1930f321e141f391a921e6453437585050dca1bc4988841f079a0fa40fc872705560f3c7fc43e986fa3dca1e6c3f326222c2c1f383cd07023dca1e6c56d05561c9c1e687270b7217041e79017203a3e1c8028d0709520fd464f8f030396425406587310fc628d21e7c1631e590f361e68fdc832746a41f4879921e64534378841f0e4e064c0b18a3e83272c2c51c819301ea389a0c9c193147a0f3c5c643e9961e15aa0f7d14d083e07ba0c9c7d503260fa43b6441f883e06ec0744981971234ea3abcf491bf1169e3ab85a692ff01ec01e802c8eaf1d5c97e406f80de00b24bed39112bd25ee22d84611ac609246a0405580aa25ec73382551e6125ee124824d1d311dbe1c9876e92f325e46488ca304a6325a4bcc979049e095466f497999fe094466a400b9322002c67f824b192d25de190834b0629) (ReplayFast.packedGroup 6 0x1ca4007468986320a7423f87710de6024c15c860b85a20b5c3db84671a86231223fc2d105aa0a6414e83d905360ae416b826d0dda1bbc3c9860b08fe387ca12460b8b5e128c6a784c910c633042ec909f0042182c7579023202237ec80f8f0502fa194a2b8cab109ee2ab22b2c29b0546139e52184e704aa09246b444f5957e13d455a452787de0f5a28cc30108c90c661e8831888830e041ed43d98a6e212a18cc319001e178c1ec83db8d861b2c01043d9801e188c49e433d8b4232a412a8d2283a3405c6cb81d11e050ce615d884110ae0924463431985ae2e1a182c3d711a508d6010820f070214ba0dcc177046a24da0c7c0d70a3d003e18c86db05a21bc48798339060a22cc0c785cb001e164c3e8418f85a2242c459905d05aa17a43b381b90fa2153c8b892a3056e024c29b85e52339003e18c86db05a21bc48798339060a22cc19e890b20ba1bb416a818f04b60b5c48b85cb0a3e1f442c785b5089a4a8c0e082b7001e0f641ed80d314850f6e01e80850ade222424443d9a1e60d841d8c81d00410cf60a183d9126d0c1618c86f121e60ce436d825b07620c1419e43b1837616bc18c82d10de243cc19c82d504b60b5c1d8849b0ece24543e88545114a053c4d443b186321bc4879833904b60ec400e826487630b4416a818f122e002c2e580a3014e16f437886ed005a04441d883db088215bc4014441814e10fc2b4857087b700b44bf88c10ad210fa1d8c41b0fa10e8e42a836187460ec45f084f117cd0cf62b2893686730c6416b87b686330b5c19c851903761fc20bdc17b067a0c64273433985a2096c16a818f10560a743c98299053605dc16b826d2136417429381f9028608d422086ef0d12012445388f51b0a12d419c901f0b4240448118eaf1bf63c146888667099a18e473883db27fe0fdc6cc433983f220ac0bb836104aa3b547628e631b9232ac3a584cd0c720f1c32c8e9110aa0ce446e436183f2349482a8e0d209618e4266865910aa0d8446ec3b117811a2641586890a6e23663bc88d91b6a3834069904a91b309547628dc901a635323bcd0111bf6034c6cc46899a9e050c251841b0732427c305901f2022408c6fd8f050cce39c41c093fe8c17236412a8ed51d7a3b147318dc91dae199c3058635099a1de43558b7f0d112366769905711a30c94010444184b60b4416a818f10560a743c982d72136149c37987711a9e00841c0872706b23f7c220894490bb234446982551b6a383478a905110ba41023b8c4bb0ee1234e80f87af200e3c147b28d9891a33b3475e8e631a9a3d9476945279d6e00ac12a902e84b70b5c16a838104b51146228932c89bb05d495f863886d70e8c1d8895a84b70dac36886e30dce0b4416b82d5031e096c293885f09ba176483a8021119b0eb440e45278dd21b9c9ee44dd9e66092474f425b85a20b540c786e90da21b9c16b826d05360a6412d86730d3a46a426285d91fc63f9c6f58ef51fd2149c74f444189ba09542208e9e918f3d740ee8d6a82f70954124817b046e07746b4431983a20c62220c77707de110245fc16302d226ea457c3d71d4a1bc475743f985ae0b5455284f109f20fe45508d9b15391dce0be832e87931dcc1f043c78ed20e4c3db85d910550dae16b82d506b200821b0c3c9078e291c2788a5286b30d641b5836d06c22a4a1acc359154e0d945464887940a05945d848579d9a398c0e88d4c90ab38bc27c906887f30fe4552428385060e02426c7a914a1212e15182b6908332240ee81c51aa10cf672e8ec703a2351a0b0c2dd1839046e0b0833d023520be80983fb20011e4e049879320ea231240fc5e324c5143e1bf850e903b0ecc816426b84d634523f1cf7d1ade3e041fd8ee28fab105c336c6790cda02aa3e1c5a7075e23523dac08f06a204b43cec05f00591cde2c685b1918216621efc5b10e6e0f7c3ce88c7222504d61318e5f026a098c0fd857d0b1a234c0a9405d8c0218cc02e4203840636bc10185110b8f02a402745478f6a348a29cc0a10059080e2e385430a8e14e43e180832802080c24747c3808e05cc2a18539031a4dd4050807b0bc91ed61298ce48e9732a465585948e9322bc3a48ed70e9a3b2a3a4c74b0e923b32361c02901da1046461802088170f5c812431f812e22cc196841108161b0c02280e927320f2c37493dd063e0e541bd8878863f002404b831f00411e6e6a282491acd1b0e20882d723de4e7404b83cb0276482c468831580420bfc18a441183761044022920b012e229c20980e9003d0dde4c0824f06ed104620886732416025c1e5869d0c3a1e6c36147a19952093c672479b882220a404b83cb14c22e5c43c80968eab45dc5e446c382a64294232c3150041104604b920b02760f2c01088d1062a0bf46cf801f08250dde2328d3a865b030420841b78e82462c32440c180a6103200fc053003e1032014c3210041007e04b8053036e1b7c3da801f00520084060831f87660e9c0f9c7c317cd030604b928d10a6323c0ac928106ee030200fc053003e00a693083950736489c3868b9720b5007e0298097036e1b944a986cd0f621ed400f837f012e0dec014826503e60cb40708e7c803f025c4a980110036007400f890b098a0dfc84a80d706f6122c44384f90ae50766053879a836f02ac029c7b105ba417437881d9063e06dc16b840b012e)) (q (ReplayFast.packedGroup 6 0x34f207cc0f91b020c946be40f986160c4c6cb409981320c6c1848f6c81331d847b8403fa13643cc299914d23520ae43728505262203d401f809901f2008439382d722a6230c15b8ced1a0e0c5c65340f98ada16a42dc8153265e44d409683510b61026615c909b21e61b9407a803f0ada16a42dc83510132054c99791350b6204b204cc2b9213643cc37291a9229a4c44282841f0e4e0b5c07c8f87013240e406a8d9701421d5a07cc2b9213643cc37280f5007e3dcc16b91a9229a4c4439383511616141420f856d01f23e447cd8fad1e4e3f4412681570142377c7a4879e81f343cc15c909b0dca03d401f8f730db20b5c8d4914d26221c9c138802106a21414375841f0ada03e4050879f0ebe17947a4844525d61f0c5398e090396373a07cc90d04a6314a07ac17302ee02aa04cc2d72352453498887270572036c7c3403fa352453498890f30a0a426c36c82b9083e008439382d701ea050c42c810301fe049404c80c9007e365c3e18d30813308cc9af83b6807f026416b91a9229a4c443938021161643cc282909b0dca1bac15c841f0a660c1c10c845f1f52413c80b8253013243cc84d86eb23524534988872705ae14cc20f83070a0a2c2c010821908be0ae47d483f5019240a437280f50286216407f812502de16a42dc80a10bca07443b580f90a6218a401f818b05fa0d1c78781c9136908660648e010f86401207cc0f908a1074689d859482df162c5628d1b18f2345c211845f060d03d604c82d723524534988872705720a2c07a812502de338c06d8c7882df43cc20f853303f20df416b91a9229a4c44393802106be141484d86eb0f3215b42dc85c1193e0a8c0b7826704e608643b681d107522f62151c5b921e614148a6841f0a6607e42b68c9f06fa0b5c8d493110e4e008484d86d90572064c15180c9055e1cd41a58fc707820e1416489c0854705fc15a83a107490a2e879841f013214cc0fc837d23524534988872705aa0b5c84d86d9057215b42d485b902a604bc2c682a306764c8c1a582b5074a22d414582c90709026604c91a9229a4c4415c841f0ada16e439382d505a20aec092923505af00848d4914d2622107c84d87990a6617044ca8c110326504c38e80cb18a90aee2a280212352453498890f30a0a426c36c82b9083e16a42dc8153233a0cec0a08f4905750b562d48113022204840a981430b321f2c023846485a31c9c2aa89671a2502668d4914d262243cc282909b0db20ae420f856d0b7215442a7854308a6008415d80c90c96026415742bb8e4e0ad415d8b570b4e1f0c38d8ff885771c9c4b38dfe856f16a42dc80ab029e027c1f98594854715b42d485b9024a00f439b815284d72f5c0b28a1084b707ac9714243904225cc129824f1d81041e2d68011020e03620bed3591a9e190c9da4167817a15d206ccc6f02a5003e1e8800e816302e4786406f808e2432031c3e10792093412a8e72801f01bc031800f0dce0b44378851f0db60b5415b80dd0ac901be1688063001e1bc4373829f0e61003e00790a100de036437486d10dc6018c15c82d105ae0b5401080b1094613142ec848d0576059c6328d991d5e408c8039011006602320b3c3b3075a0cbc60e864d17e902c601080b1001e428403782b905a20b5c09d85d90d3a0f2c1078d3505fe429491240b1801e428403780d90dd21b44371806305720b4416b82d50bce17fc34b861d0c3e176448582bb004234d40b380b1068e023c19c85e5065e250c49d8d9908d2408a0b3c48d065624241978a6f0ae1003e03782d705aa003a06cc06f05ae0b5406c800f801e178c30e844081b30b5416882a3228a01bc0b386e305720b5c010817d0c3a419c06c87730e9105f612180210376053c16a82d105464514037811302ce1b8c15c82d707aa419c12d80d90e920e9c1d6817d152d096e0828726848701bc0898167007a0b440dd80290c3a06dc3848243121604ec2cc83d52125090e30e84c7098a149439141b784d600820b3c2d505a20a8c03786d100c60ae416b81250632428401080b10bb23872058c347056d01be15c806305a220ac16b87fd0631018e15c82d105ae0a7414d806300de02c437686ef0f26176446c40b180de018c049829905360a7415c82d105ae09b418c80b102ce1bcc3b885d910b9059e04982b90c160c62058c29d0c164e4a037c29d05a20c6408986e300c60a6414d806f114e090c0bb809305a20a7414d829900c61b8c37387930632044c037890b0bca008437482b905ae0b5466d848d02ce18742ec893b036e15c419780b0836f05f442b41678ce61a74168406f9052050c04981770d2e029c165806f0e82206432483930a924562031c299053a0b4416a83d902ce1b8c4148697098a050c12d82cb1a9e018c0db41678cc6059c365811305a20b5414c829d07b21a246a78063266e1cec2a5854521aa0d5423f829b1b0a16bc01e817705720b5c098849d01ea053c9df802107260eb442886f30f320fe41b78855069d0fe616b82d507f1198e82e82b905ae419a0b3c6cb05a20b5414c829d07b21a246a7806308fe417415c82d70cc61d2c55389bd02ce2b1a031c1130b5e05dc092812b04ca054c01080630b1a161c0a18555122e48244bb43f995460fe485a8aa48e971b2c08993370e7e1a246a7847f05720b5c3db872701b11b2e3448d4f08fe) (q (ReplayFast.packedGroup 6 0x147c00a85af0146004c00785bb09321cb4907853d0a9e04f4005815301ba139c13981bb1281005602a8015273224340e080070de2063a00ac055000e1bc4007803d002a236c011851e802b004c02a804508ca001c03183c70f6e04ec00a4055800e018c00980ab0576024c3db8055012a03a42d685af04222c0c024816681d3004c03182bb00aa489c04ac0f501d1015605580930026001c03187b705ae25e465280f510c61674411846507420c52003c063002601540558093012a001c0f785d8800f025402a80ab012607bc003411f808a2c0a003c0550156024c4bc8ca5023e0fcc0bd88631236208c00386f882f7015415d80f500c6004c0bd80e981d2419c42382da82f7050c424805501560e4c0a1809312f2329415d80630026208c2ca892d0b5e2c0c024905d02cf419c49a87191c4e4b7204ac0550156024c4bc8ca50026236c45b888f0c7a08ec43088230dea04ec29b8029012a4ccc2b790fc82c301e4016409582860df42fd4055801e015446d81430126004c0968063012a0cf497d863d02762c0c2fd837d06a1047e69a8020812b003c02a811900c6004c06185d880ab004c031882b07ae0a143ba805509ce037428f86ef046e1d1c41e4055825a09cc1058055046e0ff43a6816080c7004c01f4025812604da00ad30d0fa1004e00f84130026024c00788db033e21842f8832d004a0054022846506f60bf2012d39921d216bc1db922680270254055821d0dde014c28f882b07ae0a143ba802508d6004a012c0ab012a1bbc28f803d004703742734013812a02ac00786ef0dae014c10e882b07ae0a143ba80131606008c2e18025038246942d34025a86612640644023812a02ac00786ef0dae014c10e882b07ae0a143ba801300370994581401380c6147c055801b0026008c012808f262e3c340e084cd16b2201c149828d04aa3b7a04ac11f015608dc007805305ba20ac10e83d702f60a1400d80130046009404780950e8e1dd40e08b63159a02bc0598a551896059c0428c3300ea139a10ec0ab00a6426a0bdc11f0156014c41582dd046e0f5c1c882850e8e1dd44d38acd02f616bc252821d04aa07141248ede843b02ac16e8acd001e2d8c029882b07ae0e94126821d1cba2fac45683bc874b02ac16e8acd001e2d8c1d28e53077b02ac029882b039e066402a837b080d0e9605582dd159a003c5b180530af2394c0e7819900aa0dec5e6417b89ce02ac029882b07ae05ec06780dd0382147c27f84c082f705ec11b4391823e02ac0078b03007a139c06781c120ba4d4208fc01f074a0464379800f11b6024c430819f0be20cb41de84650722008408f84bd02a5047e9cc837b023d0ef687483b786f6416a1d2c6f526ce223a1d0c01d002a17f409d43978b0616340a1802e862b0c042f8823c800f024c11e85f108ca001c18a84bd02750e2e22f8f5c870b333c2d9907486df00f4047879c86c7018498b427d851a08942668eeb0d59055e13e815707ea27821aec67909550d661ac8b6b15060da45c1434f89760124453434b8142180c06c430f8dd21b9c45d400d9d720032185c94f075625ba168c01f0f6d05be43184d0806b32944bc863c803f025c029801f061600d40498537061e32944bc863d081a16bc04b81250bda489c0b741d380f217b2090c3b30041030602088b0806b0c2c00f8053061e024c04b82d1018224141a588c510c219ec2c9858112f232944b680f509be489c2b580a70252048407f85e50946014406d80dd048612ec73f834f0a62137431d81d3112200d21a7c6eb0c510d2e04b801f00a60c3c4bc8ca506160b4404b90e91046245c19cc20f08c90c3e18780c0864f31dc1298c6a863701bc18cc05f04c90c4e790824d1efd0c2e029840d00a6007c18780aa85d709146b440f981c23e0a013c02701f220e427e884481f340e412982451ec1007e18f892501f2482c00f40f9861647bc1368053081a482c414809302ee0c7c25f84b7098a128c175804523b243a42c585850ed610d45cb826501fe122c0928121025202fc3a186df004203e406d80dd0fc61e1c4b083fb1f3d0c3e023850f012d0c2e18f84c7244e20a2184c5af0d210c1e03387cc85d7482c168c2d100a60bac1688709214a36cc0a942eb972e47d216fc82907264562168c2d1063e16bc168830705be0c7c0bc8053012e131425f8309105247bc049911707260c2c8ac8da90b7a326c64e8b9704ca054c053840d17f6007482d812509162e54633857309de0baa185c053172e4702184c307222e007a183c09705aa04f400f42d58b26161c2c6858305a90b7e16883e7063d0b561c888ea85770aec9dc42d18f62014c16880c101560fcc16a809700a60aec05585af02a214dc010896d01b60d8c12a83291c490b463d882d085af1da446242d5812e3294055800705aa489a168c09700a64ee416880c0800f218c003891685a3014c05583f3012e0dfc16a883505a2008216ac979194a01140a78151024a21444b680dd04850b4619383291d510aee1c5825504a23e1a15cc0411c210ade11f839724410ab633482aa85471eec5fe428b85f60be43b2870b003a008c90f8796806300c41094273840e04b2138c3bd2339099e2e5879684331e5c8be8ae083a336943d6884c8393045c1ae416f80be0184156891b056904b600782de81f303e469f8d4b061e) (ReplayFast.packedGroup 6 0x1af4240826680371af4047801b05b203d403b8085019a1f6a042c10901120b64042821281131da42954085879e1da435e865f04cd01de00d82d90156023c35e91c900ee0e3c183943304261bac0d9407780360b6405593732392173435e917d0be20b6407a85bd014a04f405e892d0a2e482441182fb08c9006e04786bd099606f429983d70f0a008c03b88bd079202ac41586670de21bb428f82370c5a1a9c44e814d09e61184273803d00be06ec00d4077811e1af43b4821126a22c0c0a1835a808709ec3a840238046406c03b80430db2209a021c0431f06088402180f50ea601dc011901b09ae010c7c1808f1e9203b203bc04301f101c60fd80708087008c80d86dd0db6082a011c0232016010c08a80dd1b25010e7c184250047008c6c9807701b63e0a011c0771f06088434f80430046025c0208173011e01bc04284fb05423d22042c1d32645008e02180771f0602140608f3d04ea03ec77f863502d6081410090131fb2008c59690010c0a02242ee87fb110600840ad836d0c9d0226021817306360222011c077008605ac102901301f63bfc0448f8301823cf413a866b010a115423d802282d703ec77f808900be01dc7c180c11e7a09d43358043008202140cd89a508aa11ec8098023a002181401182ab094601ba07dc04302e601dc060808906de017c0208f83010a33fc68081eb10ca0cec2b7810d08e63f645f1855506a63fd41ca838907e22a5a044c07701823cf402180411f0602146fa808902d63bfc0f588650d92115423d901320021814954888321be23c407d416b9bea3e0c79e866b010a010c34f81970c6a480c15887210fda147444f886d0402404c7ec819d11f64072060c04304ba010c03b8f83113e404c316816b040207ac7ec8eff018240740ce88830a4206847fa40c18182010a0b5c901008501de021807722a61bc414240779e7a010c03b8043008e04546c981ff03ce3bfc14380cf1bea023c1318b0304b6128c4174115808607f403b4085810a06f403b8042810b06f40218f83010a364c0f181ef202609744814085808606f485c81151fb204ac0de81231f06021434f8cff1a023cf40b5901303963bfc15988e882d704547ec81251c7e04ac0de8043008e048c9c3901d010a37d467f8d010c3622641fb8225276e278c3f9900108aa1ae208ac0431f0602140de869f03c2077c0e390131b263bfc11e863f05664b3a042c043010a364c0de811500ee3e0a08ac1bd03c631fc8094085808606f403b8f83011e05cc1b7808502d6404a042c1bd0082043402f80850ade33fc68081e103963f6477f8be3022a0d342238f4882d731fc0214077857e01c6096826280873aa4038804300ee05c46c9805f037a33fc68089a5202607140ed816b1dfd05c60ee81d503860b7203bc07702e201c407a8f8301b6364c1b78115071d05c6146807701563e0c07a80711d5209b415282291dfe3fd41fa80db1b260dbc08a91091f060fd406d8d930c6a025c0b881a103063f64000829f136a083480990bd21b90a7e0b283d3007e2f5a146c07100ee02ac7c180f501da09ce02f82650a6d03b606d8d9280ef01dc0768d93008601c4754829f051a09643eb8f3d0bba3bfc26086f104e50a7e37888272352141443340779d5209b40768d9300e20a7c77f92bd0fca1f64021829b051a096c3f6882d0fd61f2479e866b1fea01dc80f82e50dde404a03bd00100ae00cc376901308be01da12dc4bb00922432076c07104b603b2139c505104d096e7548071024a38fc01b82bf04e6010c12d8455090a404c303862d125d096e1039322808701c4754900b0be6364c02f82db05fa03e415f8125040e096c1398e3f202600dc303862d21ba1f84436865108aa116c0428043200103e607c900a85fb3aa417e8f830156075c0df901308e23bfa17ec1bd1d52049412d9013038a3bfc0ba829f195e0d1c36a425b8256096c376901e85bb3e0c80984b31dfd0b6e03885f31b2603b67ec80211d5231c418e81bb1c7e03b41b7428d8f8e06148098ee5200105ae19d8fd880e301c41108f8280e30afc038900b0de200fc413407182d637d412c8f3d044a1fdc416828d0cd601c46c984cd0cee404c00786ab06c618d477f416b80e2364c15f8df5025a05ac0de81f120163bfc73886650cd63cf4007819e82d701c46c98df51d5205ac377812d04e6404c0de81f11fb2181c3168eff254e1f9487b82db0a6e04ec79e855b0cd622e48008383083200ec43492c70dfe0bfc63842db837a37d477f8fd9007a3aa405184bb200200ec9638945063a31c40dd8e3f01da45ac01690d509a901c60388df5019e364a15fc05318b6209a142d1a9104d096e3cc85cf07ad08f644c825c843b185c15f4217926e08f2105d3dd104d07be0f181d52026226475441918082096c0f585df0321063e36886e70f1d05ee28a885302ee19cc289401390fa004c647885303de05ec0c741ef8cde19c4411418f90fa004c4298c8f0c3a1a7425b88230e0e06ec289417b8bd6438a009c6730c3a085c48b814f0126004a0b3c527128d03a647b857109f22ae206bc5d90605018e3438dd880ab223c41540238c6616ac328401387720afc1cc40078026018c0038055001e00542d7802311b622b43db4023800e0154378800f0a3e008c04ac0dd01ae139c9e181c08047001c02a86db0de2))))) (q (q (q (ReplayFast.packedGroup 6 0x3e407e84e50de21bbc45790231b321ebc33386c70c6e1f5c3f084a310d621b407d8439123903f607c80ed019a14cc1eb87850046052c37680fd0212199c0288751050e05340adc2591cd105363338751050e05340abc2591abd05363338751050e1b1c31b87d710d603ec27582591e71052e8118d991f7a045612c8f42821303e407680cd00361e14011924f04b2132c07e80fb113a226c3de90f720863ce47348f3b0c22357a07eceab201a40543088d9481f7199c07d40f9803603de82e838e81db033400d80110a660f5c01186bd0db61b5c36e88e31d5e01543d790111e0a18444a640cd8036033435e87d5076a0322066c01b015603dc047853300ee00441eb87850046030407680cd01921f34265805101f23e1406d8d9481f3199c31a80430d4e35bc3d9889c819b033404780ab003608fc07c917d002201dc04b823481f718d435340f98ed2173207bc08f0a66006c055801107ae03e407b80c181ea1ffc9e193230dee183c32e80c081f31af447193c31e0a3b8c6a886d9044503de07b8caf0c4a0cfc2e6917c81ef3b8c06d8d5081db1e147578e7b1a7e015c0218eab0db2175a021c667008502f607a86f90dea19d428640b188ca0d1c014401b801e02ac0448593002203d400d91410452025c04980bd0eca17940d580b0817b01143b28097277e0724058c4df0881027e33386350d1a2dfc35440898d7e45f400780ab003608a404b809301ea00442de80a9014a02f437b80f702fa022404f8823016200b48e9943b172a1462058c6bf22fa05f409f9331213e03b2044c6bf016204fc07f81530afe451c8d0808881ef14542e88440817b1afc350801b001e02a435f917d0156025c07a80110b7a05f439380bd0a06027c41180ed870200a205ec6bf22fa006c04b8011001e029405480ab045a03d4a0880bd0c52099a036c06d0e5d02f65ca844081134c8c5bd406d889e1c5200dc00f01560044003897900361afc04982d722fa003c2de82b512561e5c29f85530e7a2f8c971890b00da0bd437b406d999a053c8ce401b8d7e003c055809305ae25e400380110f2e25d437b86bf01260b5c3cb85530a7e24ac8be92d1001e16f439285e10482050c8ec8ccd23ea14dc097401180221afc00780ab0126006c152806d000e0b5c3cb8975015603d4139821280db003c05580f50d7e08b4114806d0cbe1864133406d801e02ac152809301ea084c01e836f00be23842cc828b0111000635480010f46227202dc0d51dc501668118dfb1e0a00c602d868a8037004435f800f056a069c05580f5003615fc2c785910cfa1e5c2e5865f0dee12c404f849f02a5006e00886bf001e0ad40d380ab012603d42de801b0f2e151441180310846001c42387268063004435f800f01ea02ac0498bdd056a069c00d87970e7200c400388cf0e4900c600886bf0f2e154c00780ab012603d4052802d0b320864079401b8b02164c2f28152802314cc2de8011003603d4055809300ee025c02c87d50ed200c405280a90286027c496862f00da447421d865f017a1b642b7808305ee17da05ec3d7017901b600d80f50156024c02c87d5002200c42998077012e02940a1862f07ae01b405ec0031ff6055c6fd406d803601643ea8769002201dc07a80ab006216f4054809f028624b405280930da61ca436c86b7029601e410f40318d6200c4369865f09550166008801b015601b401886f7017a14cc03b809301ea06f43c28023014a02a4286845501da03dc23d80f902da016430686670c5a13cc441888510d61f64354929d050103e673d8f81015a35ba07bc455004603dc73d8f7d1f02061492384f281ef035407b8dbe80634f0c01840f79be637bc6fc92ab11421c7c4c340ed837a40547c28eab01da4f0c03e847b1bee00b480186c3030a07d43eb8f010a4218aa076cf850426365424a80d11bed01b605e8533003601dc05580f5002206f42de80230cc2186407680a9013e50c407b8d03201a3aac81090031046129c0368b0881ef1984299801b00ee02a4a1880110156027c07a8619012e06f42de802301ee03e47fe8f8d04dd03e633080a9286203e40de84a7030a403c67b87dd10461f3c71d83290a3603f207ccea5094e3a8a07bc66701ee3ab464b8ea30c12208c96c8e170512224a07bc60d0d1a224c86188df030a38e4679882281db0f5c3758ee50a1a3abc8119007094603da060c937047d02f6008801b015601dc054809f012616f4107823f0ed2050c25040778156024c2de8007116e01dc11d401b85b2001c05e82d9002206f429983d70f0a008c41586db0de21bb41e4851f046e199c300862d0036139c23084f3110621ac35486a7099a0704260888d06920a4479a401b8046199c0de81f127860704738888c802314cc1eb86bd003641ac00882d9000e22cc09d80bd105607043788f0d007a147c06984e6817b16f4049819f116e01de43083970345004600d906b1b4e1af407a80ab012601dc05e81090ed229b483a853f0a9e1cf439c84e1102a4e6c28986eb0afe3304109905b24d6004400e852922d6466a05ec6bd017901de055809320d61af401e853700ee02f611f939b0a9e0ada03bc0f50d7a04241e78077041a1bd406085e3017a416c53692270a9e15fc40a40bd828602f2060c7690d7a099a05ec16101130074042c5e5266101de1e787690212) (ReplayFast.packedGroup 6 0x36bc652800f004216fc0648183075a2354643825518f9060e6d78ca5000e003c64c8ccb0126255a0b8c5ad069505b61eb8a6e82d7007c096825682c3123408f415b8106047a0a6c4992342047a0a5c0a10541047e08f803f0295047e00f803f023e41740b28a1e816f46548c09231016e17920a5c169023f007c5f8905d02c628c2052c0a50a7100fe00f803e82331a0407541099f023dc40f281cf03b63b8c0c88e7a815b02b477181d71cad040e48b80aa81fb0d1c69a40fb9e22117c78540f9803e0a8c27b8356819b007c5ea83a9182502e600f8380813f007c8334097a0ea0d74829408d803e4b72029c10301fe028405c937b0bc9004e0098076803f007c029809f012e4d9c8f780070126255c04b4053865a1df462d805280ef023403b80cd1d5d01de03b93b0811b000c03b8fae807700ec04640f790564bec19e80ed812618f204fc09f073d03a62a385a08183339c68882531a4902c604985890475027e1bf832c80a7025c04f80b107ae014c060801f1d5e2d2c0018829019b094401140c1812e08e4029c053013e025c00480b185a60ecc1d38be6813f007c04f8097018202c2061c8db105503061d580088163027c04b816520ba27bc1d98008813f027c82e81f2813f007c0b2876f10b6025a043c08705d635da043c24d04a6357203bc25309b101968048f5504923afa02cc10d0059015625f80aa8087419c718836d06ca221a014c1bb04c9004e5a5882900aa00a40098cb92376024c02c831f12161e9431880430d9e0ad402d905d0a120b1c00183ed1f25016e20f892280872d2c4538049008612344b880e9032613d202acb4b0ce601644b5404380aa4042014c013169620a433981770126016418f80290c2a18fc289802100860bcc3848381023e0c82014cb4b0d5e004c26d80590df614dc1a780291bf636640688f88805301645a5801309b61bec29b86af0d0200a47ce8fab1d123ecc02d8d7b0c2600ec1a0862d1ef2117c18b924a80b72d2c00984db19b2016418f86811f3a3eac6728e891f66184c01d833b0c5a35ec0ee845f0ca222143ec832f030d00a61278d4d01a23722009cb4b00b200a437080130a6e084a009c059169619cc01080131972069434e85e310f100a602c8b4b012619cc0108013023e32e4933805b05da1bec0fb821d0051016e5a5805900b619cc34e405b8a6e494a02cc69b19722d2c41484b719b2131c02d86970d2605dc25f805880b71a6c5a58cd92352016c02182d505bd0166933805880b71e842d04059828618e202ad1911f49010e0108881002734d40098e1c8063006c018845d1ad609146bd40319f3a09147a9401b9f4a09147ac40118b6a1eda002c3371dc5000629980230f0a00440438001000a1ec40bf86ed0db61bc409680f7025a03b400d8d951a5a363c13e8156803704b40ee87c70fc221b400d8df71be21184279401b8036034c806401b825a1f1c3eb886b0cce18b435480b30d4d001629980088003006c008800100c2015495c8030800300140008087002214cc1eb87851e0a395c6e587b100863b8c0eb8efd0dd6115a021c3d71e0a1b6c378812d00b1001600080870036004429983d70f0a001402186db0de2030c02a8dcb00b33c0477d827d04b23b6a02acd27259e1cfc32387d10b162ccc09385690fde02c2021c3d700ca3c12002c0010036004429983d700863c14693800501e2105a021c01b007a00040438011018200c402d8dca8063349c0028535082d0006043801b0f0a008c04f805500ee00f402c80c1019a000401880d51f0900066fb8dd90cce18d4021827b00010306299801b00ee025c055809301ea021c00886bd0faa1b640a1862f015203046ec8df11bda0fd481840c191aa058c4d680b3137101662998055003602ac04980f5032e021c00883d70f0a008c0018dfb00b209e43ea8a7b028618bc2434055832e021c00d853307ae1e1401180c101f237ec02c901900aa18cc08c8b370eb503e606080870036004429983d70f0a008c36d86f1018603b431980cd01f237dc12c8b371e7d03e60188df104b237441438a7b09f2158a066cdbf00623aaa04fc53307ae027c06080cd0db614cc1eb80c1019a021c00d80110f0a030c37880ed038a03de4578dbf1d5609f40ad40ed9be64054804827d04b23cea066c9ab1d5d0306043801b002214cc1eb87850dda1bbc36b90231bf64044061827d0229027e29980ad01821b4c056853301821bac00d8077032e021c3c28023019a39ec1f58f851efe183404f84a3094e4a3c7be40cd837e10146df40c187ae355400140ada5023e040df8ea6810f006c0088533015a03b40cb80f7010e02ac04780c10115021e299801b015a03b407b801107ae1e1401180c3010e4f0c26580cd032e3abc81193ff038a03ec0929019113a391486193d70f1640948658e1c810f065c11386ed010e3aba07bc19707ae1af407b86db0dae3abc0e287ae81db02b400d80110a660f5c07686bd11c63c1436d80f7a786022a076c0ad0036004407680ab011e030404593e302b103b6056801b002214cc1eb80fd019b1bc437680f70212089a056c01b002214cc1eb80cd01da030c07c80fd0de21bb407b81091cae3c0477d8efd1aa211840564109995e440c260844d0b1e45f207ec8371e09030e09687b1018620aa07cc0ed019a14cc1eb87850046)) (q (ReplayFast.packedGroup 6 0x18044418e8f0a423ce4953881b1be102d601f800100820b6400c40739aa236446ca84f3110617740ab404187ae03946cc4001807e0f5c036835f09ca1bc437486dd0f5e366478280232046015c00082d9042a010427988830a420ccc7fd404188aa05b401287be8003008c300863307ae366402b8d0b025a02d4231807308b2098c4578001119243140208f1306ce0cd40e683df032d02d6096860107ae3664747811480eb034c6e58df30c020d2402493991ba101c66a88d951b1e194c696406d807e1bb41eb8d990dda0f5c37780e480d306ec10e872680c30f5c01083b3075a0232025c6990179010631981c5247900de2a0811727b500762e582d0803300dc01f80190152029c096800b01ea099400e804104a205fc0f982c5016a076a020c019006e02a409680f504ca00fc02f8061232a08fc0ed86eb0e8a0a3a00cc03f006e07dc07a817d003205fc8ca823f007a076c0fc86eb0db20c340f080690ade01ec2cc806d0082012c09282230af615f419d828f22a60ac2025c13102a203fc120804b014901b60868113024602941628108808300f407a807b0b3215bc0208241051e15ec2be88e8808301040e78243270e049434781cb1f1501a6375817f007e219428681cf00da04941214019806e07dc07a817d007e41740ed806900320e3c0648307015a022c3758503009e047c03a82351ade072c6c84069821a04441b780a5015a01bc3758158803300dc0fb80f5003201a427687b480d3023c01f80ff0bca176c1b791ff0159006601f905d03b600dc0fb80f50032011409280ff00d20fa40454019807e00dc0fb80f502fa41740fc81db011e01c400080ab0c4a022c14792d3007a4c8c4ae8f4902560fdc29b86eb251e08cc23a865d226600645d181d680e300fc01b81f701ea05f482e81f903b6023c023915300de013c9c38f8b120604a40e5868f11c60fa4033813f010a054c93080708253095471e406982fa013c047803f024a179409480ad18fe01a424791fe83ef00fc01b812d04c6000416841d783ee4caa070c0e1090502b605681d684ab3ffc28d901684a335bc7be80dd1efe141c375811f08be3e020f0cf8101aa37ca0e7c1e1039e3b8a121cfd71ee2072c778424182a6179404980a1025a02aa102c45f1ef9076e45f820483af3dfc06e8d6e815b038406d8d8e806f090404786e70dbe1b3413481d701c2037473d8cd519ae3e046b7803d00be4c8c2b7803703b602b47b8817502462f8c47486b3231a0d3201bd32308aa017c01e8f810c0e3e14316808f0ca222143ec81bb0bca099401b8e2483af090404786e70dca1b7c36682691d4a3dfc806900903ae036c3038d8f007a017c9918455255222143ec81bb0bca099471d8037960600dc86e42418dce1b9411fc23f01c203546f8423f89063dfa0ebc6e50dbe08fc0eb80e1201108fe13486e50b2d08f67bf8f8108b63df20a0c141008e050c45142399b2a400c22f9014846b354477c845f1df908be7be842d1f310476246811d023d086610c82170951026604c8f76844f117c08f4225994a02ac4bc88a88447054c8e985d30b310886223811e843b16b40828569233e03620c4c00b0d3501060209389031101c69ae8654803f007c0384043803e010a008c01f0021035e00f80d68433007c1d84217803e2332108c01f06b1082e00f8282840b007c2844203803e09aa0fec01f088107e600f893483ef007c0fc4195803e06520f9c01f0a3907c600f87c083df007c1bc41e5803e17620f1c01f1699077e00f899483ab007c87541d3803e258a0e6c01f1549072600f88e4838f007c4b4412d803e04b20e1c01f176906fe00f8a208367007c5fe41ab803e288a0d2c01f180d068e00f8c0e8343007c605419d803e30620cdc01f1839065e00f8aaa8327007c5ec4191803e2f5a0c7c01f1691061600f8a288307007c5134167803e28120a7c01f144902ee00f89e0813b007c5154095803e28b2048c01f182d022600f8bda80fb007c5d8402f93020ddc11740198eba20242aa400b898a00946d780ab0016024425d804900fa001c09f8143029e040c48d85e90dee00649f08437224d00966d7801f005e46a43db84c5001e00bc00591a9003e164c2c885870b1a160c49f8025028620ac0b381cc80fb131400f817302ee00bc8d4807d0f6e20aa017c00b005e13140b98001028602ea017c02f0016164c044861f0d26172c0c740898112025435e801f001612ec017800f0b2616442c68583235224fc06481431b5e147c00081c106c2235204ac0890016024425d802f001e164c2c8858d0b0624fc9078daf012a147a044c02f001e002c2c38396805f002c044802f10ea131405584bb013a1ac437b933308564824003409d8b26161c2c6858311f2027435f91968113131407a402f8016164c2c885870b1a160c0c186930d6219fc61c8185005e36bc02484bb0486007c2c991a901120e8c09f89328307060c34b86270c46001a0c2c1430015060e005809d098a36bc055409d8b26161c2c6858311f2027435f82168177007c1b5830a801736bc26280070986002c291815280171314003800b0c461c1c395407d803e0ffc389400b803e131425a84bb0092130c29d81830a86145c288818512f2002c0bb8093000e04b401680bb00fa497a0c2c51104060dd20c1c4c5096a130c6d48595003e) (q (ReplayFast.packedGroup 6 0xd1440887f9101a195c1ee80af052e211c34f81a30f2a2ea44054071926201f2031c063034900f601e806180ae0ffc030403d807a1eac030c16500c100f601e83ff00c307943cc80712376017483a877b22f61af4721930c807b0f5c3ba877700e607943cc80712376078c0788769007a055405780750f52071c03e873302160f7442381430e4e00841d982d901520184045839d01061a640c5865f18a61894109408b8f3203c403e835f05c209c41a18e3310261a7c35e87c501f2134c0d240838ed20e74400823112a101d60aa809e80e707943cc807101e202e2038d05d00b501be2b7811e80bb017404e406d87fe00841eb83a903221e9c0c9405d80ba061202dc3d70802023402d820280c71ea46224061832a018461e87a9187501863d68782807b00f4103820d03ca0f5c010808300c6085c1da806080c7079403183b5023e0ffc0dd8799015208740ca928903be1a0407581f880c7047c1ff8021037607941eb8799015208740ca928903be0464066403d807a07942de8799025604940dd80b90e7e1cdc0a985810f2101763d3818280b70ea4010405787fe0672017c02f0bea17a42f887e7015500be055866f0bc217a40bd8671191e208c02d802f0cda17c42fa805d0602015c1b782b125c607d40db405780b6015a02ec0ab0cde19c42f085e902f6323c41185f50741016e055866f073500be02d80ab0cda17c42fa85e90d2a1f4c159802f12a5015e10c8056805f04ec06e836f005d016e05585f10bd217842fa880f0cda1a5415980ab097e242c047805b01ad01160558093020608ec020d31f00670b440f28076803f35941268929206d00566d6845d2079001e230845b1b4209346b1400581f6356a001cf9508be3e7a000c003000e00144ac811d025a079c0de801f006600042858d831fa6089c7eb4007802a000c02b829923de001a00ac003000a017408e80570082000c002811d025a06f4049800f008a005418285b90b52142c09b80bd023d001e003820f033d0176036800280af011402b80030046092c02e8f430de2008c1258003000a01747a186ed0239015e022805700061bb4415805d807e0f5a02bc0051d46011469f8003023a08dc272845f023e142c4574045800a000c37486e3023900ce0de81e703f607fc00a8032800b000c0128daf000900ce000885e800b012448688a7000a139c06781c0800b000c00286e90dc6239a002ccdb0926000c225844708da003c373830f249e0f5c3bc4003815a00140198493098a000a01cc48f023d00ce0568005097e1b8402e8075023e000e372850b000500160bf8057006600e4022800511e6018c03a811f109e01ba031c0ad04b605fa02bc0330072011400288f3015a017412d84bb069e018c0688070808b335406d8326807300cc66b84271b5e0172002c03300460114063817f01b6109c019806f094602b412d8005007101160198047015a024c1a79153094616bc31e807304da050c42880391132186c32d83b8807301743f1403392da036c055803302fe18946cf8876806702b4055834f0066047c03a896d1dc6015c045802302fe222c05a86eb1f1100ce4b68ee300ae022c0118e7b006602b4055834f1efa024c22a80d3160601141778e251d2e1a8c7c080e500720aec06f8bad283a1f7a06fc6171cf60c4406f40e5804639ec3068033107e1f7c9e7818705760c4430b80dfa1523db2069c5070159031e6b782471abd02f66358cf308be33ea05acf851ef6199c1734073812605040b74071804625b412391531abd017601f83d7058a047406d8c6b18da366400a86e5004625b412380471abe229c049863d054a05fa027c507023d000e1eb80031b32004c068806f1bf5010601f826d0de2010448586e90dba0f5c0b68f05204620ac08f82930126140c0638dfa8083141c8d4816d023d005600a86f1008200fc00a86f102fe023c027805d097a12c403980db18d631b46af825d0282165416b82d080bb013c00a86f10dca008c36c915300ba115406d8070809f005437886e500461b646b78ee31f0a02d48a98f1b050e013a05ac6f10976094203acd6f040a3e02039c0150976141c08f82350db208e413d84a30dca008c378821b009e01ca038cd6f1aa236446af8601048e0ab202ec11f0f7e143411a82390996199c198805d1ade357c13d8f25105a091c9e4405d8852157c1438f1a809f199c02b87510f0a0b4200ac015023a087c024808f00e2482c0b986270dee01743df804f24d2159c24888030aa2112c09f8101272203cc3a787091511017608e920b0046128c005825d00e601747c08ee31efe1a1478d405d81be3bec804805d1e7101ce6b78d511b2201746af4071802a01061098018802b1b6c3738015235245340204015802a04b4011807108aa01cc00a802301ba04b477d900d201218042798e8f110a3ce43ec816b0d8e22ba038c015025a02a4020c11d2822012408e4015823a0b64012801500921efc4e59105000d005608e82d9004a01040278cdb272e0052020c5670922152417b915b023a10c4217851105b200944599399160623d42cc90630b6a249c8a6811d05b20f5c02082d1105501066d782d88003003c1af806d007e000408e80410db61b9c01180b5025a009410a804f0f7e4d2c2b3845505ee02f4433807100ea034c6fb40bd9b1e3bec806900909e6) (ReplayFast.packedGroup 6 0x1c2410581b6803f01240048011015244740828009002202a488e80d7011a05d400f81a701b1007e00480110152447482e837303b5005e2e5894a8023187c8cb4009807e007c0048011079a076a008c0090102033404b81050266005a004c0110012007c04080cd00e6034403480c90c46010c0158056808700ac025817e80570b640ed4011810201a404d85e702950026039804300920204067800900220334152821302ee007c42181da802300240bb822b010203340398043019e00ac723822d04260044032809b012e17da032c17700fd0046024800900e6010c04080cd019e00ac10982a70022019416886f48057007c00480490055010e00880810086026c0344043803e0b34004829b005708ac0bb807c8023020404f8009019e02dc066809700e600ac0088261045a003c37a8177003a1e5c1684011801e098437a8043001e08a41168177054a084c00885130c921d0439e93a103f9010e007822d02ee0ad40218513035e05c2021c177002317ac008402b807a0a7415486d900850026039802b001101f60af81da809b336c055402b8dba03aa004c00f001201cc055803d010203343728042801301cc0558cdb00120204067808f015600f415785b700ce180c372802b1f263924815903301b63ada004c073009a003c05586e500110136039804d00f903ae36780aa80fb01f401e800f00e6020406780ab05660abc2db80a119b6019c30186e51e5239dc7b38e231eba036e19192aa80fb01f41c380e7168e225448980730102025c1cd858b0ed6003c05582b3055e01241f480ef127101f6039804d8d9e003c055401f807a020406780cd00e601f40408097019a05d4026801f025d012e468804a809b036c02681bd007a020406780cd00e603fc082804f00421ee490885df01d6003c37881b501fa0caa075c15907d2015c192804a81b700f404080cf019a01cc03ec8910de201f2040c08101ae188c9ac40d7809203aa040c0490152035a021c043027101ce4128173043a171a038c16100e601c201cc4030dd600e203dc06f0ad2036a016c08100f600b2052c22901cd022e088808a80c31884483401f8222005608680a4800f001c00f8060801b003400a816081f74eac07340f98ed20b42079c6df2352004a078c53501cd01fe2e5807e81cf03c401f80e681e317040b4905d0405022e045855481d702a421e4017837604142b485ad043a42ec00b80b90b261c02069c0d10442034a073c0e720ba285a073c163032100d643f8034810b04fc04240e58b5a12ba06cc5ad01b1037e01e870280ef00f403b4087810e000206ec8fb015501a60248068802f005c08340db88aa10fa06bc4550875034e244811e81a3140c08f40cf88f2047a066c47b023d031e23e811e817b11bc08f40b788da047a05ac661023d02b632c811e813f10bc08f409b8866047a04cc65d023d025e23b811e80f701ec08f40818102047a046c567023d022e225811e8113112408f4083807a102203fc175035101b60368daa80fb215c40b81dd05d101d641d80231f02091c79d403180620002009c03d002501ce6b2845b08c2358a038cf551e9e11746b34003891a047c0388073000635ca039c45b08c235c2038c48d023e3e7c6ba845d1f2d019625c8bd2804b003c01288b7061100360008065091a047c6b28249001901b6824845f2075007e00f800080d312ec88e4063a0a236d422f904080c33d54823824d20110056000801500c2117475d82491e9d01863cd8000802b25ec00040078002001c2cf801508ba09347a7401b8036404202ec313132d00be116802e80b74c74046405782ba036c06a8d288097012c06d80cf1bbd012e69880d51af1010e06d80cf1bc100f6030803d03ca1e6404f922f00d900f602187ad007a012c007805700b61e9c3cc81e501ce48bc1e69195038602249c8802105f21c9c0ea8365121d016e02b803d037607943cc86bd021e02dc8c081470b02179489a878e80af010c3d687a70119012e025805703ca1e648dd805a8097015c0f287990d7e46ec1eb88ab23aa0b3c2db87390ece1b1410c87990095015e1ff805707fe078c0f2879900c648bc034805d0bc617ac2fc85f10eca1ce438786830f1e00f40f285d5027a16f4010806d0e4e02240cd81c30342026c17183651bc5017601e81e500d217543cc805d245e01c424083ff03c600f40f287990376008403687251dc202240cd81c30a5e0b8c1b28fbb1f723dac0f68de680e300f40f280690baa1e6402e922f07fe078c0f882c10042084404c820f21c60bc2034c1e50f3200f402e813d245e05e43f885df0bc60514932811b219a2662031c0a900bb1e640f2805d119608641eb405d87fe015e02e81650085012e054804a8087010c1ff806d0339010e021805703a2060a02bc0570f320794465876902924be43f8869901e20e14034806303e200f41eb877700e23c1c77983ef06d20242034c06303e207943cc91bb03c603c40cc80710ea9018e1ff80430f32079407891bb007a071c02e88cb0902025a021c0730f320794078805707ae1dd40aa91bb03c61da401e8401038e02bc0a1804300c61af43ca853f0a9e1ce4602913509aa416c03f849f01fe0e7420a84e280871e640f280f1237600f426580c900d2010c6f440738f320794078805700e246ec0f183d702aa00f40f88401013e)))) (q (q (ReplayFast.packedGroup 6 0x1e0401b81ee8013059404e800102ca00246a7814f001606fc27b8cbf10e21fd40088911004100460b281c9004e163c00886c100a64782008c001004e1d640528165004602540df800f001606ac490869f00260aba004c001037e13dc2cd800b002200240d5869f0d7e125c29684cf012a1e243ac8763004d004e159806701420312008c6c1001100369f58512801700fc01e4005800a060a003c4e90b36125c352852d099e45e43c683e301390016000803d0366032c04840038e360ebc6d182d1081500060548003001e000c8d4803d001604b400e8001002604840128011001a01c40b081e7000e1b44373806d000a36dc27c828716bd004e005801d00020474008c003025a01e40144003806a002c00e80010022000c090823c8007000400e80a32352000c009869710fe00bc00a86fb009a0b4200ac0030146004c017801f10fe1a4c34b81bb002216bc8d4803d0d9a1aec67384b70055004e0018001003a46a437b86fd111e1afc16840038002002c00e80110006010401a91a900261bdc37e805d05a21afc9e180fb07560382009c00b003a000400880030572004401a800b2352007400084a30026323c429928d12a61b3400a83ab003e01548ac40159efa006473d8f85037a00ea008d1a900020b1c008817302ee03d40e3801312a61b3427c84f1029a074a008c03500160074000801102420472008c0110036028c0184011808a0b1400080a32352007405380430022011c00a81da808f00d41d580188087010c0ad40458086056c0f94043808613e4051801b006203540008035024237c2021c0010146006c01882c7058a46a40e681a509de03546f88043049e07ac6e14043858e46a415e818f000200f47038df104a6380c36682b48063017c01880c480370b1c15e80010016028c2d791a9093229a440280a70036063c6c280bf0d82011c2cc870d0aed006e2d7800b0002126453488050a2a010483b85bb014646a401e84f90632361472d81370d9a006a020c0010b5e002c83b91a9007a053411088fd0d9a09da018c3192329007605491a9008616bc01880010016106c14a84c911fe126c00e820902590076112807700a2007402082d10e7e02e2021c0310d361b8c47f80568063011400085af009e00c436f80a90016132424d842700a100c602791a9007a000401886f900b21ad40548043081d00c602791a9007a00040c480570d36028c024889f006202d41344059a35200f400086f90152223c207404fa35200f4371800f0dda256402780a8808b02a42d7805923520004005805b0dbe1b4c264849b084e0b4402280f10e7225d41ed401d8dbe03d432f801d0089016e8d48427002501668d4803d00021b8c376895901520094415405781e61a6a000c0010151005600a80e680ab03e407340418082039a028c3830205013e1c180c2809b06e4073404b8596039a024c38304bd010e1c18916806f211c07340339a86039a017c38311ad00ae31c80e6804f108c0734023883a039a00fc14301cd005e05980af0355000600f80a7014600dc25f84b1097a000448b88c5114617c4652897907ca208c19c4001897e007c10c8023000200dc07a801704da0154213807501ba063447889550c0206f4015802728360144132401f807e050c017801f002e4c7c0a1802f007a12fc01b8033199a0b440604033807a12fc01b82d101d1007e2a2801e805f00f40008037097e03d400b802f081e1b649758264805f005c01b84bf0146000401780330ed20fcc07a8043008e1d143b483f30ed607ac10083550c820ad2023c36f00be0212021c5850b16028c460808503b100ce09391e0805f050c01b84bf194a25e46668769007e00ca000c0a7006e12fc07a80171086000401083b3005d00de0078016806b2494017c03f00b5005e00b86e923521bc401e80f7002e46a401e800b009e1bbc37886e9026a397c0008063049a00bc01a803708be3464076403798f603b201acd1d01d900be7a9838b1ad5005e00b802f008e005e02a8093002d00be0588e11005e000404380370976091412980351ea100de25d802f010e08bc01ad1a9009e00f422f840f0dd601d2017c4bf01ea028c00b826500f21d12015c0231dc6091c76d401f8a96333200bc03500a900560a48e0f0c5d004637e806100250026007804900e6007c0158017005e00dc0d680430012004403d8014808706f405c827e802b00240158011003e06f400b85eb00e600bc01b81ad008619140d786470bde00542aa404380e6145c2888897009900de00480370bde004401f801d0df500de00486f70022192404484c50879005e00b802b00121bdc13082ae802f002401586f70d36004488e86fb00e600bc0ba801706e60b42015c01f037a00240088073005e00ac01e804901524a3c88e843d0a22010c02581750a26015c02c854d00d600dc586822b0dbe02aa02cc511007a06f40c085bd18c2008405c834705a233a202bc7e90e161c1405c8410809702f4063803d00e600bc63186310dbe03d4055822b009600742aa404b98c6154c0458058808701240048011015210f4056402ba35200ac0048011015a012421e402b803e06f4004801106e2031c02485c90986169488e401f803e0abc004802b04c21bda015c0a9272a0414004801101ae02d4054800900222974039939501ae031c00f92630e0a) (ReplayFast.packedGroup 3 0x5f4041400380021e14002803f149e0db451d83af0b4646b400180e303d2382c1e180830aae007c0258105103d001e0008a511476294c0d88a08800b00fc0028165013a00040e4817d0002004c439887b10e2195c0df800b029e15640c281ef0a023f24210800702ce299c0104007800201bc008801310de43b40df84f7001202ec0e4803f0016044c00681ab0192005c00383bb09a60254221869f1666145c38b8c85014200b401c400d8b76034c0688221013202b48b88809001900460008010802700040df84f70392002c65f817d029d002600081650012004604e81bf09ee166c00581850ac2171443887f5095a)) (q (ReplayFast.packedGroup 2 0x3c01182c7006e0042001c00502c60004002803f0016000c529877f075e0034007846711c21d9406f80e5059200463938f86801b000401f81bb13ce00340be8726801b000400282c3007e28ec005800314a61dfc2d183af149e0db47ee8f8706fa00cc06f9061077e20c2001c001007e002c001877e8013) (q (ReplayFast.packedGroup 1 0x14000871126b2058c01f8a490e3e2942000c001007e00140018163149e282451d81bb00161dfc00383af071a00344f382c3078a20cc2ae8008801b) (ReplayFast.packedGroup 0 0x4174010800502d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33212 : (runProg 6 (evenMask 217) (s33212,get4 s33212 0) p33212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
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
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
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
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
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
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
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
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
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
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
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
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h76 h78 h90 h94 h95 h120 h124 h126
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s33212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,(R Z7778 u94 94),(R u1 Z3 1)⟩,⟨Z1029,(R Z5246 u90 90),Z1029,Z1029⟩,⟨(R u16 Z1641 16),(R Z5766 u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2523 49),Z7156,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u76 Z182 76),Z3774,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1158,Z5339,Z1158,Z1158⟩,⟨Z1880,(R Z6134 u94 94),Z1880,Z1880⟩,⟨Z2734,Z7428,Z2734,Z2734⟩⟩,⟨⟨(R u78 Z492 78),Z4278,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1306,Z5463,Z1306,Z1306⟩,⟨Z2080,(R Z6588 u94 94),Z2080,Z2080⟩,⟨(R u49 Z2902 49),(R Z7536 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z904,Z4630,Z904,Z904⟩,⟨(R (R Z1461 u90 90) u124 124),(R Z5612 u90 90),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨(R u109 Z2316 109),Z6837,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3182,(R Z7655 u94 94),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7794 u94 94),(R u65 Z27 65)⟩,⟨Z1064,Z5269,Z1064,Z1064⟩,⟨Z1731,(R Z5788 u126 126),Z1731,Z1731⟩,⟨(R u113 Z2555 113),(R Z7206 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z3823,(R u78 (R u70 Z281 70) 78),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1181,Z5375,Z1181,Z1181⟩,⟨Z1939,Z6332,Z1939,Z1939⟩,⟨Z2802,(R (R Z7453 u94 94) u95 95),Z2802,Z2802⟩⟩,⟨⟨(R u76 Z594 76),Z4392,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1323,(R Z5497 u126 126),Z1323,Z1323⟩,⟨Z2200,Z6696,Z2200,Z2200⟩,⟨Z2971,Z7572,Z2971,Z2971⟩⟩,⟨⟨Z960,(R Z4704 u126 126),Z960,Z960⟩,⟨Z1520,(R (R Z5651 u90 90) u124 124),Z1520,Z1520⟩,⟨(R u45 Z2335 45),Z6865,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3270,Z7674,Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,Z7829,(R u65 Z64 65)⟩,⟨Z1095,Z5291,Z1095,Z1095⟩,⟨Z1782,(R (R Z5835 u124 124) u126 126),Z1782,Z1782⟩,⟨(R u113 Z2612 113),(R Z7262 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z346,Z3875,Z346,Z346⟩,⟨(R u8 Z1207 8),Z5398,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1986,(R Z6418 u95 95),Z1986,Z1986⟩,⟨(R u120 Z2823 120),Z7475,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4460 u90 90) u124 124),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1382,Z5541,Z1382,Z1382⟩,⟨(R u107 Z2230 107),Z6786,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3045 107),(R Z7603 u94 94),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z991,Z5207,Z991,Z991⟩,⟨Z1575,(R Z5691 u126 126),Z1575,Z1575⟩,⟨Z2435,(R Z7074 u95 95),Z2435,Z2435⟩,⟨Z3326,(R (R Z7697 u94 94) u95 95),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3716,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u70 Z1131 70),Z5317,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1856,Z5972,Z1856,Z1856⟩,⟨(R u120 Z2673 120),Z7409,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u16 (R u8 Z373 8) 16),Z4208,(R u16 (R u8 Z373 8) 16),(R u16 (R u8 Z373 8) 16)⟩,⟨Z1254,Z5430,Z1254,Z1254⟩,⟨Z2047,Z6480,Z2047,Z2047⟩,⟨(R u120 Z2878 120),Z7501,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z776 u95 95),Z4560,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1414,Z5580,Z1414,Z1414⟩,⟨(R u43 Z2248 43),(R Z6810 u95 95),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u45 Z3117 45),Z7628,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1007,Z5225,Z1007,Z1007⟩,⟨Z1591,(R Z5736 u126 126),Z1591,Z1591⟩,⟨(R u113 Z2507 113),Z7117,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3496,(R Z7746 u95 95),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,(R Z7782 u94 94),(R u1 Z8 1)⟩,⟨Z1033,Z5253,Z1033,Z1033⟩,⟨Z1647,(R Z5771 u124 124),Z1647,Z1647⟩,⟨(R u49 Z2527 49),Z7165,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3797,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1162,(R (R Z5349 u90 90) u124 124),Z1162,Z1162⟩,⟨Z1884,Z6182,Z1884,Z1884⟩,⟨(R Z2755 u56 56),Z7433,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z512,Z4344,Z512,Z512⟩,⟨Z1311,Z5467,Z1311,Z1311⟩,⟨(R u120 Z2089 120),(R Z6596 u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u113 Z2928 113),(R Z7544 u95 95),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z908,Z4652,Z908,Z908⟩,⟨Z1471,(R (R Z5623 u90 90) u126 126),Z1471,Z1471⟩,⟨(R u109 Z2322 109),Z6847,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3232,(R Z7659 u94 94),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3608,(R Z7810 u95 95),(R u65 Z31 65)⟩,⟨Z1070,(R Z5274 u124 124),Z1070,Z1070⟩,⟨Z1756,Z5797,Z1756,Z1756⟩,⟨Z2574,Z7234,Z2574,Z2574⟩⟩,⟨⟨(R u78 (R u70 Z293 70) 78),Z3847,(R u78 (R u70 Z293 70) 78),(R u78 (R u70 Z293 70) 78)⟩,⟨Z1190,(R Z5380 u126 126),Z1190,Z1190⟩,⟨Z1960,Z6346,Z1960,Z1960⟩,⟨(R Z2809 u56 56),(R Z7457 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u76 Z607 76),Z4404,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨Z1327,(R (R Z5506 u124 124) u126 126),Z1327,Z1327⟩,⟨Z2204,Z6733,Z2204,Z2204⟩,⟨(R (R Z2996 u90 90) u124 124),Z7577,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z969,(R (R Z4724 u124 124) u126 126),Z969,Z969⟩,⟨Z1526,Z5662,Z1526,Z1526⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6872,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3277,Z7680,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3658,Z7836,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1100,Z5298,Z1100,Z1100⟩,⟨(R u107 Z1818 107),Z5846,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2626,(R Z7271 u95 95),Z2626,Z2626⟩⟩,⟨⟨(R Z350 u72 72),Z3880,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u8 Z1218 8),(R Z5410 u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1990,Z6434,Z1990,Z1990⟩,⟨Z2839,Z7480,Z2839,Z2839⟩⟩,⟨⟨(R u109 Z660 109),Z4488,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1389,Z5546,Z1389,Z1389⟩,⟨(R u107 Z2235 107),Z6790,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3065,(R Z7610 u95 95),Z3065,Z3065⟩⟩,⟨⟨Z995,Z5211,Z995,Z995⟩,⟨Z1579,(R Z5700 u126 126),Z1579,Z1579⟩,⟨(R Z2483 u80 80),Z7081,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3357,(R Z7708 u95 95),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u70 Z1140 70),(R Z5325 u126 126),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z1862,Z5992,Z1862,Z1862⟩,⟨(R u49 Z2688 49),(R Z7414 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1275,(R Z5434 u90 90),Z1275,Z1275⟩,⟨Z2051,Z6532,Z2051,Z2051⟩,⟨(R u120 Z2882 120),Z7511,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z4570,(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1422,(R Z5587 u90 90),Z1422,Z1422⟩,⟨(R u107 (R u76 Z2272 76) 107),Z6814,(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u109 Z3147 109),Z7632,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z1017,(R Z5232 u124 124),Z1017,Z1017⟩,⟨Z1626,Z5746,Z1626,Z1626⟩,⟨(R u113 Z2511 113),Z7135,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3503,Z7762,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,(R Z7786 u94 94),(R u65 Z19 65)⟩,⟨Z1037,Z5258,Z1037,Z1037⟩,⟨(R (R (R Z1674 u80 80) u94 94) u95 95),(R Z5776 u124 124),(R (R (R Z1674 u80 80) u94 94) u95 95),(R (R (R Z1674 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2531 49),Z7190,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3811,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1166,Z5358,Z1166,Z1166⟩,⟨Z1888,Z6302,Z1888,Z1888⟩,⟨(R Z2760 u56 56),Z7443,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z4352,(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1315,Z5475,Z1315,Z1315⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6600 u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2946,Z7560,Z2946,Z2946⟩⟩,⟨⟨Z932,Z4672,Z932,Z932⟩,⟨Z1509,(R Z5637 u90 90),Z1509,Z1509⟩,⟨(R u109 Z2326 109),(R Z6851 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3260 u95 95),(R Z7665 u95 95),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,(R Z7815 u95 95),(R u1 Z37 1)⟩,⟨Z1077,Z5280,Z1077,Z1077⟩,⟨Z1772,Z5810,Z1772,Z1772⟩,⟨(R u49 Z2578 49),Z7247,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3860,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1197,Z5385,Z1197,Z1197⟩,⟨(R u70 Z1973 70),(R Z6366 u94 94),(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨(R u120 Z2815 120),(R Z7464 u95 95),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R Z4422 u90 90),(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨Z1362,(R Z5511 u90 90),Z1362,Z1362⟩,⟨(R u43 Z2222 43),Z6746,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3005 43),Z7593,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z982,Z5196,Z982,Z982⟩,⟨Z1534,Z5667,Z1534,Z1534⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6877,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u120 Z3299 120),Z7685,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z88,Z3682,Z7845,Z88⟩,⟨Z1108,(R Z5305 u126 126),Z1108,Z1108⟩,⟨(R u107 Z1830 107),(R Z5855 u126 126),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R Z2651 u56 56),Z7292,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u8 Z359 8),Z3884,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u120 Z1231 120),(R Z5417 u126 126),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2018,Z6446,Z2018,Z2018⟩,⟨(R u120 Z2870 120),Z7484,(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4516,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1400,Z5558,Z1400,Z1400⟩,⟨(R u107 Z2239 107),(R Z6797 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3074,Z7614,Z3074,Z3074⟩⟩,⟨⟨Z999,Z5215,Z999,Z999⟩,⟨Z1583,(R Z5707 u126 126),Z1583,Z1583⟩,⟨(R u49 Z2490 49),(R Z7098 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3418,(R (R Z7733 u94 94) u95 95),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z1150,Z5329,Z1150,Z1150⟩,⟨Z1869,Z6008,Z1869,Z1869⟩,⟨(R u113 Z2713 113),Z7419,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4234,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1280,(R Z5442 u90 90),Z1280,Z1280⟩,⟨(R u8 Z2058 8),(R (R Z6572 u94 94) u95 95),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u120 Z2886 120),(R Z7522 u94 94),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4584 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1431,(R Z5593 u90 90),Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z6822,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3163,(R Z7643 u94 94),Z3163,Z3163⟩⟩,⟨⟨Z1021,(R Z5237 u90 90),Z1021,Z1021⟩,⟨Z1630,Z5756,Z1630,Z1630⟩,⟨(R u113 Z2515 113),(R Z7139 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3519,(R (R Z7770 u94 94) u95 95),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R Z7790 u94 94),(R u65 Z23 65)⟩,⟨Z1041,(R Z5265 u124 124),Z1041,Z1041⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5781 u126 126),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2551 113),Z7198,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3818,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1175,Z5368,Z1175,Z1175⟩,⟨(R u109 Z1918 109),(R Z6316 u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2773 120),Z7449,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4364 u126 126),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1319,Z5483,Z1319,Z1319⟩,⟨Z2155,Z6652,Z2155,Z2155⟩,⟨Z2958,Z7568,Z2958,Z2958⟩⟩,⟨⟨Z941,Z4692,Z941,Z941⟩,⟨(R (R Z1515 u94 94) u95 95),(R (R Z5644 u90 90) u124 124),(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u45 Z2330 45),(R Z6855 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3264,Z7669,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7821,(R u1 Z44 1)⟩,⟨Z1090,Z5286,Z1090,Z1090⟩,⟨Z1778,Z5823,Z1778,Z1778⟩,⟨(R u49 Z2591 49),(R Z7258 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z342,Z3866,Z342,Z342⟩,⟨Z1201,Z5392,Z1201,Z1201⟩,⟨Z1981,Z6406,Z1981,Z1981⟩,⟨(R u120 Z2819 120),Z7468,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z618,(R Z4444 u90 90),Z618,Z618⟩,⟨Z1371,Z5526,Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z6780,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3037 107),(R Z7599 u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z986,Z5201,Z986,Z986⟩,⟨(R Z1543 u14 14),Z5675,(R Z1543 u14 14),(R Z1543 u14 14)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7068,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3318,Z7692,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3708,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u70 Z1124 70),(R Z5312 u126 126),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1847,(R Z5867 u124 124),Z1847,Z1847⟩,⟨(R u120 Z2660 120),(R Z7403 u95 95),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u8 Z363 8),Z4196,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u120 Z1240 120),Z5424,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2038,(R Z6464 u95 95),Z2038,Z2038⟩,⟨(R u120 Z2874 120),Z7489,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z750,(R Z4544 u124 124),Z750,Z750⟩,⟨(R Z1409 u95 95),(R Z5570 u126 126),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u43 Z2243 43),Z6803,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3105,Z7622,Z3105,Z3105⟩⟩,⟨⟨Z1003,(R Z5220 u126 126),Z1003,Z1003⟩,⟨Z1587,(R Z5714 u124 124),Z1587,Z1587⟩,⟨(R u49 Z2496 49),(R Z7109 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3489,(R Z7737 u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3763,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1154,Z5333,Z1154,Z1154⟩,⟨Z1875,Z6022,Z1875,Z1875⟩,⟨(R u113 Z2720 113),Z7424,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4248 u126 126),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R Z1301 u90 90),Z5454,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u8 Z2067 8),(R Z6580 u94 94),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u120 Z2890 120),(R Z7532 u94 94),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4596,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1444,(R (R Z5606 u90 90) u126 126),Z1444,Z1444⟩,⟨(R u45 Z2312 45),Z6827,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3176,Z7651,Z3176,Z3176⟩⟩,⟨⟨Z1025,(R Z5241 u90 90),Z1025,Z1025⟩,⟨Z1636,Z5761,Z1636,Z1636⟩,⟨(R u113 Z2519 113),(R Z7143 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3540,(R (R Z7774 u94 94) u95 95),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,(R Z7779 u94 94),(R u1 Z4 1)⟩,⟨Z1030,Z5247,Z1030,Z1030⟩,⟨(R u16 Z1642 16),Z5767,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2524 49),Z7159,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u76 Z187 76),Z3793,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1159,(R Z5342 u90 90),Z1159,Z1159⟩,⟨Z1881,(R Z6136 u94 94),Z1881,Z1881⟩,⟨Z2743,Z7429,Z2743,Z2743⟩⟩,⟨⟨(R u78 (R u76 Z496 76) 78),Z4288,(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨Z1308,Z5464,Z1308,Z1308⟩,⟨(R u120 Z2081 120),(R Z6590 u94 94),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2916,(R Z7537 u94 94),Z2916,Z2916⟩⟩,⟨⟨Z905,Z4632,Z905,Z905⟩,⟨Z1466,(R (R Z5614 u90 90) u124 124),Z1466,Z1466⟩,⟨(R u109 Z2317 109),(R Z6839 u94 94),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3184,(R Z7656 u94 94),Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3598,(R Z7795 u94 94),(R u65 Z28 65)⟩,⟨Z1065,Z5270,Z1065,Z1065⟩,⟨Z1742,Z5791,Z1742,Z1742⟩,⟨(R u113 Z2556 113),Z7226,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),Z3825,(R u78 (R u70 Z282 70) 78),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1184,Z5376,Z1184,Z1184⟩,⟨Z1943,Z6334,Z1943,Z1943⟩,⟨Z2806,(R Z7454 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z599 76),Z4396,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1324,(R Z5500 u124 124),Z1324,Z1324⟩,⟨Z2201,Z6698,Z2201,Z2201⟩,⟨(R (R Z2993 u124 124) u126 126),Z7573,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z962,Z4706,Z962,Z962⟩,⟨Z1521,(R (R Z5652 u90 90) u126 126),Z1521,Z1521⟩,⟨(R u45 Z2337 45),Z6869,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3271,Z7676,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3652,Z7831,(R u65 Z65 65)⟩,⟨Z1096,(R Z5295 u124 124),Z1096,Z1096⟩,⟨Z1784,(R Z5837 u126 126),Z1784,Z1784⟩,⟨(R u113 Z2614 113),(R Z7263 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z347 u72 72),Z3876,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u8 Z1209 8),Z5402,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u70 Z1987 70),Z6422,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨Z2828,Z7477,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z4462 u90 90) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1383,Z5542,Z1383,Z1383⟩,⟨(R u107 Z2232 107),Z6787,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3047 u124 124),(R Z7604 u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z992,Z5208,Z992,Z992⟩,⟨Z1576,Z5693,Z1576,Z1576⟩,⟨(R u16 Z2455 16),Z7076,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3328,(R Z7701 u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3718,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u70 Z1133 70),Z5321,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1857,Z5976,Z1857,Z1857⟩,⟨(R Z2678 u124 124),Z7410,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z406,Z4212,Z406,Z406⟩,⟨Z1255,(R Z5431 u90 90),Z1255,Z1255⟩,⟨Z2048,Z6486,Z2048,Z2048⟩,⟨(R u120 Z2879 120),(R Z7503 u94 94),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z4562,(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨Z1415,(R (R Z5584 u124 124) u126 126),Z1415,Z1415⟩,⟨(R u43 Z2250 43),Z6811,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3121 45),Z7629,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1008,Z5226,Z1008,Z1008⟩,⟨Z1592,Z5738,Z1592,Z1592⟩,⟨(R u113 Z2508 113),Z7118,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3498,Z7753,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,(R Z7783 u94 94),(R u1 Z9 1)⟩,⟨Z1034,(R Z5255 u124 124),Z1034,Z1034⟩,⟨Z1669,(R Z5772 u126 126),Z1669,Z1669⟩,⟨(R u49 Z2528 49),Z7168,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3799,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1163,(R (R Z5350 u90 90) u126 126),Z1163,Z1163⟩,⟨Z1885,Z6296,Z1885,Z1885⟩,⟨(R Z2756 u56 56),Z7434,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u43 Z531 43),Z4346,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1312,Z5468,Z1312,Z1312⟩,⟨(R u120 Z2092 120),(R Z6597 u94 94),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2934 113),Z7551,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z922,Z4656,Z922,Z922⟩,⟨Z1477,(R Z5627 u90 90),Z1477,Z1477⟩,⟨(R u109 Z2323 109),(R (R Z6848 u94 94) u95 95),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3234,(R Z7660 u95 95),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3610,(R Z7811 u95 95),(R u65 Z32 65)⟩,⟨Z1071,(R Z5275 u126 126),Z1071,Z1071⟩,⟨Z1768,Z5802,Z1768,Z1768⟩,⟨Z2575,Z7238,Z2575,Z2575⟩⟩,⟨⟨(R (R u70 Z296 70) u72 72),Z3854,(R (R u70 Z296 70) u72 72),(R (R u70 Z296 70) u72 72)⟩,⟨Z1193,Z5381,Z1193,Z1193⟩,⟨(R Z1965 u6 6),Z6348,(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R Z2810 u56 56),(R Z7458 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u76 Z611 76),(R Z4412 u124 124),(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1333,(R Z5507 u124 124),Z1333,Z1333⟩,⟨(R u43 Z2212 43),Z6736,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2997 u90 90) u126 126),(R Z7579 u94 94),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z979,Z5193,Z979,Z979⟩,⟨Z1528,Z5663,Z1528,Z1528⟩,⟨(R u109 Z2360 109),Z6873,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3280,Z7681,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3672,Z7839,(R u65 Z69 65)⟩,⟨Z1102,(R Z5300 u124 124),Z1102,Z1102⟩,⟨(R u107 Z1819 107),(R (R Z5850 u124 124) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2628,Z7276,Z2628,Z2628⟩⟩,⟨⟨(R Z351 u72 72),Z3881,(R Z351 u72 72),(R Z351 u72 72)⟩,⟨(R Z1223 u56 56),Z5411,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1996,Z6436,Z1996,Z1996⟩,⟨(R u120 Z2867 120),Z7481,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u109 Z663 109),Z4494,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1390,(R Z5548 u124 124),Z1390,Z1390⟩,⟨(R u107 Z2236 107),Z6791,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3067,(R Z7611 u95 95),Z3067,Z3067⟩⟩,⟨⟨Z996,Z5212,Z996,Z996⟩,⟨Z1580,Z5701,Z1580,Z1580⟩,⟨(R Z2484 u80 80),(R Z7086 u94 94),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3359,Z7725,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1143 u94 94),Z5326,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1863,(R Z5994 u94 94),Z1863,Z1863⟩,⟨(R u49 Z2694 49),(R Z7415 u95 95),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z437 65),Z4224,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1276,(R Z5438 u90 90),Z1276,Z1276⟩,⟨(R u8 Z2053 8),Z6552,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2883 120),Z7512,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4572,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1424,(R Z5588 u90 90),Z1424,Z1424⟩,⟨(R u107 Z2273 107),Z6817,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3150 109),Z7633,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨Z1018,(R Z5233 u126 126),Z1018,Z1018⟩,⟨Z1627,(R (R Z5750 u124 124) u126 126),Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z7136,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3505,Z7764,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7787 u94 94),(R u65 Z20 65)⟩,⟨Z1038,Z5260,Z1038,Z1038⟩,⟨(R (R (R Z1675 u80 80) u94 94) u95 95),(R Z5777 u126 126),(R (R (R Z1675 u80 80) u94 94) u95 95),(R (R (R Z1675 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2532 49),Z7191,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3813,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1167,(R Z5360 u124 124),Z1167,Z1167⟩,⟨Z1889,Z6304,Z1889,Z1889⟩,⟨(R u120 Z2763 120),(R Z7444 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R Z4358 u124 124),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1316,(R Z5478 u124 124),Z1316,Z1316⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6622 u95 95),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2947,Z7562,Z2947,Z2947⟩⟩,⟨⟨(R Z933 u90 90),Z4676,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1510,(R Z5638 u90 90),Z1510,Z1510⟩,⟨(R u109 Z2327 109),(R Z6852 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3261 u95 95),(R Z7666 u95 95),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7816 u95 95),(R u1 Z38 1)⟩,⟨Z1082,(R Z5282 u124 124),Z1082,Z1082⟩,⟨Z1773,(R (R Z5814 u124 124) u126 126),Z1773,Z1773⟩,⟨(R u49 Z2579 49),(R Z7248 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u8 Z310 8),Z3861,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R Z1198 u95 95),(R Z5388 u126 126),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z1975,(R Z6368 u94 94),Z1975,Z1975⟩,⟨(R u120 Z2816 120),(R Z7465 u95 95),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u76 Z615 76),(R Z4426 u90 90),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨Z1365,(R Z5515 u90 90),Z1365,Z1365⟩,⟨(R u43 Z2223 43),Z6747,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),Z7596,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z983,Z5197,Z983,Z983⟩,⟨Z1537,(R Z5669 u124 124),Z1537,Z1537⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6879,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3300,Z7686,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3684,Z7847,(R u1 Z89 1)⟩,⟨Z1110,Z5306,Z1110,Z1110⟩,⟨Z1833,Z5856,Z1833,Z1833⟩,⟨Z2652,Z7398,Z2652,Z2652⟩⟩,⟨⟨(R u8 Z360 8),Z3885,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1232,(R Z5418 u90 90),Z1232,Z1232⟩,⟨Z2020,Z6456,Z2020,Z2020⟩,⟨(R u120 Z2871 120),Z7485,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4528,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1401,Z5561,Z1401,Z1401⟩,⟨(R u107 Z2240 107),Z6800,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3075,Z7617,Z3075,Z3075⟩⟩,⟨⟨Z1000,Z5216,Z1000,Z1000⟩,⟨Z1584,Z5708,Z1584,Z1584⟩,⟨(R u49 Z2491 49),(R Z7099 u95 95),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,(R Z7734 u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3760,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1151,Z5330,Z1151,Z1151⟩,⟨Z1870,Z6010,Z1870,Z1870⟩,⟨(R u113 Z2714 113),Z7420,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z455,Z4236,Z455,Z455⟩,⟨Z1293,Z5443,Z1293,Z1293⟩,⟨Z2060,(R Z6574 u94 94),Z2060,Z2060⟩,⟨(R u120 Z2887 120),Z7527,(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4586,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1434 u12 12),(R (R Z5596 u90 90) u126 126),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2301 45),Z6823,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3169,(R Z7644 u95 95),Z3169,Z3169⟩⟩,⟨⟨Z1022,(R Z5238 u90 90),Z1022,Z1022⟩,⟨(R u16 Z1631 16),(R Z5758 u124 124),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2516 113),(R Z7140 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3521,(R (R Z7771 u94 94) u95 95),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3585,(R Z7791 u94 94),(R u65 Z24 65)⟩,⟨Z1042,(R Z5266 u126 126),Z1042,Z1042⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5782,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2552 113),Z7200,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3820,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1177,Z5372,Z1177,Z1177⟩,⟨(R u109 Z1924 109),(R Z6320 u95 95),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2776 120),Z7450,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4370 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1320,(R Z5486 u126 126),Z1320,Z1320⟩,⟨Z2175,Z6682,Z2175,Z2175⟩,⟨Z2959,(R Z7569 u94 94),Z2959,Z2959⟩⟩,⟨⟨Z957,(R Z4698 u124 124),Z957,Z957⟩,⟨(R (R Z1516 u94 94) u95 95),(R (R Z5645 u90 90) u126 126),(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u45 Z2331 45),(R Z6857 u95 95),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3265,Z7671,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7822,(R u1 Z45 1)⟩,⟨Z1091,Z5287,Z1091,Z1091⟩,⟨Z1779,(R Z5829 u124 124),Z1779,Z1779⟩,⟨(R u113 Z2603 113),(R Z7259 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨Z1203,(R Z5394 u124 124),Z1203,Z1203⟩,⟨(R u70 Z1982 70),Z6410,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u120 Z2820 120),Z7469,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4448 u90 90),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1377,Z5527,Z1377,Z1377⟩,⟨(R u107 Z2227 107),Z6781,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3041 107),(R Z7600 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z988,Z5203,Z988,Z988⟩,⟨(R Z1544 u14 14),Z5682,(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7069,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3320,Z7694,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3710,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1125,(R Z5314 u90 90),Z1125,Z1125⟩,⟨Z1849,(R Z5868 u126 126),Z1849,Z1849⟩,⟨(R u120 Z2661 120),Z7406,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u16 (R u8 Z370 8) 16),Z4200,(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨(R u120 Z1242 120),Z5426,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2043,Z6472,Z2043,Z2043⟩,⟨(R u120 Z2875 120),(R Z7492 u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩⟩,⟨⟨(R (R Z773 u80 80) u95 95),(R Z4546 u126 126),(R (R Z773 u80 80) u95 95),(R (R Z773 u80 80) u95 95)⟩,⟨(R Z1411 u95 95),(R Z5575 u126 126),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u43 Z2244 43),Z6805,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u45 Z3108 45),Z7623,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1004,Z5221,Z1004,Z1004⟩,⟨Z1588,(R Z5715 u126 126),Z1588,Z1588⟩,⟨(R u49 Z2499 49),(R Z7110 u95 95),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3491,(R Z7738 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3765,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1155,Z5335,Z1155,Z1155⟩,⟨Z1876,Z6028,Z1876,Z1876⟩,⟨(R u113 Z2725 113),(R Z7425 u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z484 u14 14),Z4252,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R Z1302 u90 90),Z5455,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,(R Z6582 u94 94),Z2076,Z2076⟩,⟨(R u120 Z2891 120),(R Z7533 u94 94),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z883,Z4604,Z883,Z883⟩,⟨(R u76 Z1445 76),(R Z5608 u90 90),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2313 109),Z6828,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3179,(R (R Z7652 u94 94) u95 95),Z3179,Z3179⟩⟩,⟨⟨Z1026,(R Z5242 u90 90),Z1026,Z1026⟩,⟨(R u16 Z1637 16),Z5762,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2520 113),(R Z7144 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3545,(R (R Z7775 u94 94) u95 95),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,(R Z7780 u94 94),(R u1 Z5 1)⟩,⟨Z1031,Z5248,Z1031,Z1031⟩,⟨Z1643,Z5768,Z1643,Z1643⟩,⟨(R u49 Z2525 49),Z7161,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z190 u72 72),Z3794,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1160,(R Z5346 u90 90),Z1160,Z1160⟩,⟨Z1882,Z6146,Z1882,Z1882⟩,⟨Z2744,Z7430,Z2744,Z2744⟩⟩,⟨⟨(R u78 (R u76 Z498 76) 78),Z4294,(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨Z1309,Z5465,Z1309,Z1309⟩,⟨(R u120 Z2083 120),(R Z6592 u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u113 Z2921 113),(R Z7538 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z906,(R Z4644 u126 126),Z906,Z906⟩,⟨Z1467,(R (R Z5615 u90 90) u126 126),Z1467,Z1467⟩,⟨(R u109 Z2320 109),Z6842,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3211,(R Z7657 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3599,(R Z7796 u94 94),(R u65 Z29 65)⟩,⟨Z1067,Z5271,Z1067,Z1067⟩,⟨Z1754,(R Z5793 u124 124),Z1754,Z1754⟩,⟨(R u113 Z2557 113),(R Z7229 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z3830,(R u78 (R u70 Z290 70) 78),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1186,Z5377,Z1186,Z1186⟩,⟨Z1949,Z6336,Z1949,Z1949⟩,⟨Z2807,(R Z7455 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u76 Z605 76),Z4400,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1325,(R Z5501 u126 126),Z1325,Z1325⟩,⟨Z2202,Z6700,Z2202,Z2202⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7574,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z967,Z4708,Z967,Z967⟩,⟨Z1523,Z5653,Z1523,Z1523⟩,⟨(R u109 Z2356 109),Z6870,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3274,Z7677,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3653,Z7832,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1097,(R Z5296 u126 126),Z1097,Z1097⟩,⟨(R u43 Z1789 43),(R Z5844 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2616 113),(R Z7264 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3878,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u8 Z1213 8),Z5403,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u70 Z1988 70),Z6426,(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2831,Z7478,Z2831,Z2831⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4464 u90 90) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1385,Z5544,Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z6788,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3054,(R Z7606 u95 95),Z3054,Z3054⟩⟩,⟨⟨Z993,(R Z5209 u90 90),Z993,Z993⟩,⟨Z1577,(R Z5696 u126 126),Z1577,Z1577⟩,⟨Z2456,Z7078,Z2456,Z2456⟩,⟨Z3337,(R Z7703 u94 94),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3719,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1134,Z5322,Z1134,Z1134⟩,⟨Z1858,Z5978,Z1858,Z1858⟩,⟨Z2681,Z7411,Z2681,Z2681⟩⟩,⟨⟨(R u1 Z408 1),Z4214,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1258,(R Z5432 u90 90),Z1258,Z1258⟩,⟨Z2049,Z6490,Z2049,Z2049⟩,⟨(R u120 Z2880 120),Z7507,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z4564,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1417,(R Z5585 u124 124),Z1417,Z1417⟩,⟨(R u107 Z2269 107),Z6812,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3143 109),Z7630,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1009,Z5227,Z1009,Z1009⟩,⟨Z1593,(R Z5744 u124 124),Z1593,Z1593⟩,⟨(R u113 Z2509 113),(R Z7128 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3500,Z7755,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3574,(R Z7784 u94 94),(R u1 Z11 1)⟩,⟨Z1035,(R Z5256 u126 126),Z1035,Z1035⟩,⟨(R (R (R Z1672 u80 80) u94 94) u95 95),Z5773,(R (R (R Z1672 u80 80) u94 94) u95 95),(R (R (R Z1672 u80 80) u94 94) u95 95)⟩,⟨(R u49 Z2529 49),Z7169,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3800,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1164,Z5353,Z1164,Z1164⟩,⟨Z1886,Z6298,Z1886,Z1886⟩,⟨(R Z2757 u56 56),(R Z7435 u94 94),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z4348,(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1313,(R Z5471 u126 126),Z1313,Z1313⟩,⟨(R Z2097 u72 72),(R Z6598 u94 94),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u113 Z2937 113),Z7558,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4664 u124 124),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1489,(R (R Z5629 u90 90) u124 124),Z1489,Z1489⟩,⟨(R u109 Z2324 109),(R Z6849 u94 94),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3236,(R Z7661 u95 95),Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,(R Z7813 u95 95),(R u65 Z34 65)⟩,⟨Z1072,Z5276,Z1072,Z1072⟩,⟨Z1769,(R Z5808 u124 124),Z1769,Z1769⟩,⟨(R u49 Z2576 49),(R Z7239 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u8 Z307 8),Z3858,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R Z1195 u95 95),Z5382,(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨(R Z1967 u6 6),Z6350,(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R Z2811 u56 56),(R Z7459 u94 94),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R Z4416 u126 126),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1360,(R Z5508 u126 126),Z1360,Z1360⟩,⟨(R u43 Z2213 43),(R Z6739 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),Z7584,(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z980,Z5194,Z980,Z980⟩,⟨Z1530,Z5665,Z1530,Z1530⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6874,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3283,Z7683,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,Z7842,(R u65 Z70 65)⟩,⟨Z1104,(R Z5301 u126 126),Z1104,Z1104⟩,⟨(R u107 Z1827 107),(R Z5852 u126 126),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,Z7282,Z2648,Z2648⟩⟩,⟨⟨Z352,Z3882,Z352,Z352⟩,⟨Z1228,(R (R Z5415 u124 124) u126 126),Z1228,Z1228⟩,⟨Z2006,Z6438,Z2006,Z2006⟩,⟨(R u120 Z2868 120),Z7482,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u109 Z664 109),Z4496,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1394,(R Z5549 u126 126),Z1394,Z1394⟩,⟨(R u107 Z2237 107),Z6792,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3070,Z7612,Z3070,Z3070⟩⟩,⟨⟨Z997,Z5213,Z997,Z997⟩,⟨Z1581,(R (R Z5705 u124 124) u126 126),Z1581,Z1581⟩,⟨(R Z2485 u80 80),(R Z7087 u95 95),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3413,Z7726,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3756,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R Z5327 u90 90),Z1148,Z1148⟩,⟨Z1864,(R Z5996 u94 94),Z1864,Z1864⟩,⟨(R u113 Z2708 113),Z7417,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4228,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1278,(R (R Z5440 u90 90) u124 124),Z1278,Z1278⟩,⟨Z2054,Z6562,Z2054,Z2054⟩,⟨(R u120 Z2884 120),(R Z7513 u94 94),(R u120 Z2884 120),(R u120 Z2884 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4580 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1426,(R Z5591 u90 90),Z1426,Z1426⟩,⟨(R u107 (R u76 Z2275 76) 107),Z6819,(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨(R u109 Z3151 109),(R Z7634 u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨Z1019,(R Z5235 u90 90),Z1019,Z1019⟩,⟨(R u16 Z1628 16),Z5754,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2513 113),(R (R Z7137 u94 94) u95 95),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3506,Z7768,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7788 u94 94),(R u65 Z21 65)⟩,⟨Z1039,Z5261,Z1039,Z1039⟩,⟨(R (R Z1676 u80 80) u95 95),Z5778,(R (R Z1676 u80 80) u95 95),(R (R Z1676 u80 80) u95 95)⟩,⟨(R u113 Z2549 113),Z7192,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3816,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1168,Z5362,Z1168,Z1168⟩,⟨Z1890,Z6312,Z1890,Z1890⟩,⟨(R u120 Z2764 120),Z7447,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4360 u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1317,(R Z5479 u126 126),Z1317,Z1317⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6624 u95 95),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2952,Z7563,Z2952,Z2952⟩⟩,⟨⟨(R Z934 u90 90),(R Z4684 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R (R Z1513 u94 94) u95 95),(R (R Z5641 u90 90) u126 126),(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u109 Z2328 109),(R Z6853 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3262 u95 95),Z7667,(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R Z7817 u95 95),(R u1 Z39 1)⟩,⟨Z1083,(R Z5283 u126 126),Z1083,Z1083⟩,⟨Z1774,(R Z5816 u126 126),Z1774,Z1774⟩,⟨(R u49 Z2588 49),Z7255,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z340,Z3862,Z340,Z340⟩,⟨(R Z1199 u95 95),Z5389,(R Z1199 u95 95),(R Z1199 u95 95)⟩,⟨(R u70 Z1976 70),Z6402,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R u120 Z2817 120),(R Z7466 u95 95),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R Z4434 u90 90),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨Z1368,(R Z5516 u90 90),Z1368,Z1368⟩,⟨(R u43 Z2224 43),Z6758,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3011 43),(R (R Z7597 u94 94) u95 95),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z984,Z5198,Z984,Z984⟩,⟨(R Z1540 u14 14),(R Z5670 u126 126),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6880,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u120 Z3310 120),Z7687,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3686,Z7850,(R u1 Z90 1)⟩,⟨Z1113,(R (R Z5310 u124 124) u126 126),Z1113,Z1113⟩,⟨Z1837,(R Z5861 u124 124),Z1837,Z1837⟩,⟨(R Z2653 u56 56),Z7399,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z361 8) 16),Z3886,(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨(R u120 Z1234 120),Z5420,(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2029,(R Z6458 u94 94),Z2029,Z2029⟩,⟨(R u120 Z2872 120),Z7487,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z724,Z4534,Z724,Z724⟩,⟨(R Z1407 u95 95),Z5567,(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨(R u107 Z2241 107),Z6801,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,Z7618,Z3077,Z3077⟩⟩,⟨⟨Z1001,Z5217,Z1001,Z1001⟩,⟨Z1585,Z5711,Z1585,Z1585⟩,⟨(R u49 Z2492 49),Z7103,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3465,(R Z7735 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3761,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1152,Z5331,Z1152,Z1152⟩,⟨Z1873,Z6012,Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z7421,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,(R Z4244 u124 124),Z459,Z459⟩,⟨Z1296,Z5449,Z1296,Z1296⟩,⟨(R u8 Z2062 8),(R Z6576 u94 94),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u120 Z2888 120),Z7530,(R u120 Z2888 120),(R u120 Z2888 120)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4588,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1437 u12 12),(R Z5598 u90 90),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u45 Z2309 45),Z6824,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3171,Z7648,Z3171,Z3171⟩⟩,⟨⟨Z1023,(R Z5239 u90 90),Z1023,Z1023⟩,⟨(R u16 Z1633 16),(R Z5759 u126 126),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2517 113),(R Z7141 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3522,(R (R Z7772 u94 94) u95 95),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7792 u94 94),(R u65 Z25 65)⟩,⟨Z1044,Z5267,Z1044,Z1044⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5786 u124 124) u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2553 113),Z7201,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3821,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1178,Z5373,Z1178,Z1178⟩,⟨(R u109 Z1930 109),Z6328,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2785 u126 126),Z7451,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u107 Z558 107),Z4378,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1321,Z5494,Z1321,Z1321⟩,⟨Z2176,Z6688,Z2176,Z2176⟩,⟨Z2962,(R Z7570 u95 95),Z2962,Z2962⟩⟩,⟨⟨Z958,(R Z4700 u124 124),Z958,Z958⟩,⟨(R Z1517 u94 94),(R Z5646 u90 90),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2332 45),(R Z6861 u95 95),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3267,Z7672,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3635,Z7823,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1093,(R Z5289 u124 124),Z1093,Z1093⟩,⟨Z1780,(R Z5830 u126 126),Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R Z7260 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z344,Z3873,Z344,Z344⟩,⟨(R u8 Z1204 8),(R Z5395 u126 126),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u70 Z1984 70),(R Z6414 u94 94),(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R u120 Z2821 120),Z7473,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z4450 u90 90),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1378,Z5532,Z1378,Z1378⟩,⟨(R u107 Z2228 107),Z6782,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3042 107),(R Z7601 u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z989,(R Z5205 u124 124),Z989,Z989⟩,⟨Z1573,(R Z5685 u126 126),Z1573,Z1573⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7070,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3322,Z7695,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3712,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u70 Z1127 70),Z5315,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1850,(R (R Z5872 u124 124) u126 126),Z1850,Z1850⟩,⟨(R u120 Z2666 120),Z7407,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u16 (R u8 Z371 8) 16),(R Z4204 u90 90),(R u16 (R u8 Z371 8) 16),(R u16 (R u8 Z371 8) 16)⟩,⟨(R u120 Z1245 120),(R Z5428 u124 124),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2044,Z6476,Z2044,Z2044⟩,⟨(R u120 Z2876 120),(R Z7493 u95 95),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R Z774 u80 80) u95 95),Z4554,(R (R Z774 u80 80) u95 95),(R (R Z774 u80 80) u95 95)⟩,⟨(R Z1412 u95 95),(R Z5578 u124 124),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2245 43),Z6806,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u45 Z3111 45),Z7626,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z1005,(R Z5222 u90 90),Z1005,Z1005⟩,⟨Z1589,Z5716,Z1589,Z1589⟩,⟨(R u49 Z2505 49),Z7113,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3493,(R Z7739 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z177,Z3767,Z177,Z177⟩,⟨Z1156,(R Z5337 u124 124),Z1156,Z1156⟩,⟨Z1877,Z6112,Z1877,Z1877⟩,⟨(R u113 Z2726 113),(R Z7426 u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4262 u90 90),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R Z1304 u90 90),Z5459,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,(R Z6584 u94 94),Z2077,Z2077⟩,⟨(R u120 Z2892 120),(R Z7534 u94 94),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z894,Z4620,Z894,Z894⟩,⟨(R u76 Z1447 76),(R Z5609 u90 90),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2314 109),(R Z6830 u94 94),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3180,(R Z7653 u94 94),Z3180,Z3180⟩⟩,⟨⟨Z1027,(R (R Z5244 u90 90) u124 124),Z1027,Z1027⟩,⟨Z1638,Z5763,Z1638,Z1638⟩,⟨(R u113 Z2521 113),(R Z7147 u95 95),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3546,(R Z7776 u94 94),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3559,(R Z7781 u94 94),(R u1 Z7 1)⟩,⟨Z1032,Z5250,Z1032,Z1032⟩,⟨(R u16 Z1645 16),Z5769,(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u49 Z2526 49),Z7162,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z194,Z3795,Z194,Z194⟩,⟨Z1161,(R Z5347 u90 90),Z1161,Z1161⟩,⟨Z1883,Z6156,Z1883,Z1883⟩,⟨Z2754,Z7432,Z2754,Z2754⟩⟩,⟨⟨(R u78 Z503 78),(R Z4308 u126 126),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1310,Z5466,Z1310,Z1310⟩,⟨(R u120 Z2087 120),(R Z6594 u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u113 Z2924 113),(R Z7542 u95 95),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z907,Z4648,Z907,Z907⟩,⟨Z1468,(R Z5616 u90 90),Z1468,Z1468⟩,⟨(R u109 Z2321 109),Z6844,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3220,(R Z7658 u94 94),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3601,(R Z7806 u95 95),(R u65 Z30 65)⟩,⟨Z1068,Z5272,Z1068,Z1068⟩,⟨Z1755,(R Z5794 u126 126),Z1755,Z1755⟩,⟨(R u113 Z2558 113),(R Z7230 u95 95),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3835,(R u78 (R u70 Z291 70) 78),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1187,(R Z5379 u124 124),Z1187,Z1187⟩,⟨Z1955,Z6342,Z1955,Z1955⟩,⟨(R Z2808 u56 56),(R Z7456 u94 94),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u76 Z606 76),Z4402,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1326,Z5502,Z1326,Z1326⟩,⟨Z2203,Z6712,Z2203,Z2203⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),Z7576,(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z968,(R (R Z4722 u124 124) u126 126),Z968,Z968⟩,⟨Z1524,Z5658,Z1524,Z1524⟩,⟨(R u109 Z2357 109),Z6871,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3276,Z7678,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3656,Z7833,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1099,Z5297,Z1099,Z1099⟩,⟨(R u107 Z1815 107),(R Z5845 u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2617 113),(R Z7270 u95 95),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u72 72),Z3879,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R u8 Z1215 8),(R Z5409 u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u70 Z1989 70),Z6430,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2833,Z7479,Z2833,Z2833⟩⟩,⟨⟨(R u109 Z659 109),Z4470,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1388,Z5545,Z1388,Z1388⟩,⟨(R u107 Z2234 107),Z6789,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3063,(R Z7608 u95 95),Z3063,Z3063⟩⟩,⟨⟨Z994,Z5210,Z994,Z994⟩,⟨Z1578,(R Z5699 u124 124),Z1578,Z1578⟩,⟨Z2482,Z7080,Z2482,Z2482⟩,⟨Z3351,(R Z7704 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3733,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u70 Z1137 70),(R Z5324 u124 124),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z1859,Z5984,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z7413,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1267,(R Z5433 u90 90),Z1267,Z1267⟩,⟨Z2050,Z6492,Z2050,Z2050⟩,⟨(R u120 Z2881 120),Z7510,(R u120 Z2881 120),(R u120 Z2881 120)⟩⟩,⟨⟨(R u16 Z787 16),Z4568,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1420,(R Z5586 u126 126),Z1420,Z1420⟩,⟨(R u107 Z2270 107),Z6813,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3145 109),Z7631,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1016,Z5230,Z1016,Z1016⟩,⟨Z1625,(R Z5745 u126 126),Z1625,Z1625⟩,⟨(R u113 Z2510 113),(R Z7129 u95 95),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3501,Z7758,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3575,(R Z7785 u94 94),(R u1 Z16 1)⟩,⟨Z1036,Z5257,Z1036,Z1036⟩,⟨(R (R Z1673 u94 94) u95 95),Z5774,(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u49 Z2530 49),Z7172,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3810,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1165,Z5356,Z1165,Z1165⟩,⟨Z1887,Z6300,Z1887,Z1887⟩,⟨Z2759,Z7442,Z2759,Z2759⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z4350,(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1314,Z5473,Z1314,Z1314⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6599 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2942,Z7559,Z2942,Z2942⟩⟩,⟨⟨(R Z931 u90 90),(R Z4668 u126 126),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1490,(R Z5631 u90 90),Z1490,Z1490⟩,⟨(R u109 Z2325 109),(R Z6850 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R Z7663 u95 95),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z35,Z3614,(R Z7814 u95 95),Z35⟩,⟨Z1076,Z5279,Z1076,Z1076⟩,⟨Z1771,(R Z5809 u126 126),Z1771,Z1771⟩,⟨(R u49 Z2577 49),Z7246,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u8 Z308 8),Z3859,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1196 u95 95),Z5383,(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨(R Z1969 u6 6),Z6356,(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨(R Z2812 u56 56),(R Z7460 u94 94),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4420,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1361,(R Z5509 u90 90),Z1361,Z1361⟩,⟨(R u43 Z2214 43),Z6742,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2999,(R Z7588 u94 94),Z2999,Z2999⟩⟩,⟨⟨Z981,(R Z5195 u90 90),Z981,Z981⟩,⟨Z1532,Z5666,Z1532,Z1532⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6875,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u120 Z3298 120),Z7684,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3680,Z7844,(R u65 Z71 65)⟩,⟨Z1106,(R Z5304 u124 124),Z1106,Z1106⟩,⟨(R u107 Z1828 107),(R Z5854 u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2650 u56 56),Z7288,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z3883,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1229,(R Z5416 u124 124),Z1229,Z1229⟩,⟨Z2017,Z6442,Z2017,Z2017⟩,⟨(R u120 Z2869 120),Z7483,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4514,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1395,Z5550,Z1395,Z1395⟩,⟨(R u107 Z2238 107),Z6794,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3073,Z7613,Z3073,Z3073⟩⟩,⟨⟨Z998,Z5214,Z998,Z998⟩,⟨Z1582,(R Z5706 u124 124),Z1582,Z1582⟩,⟨(R Z2486 u80 80),Z7093,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3417,Z7732,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3758,Z139,Z139⟩,⟨Z1149,Z5328,Z1149,Z1149⟩,⟨Z1866,Z6006,Z1866,Z1866⟩,⟨(R u113 Z2712 113),Z7418,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4232,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1279,(R (R Z5441 u90 90) u126 126),Z1279,Z1279⟩,⟨(R u8 Z2056 8),(R (R Z6570 u94 94) u95 95),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u120 Z2885 120),Z7520,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4582 u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1428,(R Z5592 u90 90),Z1428,Z1428⟩,⟨(R u107 (R u76 Z2277 76) 107),(R Z6820 u94 94),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R Z3153 u126 126),Z7641,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z1020,(R Z5236 u90 90),Z1020,Z1020⟩,⟨Z1629,Z5755,Z1629,Z1629⟩,⟨(R u113 Z2514 113),(R Z7138 u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3517,(R (R Z7769 u94 94) u95 95),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R Z7789 u94 94),(R u65 Z22 65)⟩,⟨Z1040,Z5263,Z1040,Z1040⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z5780 u124 124),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨(R u113 Z2550 113),(R Z7193 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3817,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1173,Z5363,Z1173,Z1173⟩,⟨(R u45 Z1892 45),(R Z6314 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2772 120),Z7448,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4362 u126 126),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1318,Z5480,Z1318,Z1318⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6646,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2956,Z7566,Z2956,Z2956⟩⟩,⟨⟨Z936,(R Z4688 u126 126),Z936,Z936⟩,⟨(R (R Z1514 u94 94) u95 95),(R Z5642 u90 90),(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨Z2329,(R Z6854 u94 94),Z2329,Z2329⟩,⟨(R Z3263 u95 95),Z7668,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3620,Z7819,(R u1 Z43 1)⟩,⟨Z1089,Z5284,Z1089,Z1089⟩,⟨Z1775,Z5818,Z1775,Z1775⟩,⟨(R u49 Z2590 49),(R (R Z7257 u94 94) u95 95),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z341,Z3863,Z341,Z341⟩,⟨(R Z1200 u95 95),Z5390,(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨(R u70 Z1979 70),Z6404,(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R u120 Z2818 120),(R Z7467 u95 95),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4442 u90 90),(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨Z1369,(R (R Z5519 u90 90) u126 126),Z1369,Z1369⟩,⟨(R u43 Z2225 43),Z6779,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),(R Z7598 u94 94),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z985,Z5199,Z985,Z985⟩,⟨Z1541,Z5671,Z1541,Z1541⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6882,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3313 u124 124) u126 126),(R Z7688 u94 94),(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3707,Z7851,(R u1 Z91 1)⟩,⟨Z1122,(R Z5311 u124 124),Z1122,Z1122⟩,⟨Z1838,(R (R Z5866 u124 124) u126 126),Z1838,Z1838⟩,⟨(R Z2654 u56 56),(R Z7402 u94 94),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R u16 (R u8 Z362 8) 16),Z4194,(R u16 (R u8 Z362 8) 16),(R u16 (R u8 Z362 8) 16)⟩,⟨(R u120 Z1236 120),Z5423,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2032,(R Z6460 u94 94),Z2032,Z2032⟩,⟨(R u120 Z2873 120),Z7488,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R u16 Z732 16),Z4536,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R Z1408 u95 95),(R Z5569 u124 124),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2242,Z6802,Z2242,Z2242⟩,⟨Z3078,Z7619,Z3078,Z3078⟩⟩,⟨⟨Z1002,(R Z5219 u124 124),Z1002,Z1002⟩,⟨Z1586,Z5712,Z1586,Z1586⟩,⟨(R u49 Z2495 49),Z7105,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3488,(R Z7736 u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3762,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1153,Z5332,Z1153,Z1153⟩,⟨Z1874,Z6014,Z1874,Z1874⟩,⟨(R u113 Z2719 113),Z7422,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4246 u126 126),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1299,Z5453,Z1299,Z1299⟩,⟨(R u8 Z2064 8),(R Z6578 u94 94),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 Z2889 120),(R (R Z7531 u94 94) u95 95),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4592,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1439 u12 12),(R Z5603 u90 90),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u45 Z2311 45),Z6825,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3173,Z7650,Z3173,Z3173⟩⟩,⟨⟨Z1024,(R Z5240 u90 90),Z1024,Z1024⟩,⟨Z1634,Z5760,Z1634,Z1634⟩,⟨(R u113 Z2518 113),(R Z7142 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3525,(R (R Z7773 u94 94) u95 95),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7793 u94 94),(R u65 Z26 65)⟩,⟨Z1063,Z5268,Z1063,Z1063⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5787 u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2554 113),Z7203,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3822,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1180,Z5374,Z1180,Z1180⟩,⟨(R u109 Z1931 109),Z6330,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2787,Z7452,Z2787,Z2787⟩⟩,⟨⟨(R u76 Z593 76),Z4388,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1322,(R Z5496 u124 124),Z1322,Z1322⟩,⟨Z2178,Z6694,Z2178,Z2178⟩,⟨Z2965,Z7571,Z2965,Z2965⟩⟩,⟨⟨Z959,(R Z4702 u126 126),Z959,Z959⟩,⟨(R Z1518 u95 95),(R (R (R Z5650 u90 90) u124 124) u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2334 45),Z6863,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3268,Z7673,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3639,Z7828,(R u65 Z63 65)⟩,⟨Z1094,(R Z5290 u126 126),Z1094,Z1094⟩,⟨Z1781,Z5831,Z1781,Z1781⟩,⟨(R u113 Z2605 113),(R Z7261 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z345,Z3874,Z345,Z345⟩,⟨Z1206,Z5396,Z1206,Z1206⟩,⟨(R u70 Z1985 70),(R Z6416 u94 94),(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2822 120),Z7474,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4452 u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1381,Z5537,Z1381,Z1381⟩,⟨(R u107 Z2229 107),(R Z6784 u94 94),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3044 107),(R Z7602 u94 94),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z990,(R Z5206 u126 126),Z990,Z990⟩,⟨Z1574,Z5688,Z1574,Z1574⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7073 u94 94),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3324,Z7696,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3713,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,Z5316,Z1128,Z1128⟩,⟨Z1853,Z5970,Z1853,Z1853⟩,⟨(R u120 Z2667 120),Z7408,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u8 Z372 8),Z4206,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R Z1248 u72 72),(R Z5429 u126 126),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2046,Z6478,Z2046,Z2046⟩,⟨(R u120 Z2877 120),Z7497,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R (R Z775 u80 80) u95 95),Z4556,(R (R Z775 u80 80) u95 95),(R (R Z775 u80 80) u95 95)⟩,⟨Z1413,(R Z5579 u126 126),Z1413,Z1413⟩,⟨(R u43 Z2247 43),(R Z6809 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3115 45),Z7627,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1006,Z5224,Z1006,Z1006⟩,⟨Z1590,Z5727,Z1590,Z1590⟩,⟨(R u113 Z2506 113),Z7116,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3495,(R Z7740 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3769,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1157,(R Z5338 u126 126),Z1157,Z1157⟩,⟨Z1879,Z6118,Z1879,Z1879⟩,⟨Z2731,Z7427,Z2731,Z2731⟩⟩,⟨⟨(R u78 (R u76 Z486 76) 78),Z4270,(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R Z1305 u90 90),(R Z5461 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u120 Z2078 120),(R Z6586 u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2893,(R Z7535 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z895,Z4624,Z895,Z895⟩,⟨(R u76 Z1456 76),(R Z5611 u90 90),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u109 Z2315 109),Z6833,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3181,(R Z7654 u94 94),Z3181,Z3181⟩⟩,⟨⟨Z1028,(R (R Z5245 u90 90) u126 126),Z1028,Z1028⟩,⟨(R u16 Z1639 16),(R Z5765 u124 124),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2522,(R Z7150 u95 95),Z2522,Z2522⟩,⟨Z3551,(R Z7777 u94 94),Z3551,Z3551⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33212 ok33212)
