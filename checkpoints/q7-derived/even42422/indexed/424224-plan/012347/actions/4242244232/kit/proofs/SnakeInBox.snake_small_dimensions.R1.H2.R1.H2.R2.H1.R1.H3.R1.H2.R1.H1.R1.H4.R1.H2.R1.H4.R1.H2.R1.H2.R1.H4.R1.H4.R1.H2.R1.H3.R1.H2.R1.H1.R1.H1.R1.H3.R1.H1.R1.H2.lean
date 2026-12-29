import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s37264 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 29151793) (lf 12942925920304) (lf 3589)) (node (lf 9998691925764108) (lf 13426107645976) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 15717393957) (lf 7894102402167838) (lf 15717393957) (lf 15717393957)) (node (lf 10892382737) (lf 29972569102) (lf 10892382737) (lf 10892382737))) (node (node (lf 4758337233296296964) (lf 6885977045520137278) (lf 8316453383075878) (lf 4758337233296296964)) (node (lf 5299825684776764422) (lf 14595423774792) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8471737899) (lf 12530343767086) (lf 8471737899) (lf 8471737899)) (node (lf 108183) (lf 29976719408) (lf 108183) (lf 108183))) (node (node (lf 23529856651) (lf 208165) (lf 23529856651) (lf 23529856651)) (node (lf 31590275755) (lf 7050087903559696) (lf 31590275755) (lf 31590275755)) (node (lf 17071673) (lf 8952247060316206) (lf 17071673) (lf 17071673)) (node (lf 130783) (lf 14315161690120) (lf 130783) (lf 130783))) (node (node (lf 11422413333) (lf 216397) (lf 11422413333) (lf 11422413333)) (node (lf 32123999911) (lf 27425544220) (lf 32123999911) (lf 32123999911)) (node (lf 31327621769) (lf 7895481355115584) (lf 31327621769) (lf 31327621769)) (node (lf 62770887) (lf 8384070127462414) (lf 62770887) (lf 62770887)))) (node (node (node (lf 99979) (lf 64349875) (lf 16243071440956) (lf 99979)) (node (lf 25946308249) (lf 13770111881256) (lf 25946308249) (lf 25946308249)) (node (lf 24340417173) (lf 8951420279105566) (lf 24340417173) (lf 24340417173)) (node (lf 28105874065) (lf 29969379348) (lf 28105874065) (lf 28105874065))) (node (node (lf 7048439728771718) (lf 203659) (lf 6626917657633840) (lf 7048439728771718)) (node (lf 7661178405) (lf 58820192) (lf 7661178405) (lf 7661178405)) (node (lf 17205151224986) (lf 47798326) (lf 17205151224986) (lf 17205151224986)) (node (lf 111317) (lf 29981968440) (lf 111317) (lf 111317))) (node (node (lf 10876100105) (lf 203057) (lf 10876100105) (lf 10876100105)) (node (lf 31855040141) (lf 14039194286104) (lf 31855040141) (lf 31855040141)) (node (lf 38467) (lf 7894105623393334) (lf 38467) (lf 38467)) (node (lf 58983) (lf 16236078460936) (lf 58983) (lf 58983))) (node (node (lf 77335) (lf 212315) (lf 77335) (lf 77335)) (node (lf 12866065) (lf 48788508) (lf 12866065) (lf 12866065)) (node (lf 14651005509) (lf 27702369356) (lf 14651005509) (lf 14651005509)) (node (lf 120427) (lf 8388193296097294) (lf 120427) (lf 120427)))) (node (node (node (lf 43324037) (lf 126583) (lf 6626778608066596) (lf 43324037)) (node (lf 22051) (lf 15419382480948) (lf 22051) (lf 22051)) (node (lf 8470687271) (lf 7048854174194728) (lf 8470687271) (lf 8470687271)) (node (lf 109267) (lf 15347303339044) (lf 109267) (lf 109267))) (node (node (lf 3896777221) (lf 200975) (lf 8175717504284722) (lf 3896777221)) (node (lf 14107828777) (lf 21244165136) (lf 14107828777) (lf 14107828777)) (node (lf 25819444404) (lf 55662676) (lf 25819444404) (lf 25819444404)) (node (lf 6237280849675981850) (lf 31733897278) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 23794622089) (lf 210235) (lf 23794622089) (lf 23794622089)) (node (lf 8316454742345868) (lf 23393754136) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 8036082504795268) (lf 8951423500331062) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 100003) (lf 8599298724896776) (lf 100003) (lf 100003))) (node (node (lf 9855475836790792) (lf 205711) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 13217941770384) (lf 6555859302240286) (lf 13217941770384) (lf 13217941770384)) (node (lf 31867640517) (lf 29972566024) (lf 31867640517) (lf 31867640517)) (node (lf 31871310509) (lf 12114506833940) (lf 31871310509) (lf 31871310509)))) (node (node (node (lf 43851399) (lf 33081643224) (lf 16377276038180) (lf 43851399)) (node (lf 30783394469) (lf 48842298) (lf 30783394469) (lf 30783394469)) (node (lf 7664855577) (lf 25008567336) (lf 7664855577) (lf 7664855577)) (node (lf 8600133718083732) (lf 14525086070822) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 73231) (lf 212253) (lf 14318905097276) (lf 73231)) (node (lf 8174891678910600) (lf 6767375974161424) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 17062196791) (lf 25010140206) (lf 17062196791) (lf 17062196791)) (node (lf 25475669) (lf 9638996613128) (lf 25475669) (lf 25475669))) (node (node (lf 7329364009621640) (lf 222127) (lf 7329364009621640) (lf 7329364009621640)) (node (lf 14914706987) (lf 27420301336) (lf 14914706987) (lf 14914706987)) (node (lf 11964549641) (lf 27697650746) (lf 11964549641) (lf 11964549641)) (node (lf 61196965) (lf 6625950753114124) (lf 61196965) (lf 61196965))) (node (node (lf 8141339) (lf 217471) (lf 8141339) (lf 8141339)) (node (lf 25146779283) (lf 7259959066123294) (lf 25146779283) (lf 25146779283)) (node (lf 32132931271) (lf 29972568076) (lf 32132931271) (lf 32132931271)) (node (lf 34288293551) (lf 8387369467676692) (lf 34288293551) (lf 34288293551))))) (node (node (node (node (lf 4650039322884967428) (lf 28627505) (lf 12943194355762) (lf 4650039322884967428)) (node (lf 10069198377858062) (lf 42807320) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 7664323093) (lf 7190827272011806) (lf 7664323093) (lf 7664323093)) (node (lf 13040392777) (lf 15348102881294) (lf 13040392777) (lf 13040392777))) (node (node (lf 27017941639) (lf 34291178718) (lf 8388196517322790) (lf 27017941639)) (node (lf 24606232199) (lf 14595960645708) (lf 24606232199) (lf 24606232199)) (node (lf 5658706694147429402) (lf 45701166) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126663) (lf 29976722480) (lf 126663) (lf 126663))) (node (node (lf 27829026447) (lf 204071) (lf 27829026447) (lf 27829026447)) (node (lf 8245123388097674) (lf 8950044010512400) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17070641) (lf 25817022516) (lf 17070641) (lf 17070641)) (node (lf 30257029793) (lf 6626087655197704) (lf 30257029793) (lf 30257029793))) (node (node (lf 24333593235) (lf 216399) (lf 24333593235) (lf 24333593235)) (node (lf 16378903745702) (lf 13767268129820) (lf 16378903745702) (lf 16378903745702)) (node (lf 8177095005538440) (lf 28504533056) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8671741968485542) (lf 6625951021549582) (lf 8671741968485542) (lf 8671741968485542)))) (node (node (node (lf 68101) (lf 125557) (lf 31985818686) (lf 68101)) (node (lf 30249665183) (lf 17480963652648) (lf 30249665183) (lf 30249665183)) (node (lf 32932981413) (lf 11980318465064) (lf 32932981413) (lf 32932981413)) (node (lf 30253882057) (lf 29974151206) (lf 30253882057) (lf 30253882057))) (node (node (lf 11278859) (lf 209815) (lf 15966568214576) (lf 11278859)) (node (lf 6587436553) (lf 6132545443344400) (lf 6587436553) (lf 6587436553)) (node (lf 8740173365) (lf 14593538697274) (lf 8740173365) (lf 8740173365)) (node (lf 59093657) (lf 32002333752) (lf 59093657) (lf 59093657))) (node (node (lf 10884489741) (lf 202035) (lf 10884489741) (lf 10884489741)) (node (lf 25413638797) (lf 21246262296) (lf 25413638797) (lf 25413638797)) (node (lf 100933) (lf 7190830493237302) (lf 100933) (lf 100933)) (node (lf 120549) (lf 7331286930716680) (lf 120549) (lf 120549))) (node (node (lf 40185491) (lf 213345) (lf 40185491) (lf 40185491)) (node (lf 25950510765) (lf 15418957791260) (lf 25950510765) (lf 25950510765)) (node (lf 5984586550283113540) (lf 34144844876) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62773995) (lf 21513662484) (lf 62773995) (lf 62773995)))) (node (node (node (lf 51714693) (lf 126695) (lf 6626916047021092) (lf 51714693)) (node (lf 87715) (lf 15419383005238) (lf 87715) (lf 87715)) (node (lf 5588619561984091158) (lf 23397948456) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 109141) (lf 14525085546532) (lf 109141) (lf 109141))) (node (node (lf 23257750155) (lf 215313) (lf 16241715608626) (lf 23257750155)) (node (lf 23800925861) (lf 6766963657297936) (lf 23800925861) (lf 23800925861)) (node (lf 8740697655) (lf 7893692232788014) (lf 8740697655) (lf 8740697655)) (node (lf 128733) (lf 16247778498628) (lf 128733) (lf 128733))) (node (node (lf 28097979023) (lf 198973) (lf 28097979023) (lf 28097979023)) (node (lf 6589011471) (lf 6767926803721240) (lf 6589011471) (lf 6589011471)) (node (lf 20746823) (lf 7050093540704314) (lf 20746823) (lf 20746823)) (node (lf 30724709) (lf 11015017211916) (lf 30724709) (lf 30724709))) (node (node (lf 9857679021583368) (lf 200053) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 7395894803) (lf 8948396622106654) (lf 7395894803) (lf 7395894803)) (node (lf 7754883078391948) (lf 15348101308424) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 16317982808236) (lf 12251945788436) (lf 16317982808236) (lf 16317982808236)))) (node (node (node (lf 6977933276680327) (lf 33355323) (lf 6274935152992294) (lf 6977933276680327)) (node (lf 6345029317903492) (lf 13770118172736) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8739121705) (lf 7894516061208616) (lf 8739121705) (lf 8739121705)) (node (lf 42567) (lf 15972892725286) (lf 42567) (lf 42567))) (node (node (lf 10615537167) (lf 220445) (lf 16792815696956) (lf 10615537167)) (node (lf 87595) (lf 8948807059921936) (lf 87595) (lf 87595)) (node (lf 8470158879) (lf 25815449646) (lf 8470158879) (lf 8470158879)) (node (lf 24422941) (lf 8383519566338056) (lf 24422941) (lf 24422941))) (node (node (lf 75283) (lf 204101) (lf 75283) (lf 75283)) (node (lf 14910508559) (lf 34131213336) (lf 14910508559) (lf 14910508559)) (node (lf 5912387943877872648) (lf 30113579066) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64342725) (lf 6626775386841100) (lf 64342725) (lf 64342725))) (node (node (lf 41760403) (lf 99875) (lf 41760403) (lf 41760403)) (node (lf 8527149196461202) (lf 24200636446) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32132402831) (lf 15348102357004) (lf 32132402831) (lf 32132402831)) (node (lf 34288279215) (lf 22053679140) (lf 34288279215) (lf 34288279215))))) (node (node (node (node (lf 83589) (lf 53841) (lf 41974840) (lf 83589)) (node (lf 21650814607) (lf 27423184924) (lf 21650814607) (lf 21650814607)) (node (lf 15719492133) (lf 25811255326) (lf 15719492133) (lf 15719492133)) (node (lf 13040392721) (lf 29967809550) (lf 13040392721) (lf 13040392721))) (node (node (lf 22722978441) (lf 65089) (lf 12942094923818) (lf 22722978441)) (node (lf 31052353159) (lf 54085198) (lf 31052353159) (lf 31052353159)) (node (lf 25416263339) (lf 14042977572916) (lf 25416263339) (lf 25416263339)) (node (lf 25473621) (lf 15972895346736) (lf 25473621) (lf 25473621))) (node (node (lf 7259959083474570) (lf 199979) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 25413638827) (lf 7262018771392528) (lf 25413638827) (lf 25413638827)) (node (lf 25953394848) (lf 27696077876) (lf 25953394848) (lf 25953394848)) (node (lf 15491736383648) (lf 12112896221192) (lf 15491736383648) (lf 15491736383648))) (node (node (lf 28628560517) (lf 214357) (lf 28628560517) (lf 28628560517)) (node (lf 90673) (lf 45636636) (lf 90673) (lf 90673)) (node (lf 20748875) (lf 7262026287585352) (lf 20748875) (lf 20748875)) (node (lf 61198025) (lf 12938336301070) (lf 61198025) (lf 61198025)))) (node (node (node (lf 5511685) (lf 13096641922902068) (lf 16386952846444) (lf 5511685)) (node (lf 30249665169) (lf 100012) (lf 30249665169) (lf 30249665169)) (node (lf 16792832795812) (lf 13217269055528) (lf 16792832795812) (lf 16792832795812)) (node (lf 15421268400328) (lf 29979918396) (lf 15421268400328) (lf 15421268400328))) (node (node (lf 44898955) (lf 206089) (lf 7331292299425840) (lf 44898955)) (node (lf 14103629321) (lf 11976528377872) (lf 14103629321) (lf 14103629321)) (node (lf 11122667829094428) (lf 50419776) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 47691) (lf 15972898492476) (lf 47691) (lf 47691))) (node (node (lf 9575653213215756) (lf 210231) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 31859235493) (lf 12804947997720) (lf 31859235493) (lf 31859235493)) (node (lf 5840189336935760900) (lf 7191380249055286) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120551) (lf 14311925775368) (lf 120551) (lf 120551))) (node (node (lf 41758355) (lf 221537) (lf 41758355) (lf 41758355)) (node (lf 25950510737) (lf 53516316) (lf 25950510737) (lf 25950510737)) (node (lf 5984586550283110412) (lf 8952251355283534) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65920747) (lf 16789066016788) (lf 65920747) (lf 65920747)))) (node (node (node (lf 69127) (lf 66973415) (lf 15964957601828) (lf 69127)) (node (lf 10277415441155076) (lf 13219146793018) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 24608590998) (lf 6556822717099048) (lf 24608590998) (lf 24608590998)) (node (lf 6128983214411523092) (lf 15352403632164) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 27552717445) (lf 214291) (lf 14318905096248) (lf 27552717445)) (node (lf 31319216807) (lf 22586347536) (lf 31319216807) (lf 31319216807)) (node (lf 8740695599) (lf 7893829671742510) (lf 8740695599) (lf 8740695599)) (node (lf 114331) (lf 16386432490600) (lf 114331) (lf 114331))) (node (node (lf 23798817421) (lf 201023) (lf 23798817421) (lf 23798817421)) (node (lf 14911036967) (lf 25004373016) (lf 14911036967) (lf 14911036967)) (node (lf 60661447) (lf 25818595386) (lf 60661447) (lf 60661447)) (node (lf 28625477) (lf 7328538688497676) (lf 28625477) (lf 28625477))) (node (node (lf 21649238665) (lf 215971) (lf 21649238665) (lf 21649238665)) (node (lf 5516420955310679586) (lf 12804949570590) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8318658068973708) (lf 29966236680) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 122479) (lf 14313536385044) (lf 122479) (lf 122479)))) (node (node (node (lf 9804452359) (lf 65922747) (lf 12254361707558) (lf 9804452359)) (node (lf 8034429470852228) (lf 14594751899712) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 5622748059043647512) (lf 27424495656) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 6165082517612825622) (lf 29975146538) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 4866635143709463558) (lf 217375) (lf 8177093236006972) (lf 4866635143709463558)) (node (lf 10492234943714850) (lf 7893825645210640) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 5733016363415923758) (lf 8950872670771246) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 58043085) (lf 10188750858248) (lf 58043085) (lf 58043085))) (node (node (lf 47000211) (lf 213321) (lf 47000211) (lf 47000211)) (node (lf 5444222897855679502) (lf 14589757504540) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 31327621831) (lf 7261750335934528) (lf 31327621831) (lf 31327621831)) (node (lf 29151847) (lf 12938068391948) (lf 29151847) (lf 29151847))) (node (node (lf 49100427) (lf 13770105589776) (lf 49100427) (lf 49100427)) (node (lf 8202250803) (lf 7893827524258846) (lf 8202250803) (lf 8202250803)) (node (lf 8389164117101710) (lf 15349712975884) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 17486886575278) (lf 16789606033444) (lf 17486886575278) (lf 17486886575278))))) (node (node (node (node (lf 83591) (lf 12955422593949744) (lf 32791128120) (lf 83591)) (node (lf 15277240431758) (lf 34142485532) (lf 15277240431758) (lf 15277240431758)) (node (lf 5552520258781464596) (lf 7895476791712798) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 21271057) (lf 16385203297294) (lf 21271057) (lf 21271057))) (node (node (lf 5921439234722948) (lf 199555) (lf 8386822664648746) (lf 5921439234722948)) (node (lf 8104935117636742) (lf 17483252431956) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 33737762475) (lf 12806295417910) (lf 33737762475) (lf 33737762475)) (node (lf 25473561) (lf 29977246770) (lf 25473561) (lf 25473561))) (node (node (lf 2285640201) (lf 216367) (lf 2285640201) (lf 2285640201)) (node (lf 23264578189) (lf 30102568976) (lf 23264578189) (lf 23264578189)) (node (lf 50684064) (lf 6768205708162102) (lf 50684064) (lf 50684064)) (node (lf 54885) (lf 7330599735944200) (lf 54885) (lf 54885))) (node (node (lf 14588969297028) (lf 213335) (lf 14588969297028) (lf 14588969297028)) (node (lf 17064495) (lf 12806265531420) (lf 17064495) (lf 17064495)) (node (lf 54367883) (lf 28506630216) (lf 54367883) (lf 54367883)) (node (lf 61196969) (lf 8316450161850382) (lf 61196969) (lf 61196969)))) (node (node (node (lf 18098693) (lf 64342741) (lf 8174203796737060) (lf 18098693)) (node (lf 15418974878864) (lf 13426113413166) (lf 15418974878864) (lf 15418974878864)) (node (lf 93751) (lf 6345166727175208) (lf 93751) (lf 93751)) (node (lf 15421268398224) (lf 31197053032) (lf 15421268398224) (lf 15421268398224))) (node (node (lf 53302923) (lf 203021) (lf 12943168139314) (lf 53302923)) (node (lf 7661177353) (lf 37763088) (lf 7661177353) (lf 7661177353)) (node (lf 25953662645) (lf 15420856778830) (lf 25953662645) (lf 25953662645)) (node (lf 42523) (lf 16385215355964) (lf 42523) (lf 42523))) (node (node (lf 21647138445) (lf 198969) (lf 21647138445) (lf 21647138445)) (node (lf 8316454742348964) (lf 45166616) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 30791801541) (lf 7895480012938294) (lf 30791801541) (lf 30791801541)) (node (lf 124651) (lf 8387367857063944) (lf 124651) (lf 124651))) (node (node (lf 48049799) (lf 209257) (lf 48049799) (lf 48049799)) (node (lf 25950507665) (lf 66649116) (lf 25950507665) (lf 25950507665)) (node (lf 31864494789) (lf 34146942036) (lf 31864494789) (lf 31864494789)) (node (lf 61707947) (lf 11289874679828) (lf 61707947) (lf 61707947)))) (node (node (node (lf 37556871) (lf 64344793) (lf 8175715625236516) (lf 37556871)) (node (lf 10280715586651140) (lf 14594750326842) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 33065618582) (lf 8949360036965416) (lf 33065618582) (lf 33065618582)) (node (lf 8600134121530564) (lf 16797525927972) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 14038137640068) (lf 214297) (lf 16792815695928) (lf 14038137640068)) (node (lf 31317117577) (lf 12804945900560) (lf 31317117577) (lf 31317117577)) (node (lf 17062723119) (lf 7190417102631982) (lf 17062723119) (lf 17062723119)) (node (lf 104091) (lf 5216926054750216) (lf 104091) (lf 104091))) (node (node (lf 28093784713) (lf 211265) (lf 28093784713) (lf 28093784713)) (node (lf 8468059687) (lf 25809682456) (lf 8468059687) (lf 8468059687)) (node (lf 102985) (lf 26892341306) (lf 102985) (lf 102985)) (node (lf 26511909) (lf 12940773193740) (lf 26511909) (lf 26511909))) (node (node (lf 14863981684872) (lf 210303) (lf 14863981684872) (lf 14863981684872)) (node (lf 24609384083) (lf 6345165384997918) (lf 24609384083) (lf 24609384083)) (node (lf 6020121941324106766) (lf 16247762769928) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 33349167) (lf 7331288541329428) (lf 33349167) (lf 33349167)))) (node (node (node (lf 9808650761) (lf 33355383) (lf 12941558052902) (lf 9808650761)) (node (lf 5298136284355380230) (lf 50415168) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 10981929802813464) (lf 28498241576) (lf 10981929802813464) (lf 10981929802813464)) (node (lf 126681) (lf 15972893773866) (lf 126681) (lf 126681))) (node (node (lf 27821153927) (lf 199973) (lf 8389848737566780) (lf 27821153927)) (node (lf 25144679083) (lf 7190413076100112) (lf 25144679083) (lf 25144679083)) (node (lf 8740698681) (lf 8951010109725742) (lf 8740698681) (lf 8740698681)) (node (lf 65119) (lf 8384069322156040) (lf 65119) (lf 65119))) (node (node (lf 76309) (lf 200011) (lf 76309) (lf 76309)) (node (lf 23802498703) (lf 44060700) (lf 23802498703) (lf 23802498703)) (node (lf 31329718981) (lf 8950600208781376) (lf 31329718981) (lf 31329718981)) (node (lf 64869095) (lf 8316449893414924) (lf 64869095) (lf 64869095))) (node (node (lf 9996488740972556) (lf 13422886408216) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 8201201189) (lf 7049677465744414) (lf 8201201189) (lf 8201201189)) (node (lf 21274189) (lf 15972885909516) (lf 21274189) (lf 21274189)) (node (lf 56941) (lf 15965240741926) (lf 56941) (lf 56941)))))) (node (node (node (node (node (lf 9733) (lf 56913) (lf 23664294960) (lf 9733)) (node (lf 81439) (lf 13770107686936) (lf 81439) (lf 81439)) (node (lf 8202250789) (lf 25005945886) (lf 8202250789) (lf 8202250789)) (node (lf 25469519) (lf 15346492262414) (lf 25469519) (lf 25469519))) (node (node (lf 20573393543) (lf 34291445487) (lf 8386822127777830) (lf 20573393543)) (node (lf 24607806119) (lf 52512328) (lf 24607806119) (lf 24607806119)) (node (lf 8202774059) (lf 12805221676078) (lf 8202774059) (lf 8202774059)) (node (lf 114375) (lf 14525088692272) (lf 114375) (lf 114375))) (node (node (lf 27824823947) (lf 197927) (lf 27824823947) (lf 27824823947)) (node (lf 31590276779) (lf 7261194137665552) (lf 31590276779) (lf 31590276779)) (node (lf 17071665) (lf 34136980526) (lf 17071665) (lf 17071665)) (node (lf 114335) (lf 6625950216243208) (lf 114335) (lf 114335))) (node (node (lf 11416119813) (lf 210255) (lf 11416119813) (lf 11416119813)) (node (lf 32123999887) (lf 88092) (lf 32123999887) (lf 32123999887)) (node (lf 31329718921) (lf 27699223616) (lf 31329718921) (lf 31329718921)) (node (lf 62770855) (lf 12940773718030) (lf 62770855) (lf 62770855)))) (node (node (node (lf 83603) (lf 64874163) (lf 16380510395452) (lf 83603)) (node (lf 30241275545) (lf 15419379335208) (lf 30241275545) (lf 30241275545)) (node (lf 32930883237) (lf 30106239006) (lf 32930883237) (lf 32930883237)) (node (lf 30253883081) (lf 29969382420) (lf 30253883081) (lf 30253883081))) (node (node (lf 7048439728771716) (lf 205711) (lf 8597242509288496) (lf 7048439728771716)) (node (lf 5513169417) (lf 17484863044704) (lf 5513169417) (lf 5513169417)) (node (lf 8809037429298330) (lf 17479219870774) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 56994457) (lf 29985120312) (lf 56994457) (lf 56994457))) (node (node (lf 10884489743) (lf 207153) (lf 10884489743) (lf 10884489743)) (node (lf 25413638821) (lf 39860248) (lf 25413638821) (lf 25413638821)) (node (lf 101059) (lf 25012237366) (lf 101059) (lf 101059)) (node (lf 58987) (lf 16373517938696) (lf 58987) (lf 58987))) (node (node (lf 8139287) (lf 217435) (lf 8139287) (lf 8139287)) (node (lf 17064465) (lf 13769684058140) (lf 17064465) (lf 17064465)) (node (lf 10891856397) (lf 28507678796) (lf 10891856397) (lf 10891856397)) (node (lf 29153899) (lf 11291507836948) (lf 29153899) (lf 29153899)))) (node (node (node (lf 51712645) (lf 33353271) (lf 8174890991509540) (lf 51712645)) (node (lf 26147) (lf 47269428) (lf 26147) (lf 26147)) (node (lf 8470160935) (lf 7189591663598632) (lf 8470160935) (lf 8470160935)) (node (lf 108227) (lf 15348108648484) (lf 108227) (lf 108227))) (node (node (lf 10342375949) (lf 206095) (lf 8316454993688626) (lf 10342375949)) (node (lf 14105727497) (lf 8947707548285968) (lf 14105727497) (lf 14105727497)) (node (lf 25819444396) (lf 58808416) (lf 25819444396) (lf 25819444396)) (node (lf 114397) (lf 32002333758) (lf 114397) (lf 114397))) (node (node (lf 28089589385) (lf 212283) (lf 28089589385) (lf 28089589385)) (node (lf 89647) (lf 6767789364766744) (lf 89647) (lf 89647)) (node (lf 8036632260609156) (lf 30112530486) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 8530729332999330) (lf 8319473013542920) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 9857674860046344) (lf 216433) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 13217941246096) (lf 6766965536346142) (lf 13217941246096) (lf 13217941246096)) (node (lf 31863442061) (lf 15346490689544) (lf 31863442061) (lf 31863442061)) (node (lf 31869737645) (lf 6626776460582932) (lf 31869737645) (lf 31869737645)))) (node (node (node (lf 52240007) (lf 64606424) (lf 8388196248887332) (lf 52240007)) (node (lf 24338844293) (lf 48793146) (lf 24338844293) (lf 24338844293)) (node (lf 8739122729) (lf 8949634914874408) (lf 8739122729) (lf 8739122729)) (node (lf 45639) (lf 15349719791654) (lf 45639) (lf 45639))) (node (node (lf 6316368399) (lf 215325) (lf 15968178830396) (lf 6316368399)) (node (lf 15965644998792) (lf 7048850952969232) (lf 15965644998792) (lf 15965644998792)) (node (lf 8471207455) (lf 8949635720180782) (lf 8471207455) (lf 8471207455)) (node (lf 25475661) (lf 7327988395808776) (lf 25475661) (lf 25475661))) (node (node (lf 7330463521249416) (lf 198981) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 14910510607) (lf 27688737816) (lf 14910510607) (lf 14910510607)) (node (lf 14112033289) (lf 8951011720338490) (lf 14112033289) (lf 14112033289)) (node (lf 64346853) (lf 6626088192068620) (lf 64346853) (lf 64346853))) (node (node (lf 15481371) (lf 219519) (lf 15481371) (lf 15481371)) (node (lf 32664022707) (lf 7893277768440862) (lf 32664022707) (lf 32664022707)) (node (lf 28105870991) (lf 15346491738124) (lf 28105870991) (lf 28105870991)) (node (lf 32139746991) (lf 8390118246766612) (lf 32139746991) (lf 32139746991))))) (node (node (node (node (lf 69253) (lf 55889) (lf 23932730418) (lf 69253)) (node (lf 10069198377856014) (lf 51195928) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 15718443557) (lf 7261196016713758) (lf 15718443557) (lf 15718443557)) (node (lf 21273161) (lf 29967806478) (lf 21273161) (lf 21273161))) (node (node (lf 20573393541) (lf 34290130142) (lf 6626779413372970) (lf 20573393541)) (node (lf 31052354215) (lf 53560908) (lf 31052354215) (lf 31052354215)) (node (lf 5660817894048293930) (lf 17478146128942) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 102039) (lf 14526162438192) (lf 102039) (lf 102039))) (node (node (lf 6132957785691270) (lf 208167) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 8245948021818506) (lf 7191375148781584) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 17068593) (lf 7191379980619828) (lf 17068593) (lf 17068593)) (node (lf 30255981217) (lf 7329775102217224) (lf 30255981217) (lf 30255981217))) (node (node (lf 28628560531) (lf 221519) (lf 28628560531) (lf 28628560531)) (node (lf 8385998717799566) (lf 14042147085340) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 8177644761352328) (lf 8951424842508352) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 119401) (lf 6626088460504078) (lf 119401) (lf 119401)))) (node (node (node (lf 3412485) (lf 15729994293) (lf 32791128126) (lf 3412485)) (node (lf 25946305169) (lf 26222876736) (lf 25946305169) (lf 25946305169)) (node (lf 32932981397) (lf 12392635328552) (lf 32932981397) (lf 32932981397)) (node (lf 28105347729) (lf 29975199786) (lf 28105347729) (lf 28105347729))) (node (node (lf 11279883) (lf 222127) (lf 16791205081136) (lf 11279883)) (node (lf 14105727527) (lf 6765864145661968) (lf 14105727527) (lf 14105727527)) (node (lf 8740173341) (lf 15418172424250) (lf 8740173341) (lf 8740173341)) (node (lf 111305) (lf 32807643192) (lf 111305) (lf 111305))) (node (node (lf 10884489737) (lf 205107) (lf 10884489737) (lf 10884489737)) (node (lf 31859237549) (lf 11842338443288) (lf 31859237549) (lf 31859237549)) (node (lf 11428729413) (lf 7261199237939254) (lf 11428729413) (lf 11428729413)) (node (lf 124645) (lf 8175711867140104) (lf 124645) (lf 124645))) (node (node (lf 41759383) (lf 215393) (lf 41759383) (lf 41759383)) (node (lf 23802501777) (lf 50364444) (lf 23802501777) (lf 23802501777)) (node (lf 5984022775292528652) (lf 28508203086) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 65919723) (lf 12940775290900) (lf 65919723) (lf 65919723)))) (node (node (node (lf 43330181) (lf 126647) (lf 12254094844964) (lf 43330181)) (node (lf 91811) (lf 47793718) (lf 91811) (lf 91811)) (node (lf 5588619561984085014) (lf 8948810281147432) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 15725791765) (lf 15349719267364) (lf 15725791765) (lf 15725791765))) (node (node (lf 27552717451) (lf 216337) (lf 16379155086386) (lf 27552717451)) (node (lf 22726658697) (lf 7189176125509648) (lf 22726658697) (lf 22726658697)) (node (lf 8740697647) (lf 24204830766) (lf 8740697647) (lf 8740697647)) (node (lf 113307) (lf 15972903735376) (lf 113307) (lf 113307))) (node (node (lf 21647137417) (lf 203069) (lf 21647137417) (lf 21647137417)) (node (lf 14911036971) (lf 24467500056) (lf 14911036971) (lf 14911036971)) (node (lf 54366919) (lf 7190831030108218) (lf 54366919) (lf 54366919)) (node (lf 27576901) (lf 6202638773266444) (lf 27576901) (lf 27576901))) (node (node (lf 9857679021582344) (lf 202101) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 7932765715) (lf 11980315843614) (lf 7932765715) (lf 7932765715)) (node (lf 8317833031813260) (lf 29966233608) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 31871047852) (lf 6626913899537428) (lf 31871047852) (lf 31871047852)))) (node (node (node (lf 70153) (lf 66975475) (lf 12116922753062) (lf 70153)) (node (lf 8034429471640226) (lf 14044996081728) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8739121689) (lf 25813876776) (lf 8739121689) (lf 8739121689)) (node (lf 60999) (lf 16247770634278) (lf 60999) (lf 60999))) (node (node (lf 4865508142411944966) (lf 210207) (lf 7331843665856572) (lf 4865508142411944966)) (node (lf 7931188747) (lf 24196966416) (lf 7931188747) (lf 7931188747)) (node (lf 17062194735) (lf 8950048037044270) (lf 17062194735) (lf 17062194735)) (node (lf 24418845) (lf 6624438387743752) (lf 24418845) (lf 24418845))) (node (node (lf 13380115) (lf 206149) (lf 13380115) (lf 13380115)) (node (lf 14914706959) (lf 13215362726940) (lf 14914706959) (lf 14914706959)) (node (lf 5912387943877871624) (lf 8952248670928954) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64342693) (lf 12113434664972) (lf 64342693) (lf 64342693))) (node (node (lf 41760395) (lf 13422884311056) (lf 41760395) (lf 41760395)) (node (lf 8527424074368146) (lf 6556821374921758) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 8389164252632262) (lf 15348370793484) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17486886587598) (lf 12941315307556) (lf 17486886587598) (lf 17486886587598))))) (node (node (node (node (lf 99973) (lf 53809) (lf 26348652600) (lf 99973)) (node (lf 21650812559) (lf 28505319452) (lf 21650812559) (lf 21650812559)) (node (lf 15719492117) (lf 8950045889560606) (lf 15719492117) (lf 15719492117)) (node (lf 21273105) (lf 15352397864974) (lf 21273105) (lf 21273105))) (node (node (lf 27017945737) (lf 33342017) (lf 7331291494119466) (lf 27017945737)) (node (lf 6415535501558918) (lf 54101582) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25416263323) (lf 14592733390900) (lf 25416263323) (lf 25416263323)) (node (lf 23374409) (lf 16247773255728) (lf 23374409) (lf 23374409))) (node (node (lf 7259959083474566) (lf 203051) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 23801976461) (lf 27418204176) (lf 23801976461) (lf 23801976461)) (node (lf 50690224) (lf 28501387316) (lf 50690224) (lf 50690224)) (node (lf 15491736379552) (lf 6626774849970184) (lf 15491736379552) (lf 15491736379552))) (node (node (lf 28635902613) (lf 217429) (lf 28635902613) (lf 28635902613)) (node (lf 8737021481) (lf 14042952394780) (lf 8737021481) (lf 8737021481)) (node (lf 5948486421909898250) (lf 7895344989902920) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 61197993) (lf 12938336827406) (lf 61197993) (lf 61197993)))) (node (node (node (lf 9705989) (lf 25579375077428) (lf 6203878945082404) (lf 9705989)) (node (lf 13215790084240) (lf 12392902453294) (lf 13215790084240) (lf 13215790084240)) (node (lf 16792832795796) (lf 14041902782504) (lf 16792832795796) (lf 16792832795796)) (node (lf 7895689420968080) (lf 58540094) (lf 7895689420968080) (lf 7895689420968080))) (node (node (lf 53287563) (lf 208137) (lf 8175717235849264) (lf 53287563)) (node (lf 7663276581) (lf 12801165244432) (lf 7663276581) (lf 7663276581)) (node (lf 21723960603700) (lf 17480562048064) (lf 21723960603700) (lf 21723960603700)) (node (lf 63069) (lf 16246165788732) (lf 63069) (lf 63069))) (node (node (lf 9575653213215752) (lf 213303) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 31855037069) (lf 13217264861208) (lf 31855037069) (lf 31855037069)) (node (lf 28642218693) (lf 26891292726) (lf 28642218693) (lf 28642218693)) (node (lf 124647) (lf 16373517941768) (lf 124647) (lf 124647))) (node (node (lf 48049811) (lf 197987) (lf 48049811) (lf 48049811)) (node (lf 25950509737) (lf 54041628) (lf 25950509737) (lf 25950509737)) (node (lf 31864494795) (lf 34145369166) (lf 31864494795) (lf 31864494795)) (node (lf 62772939) (lf 6274108103346196) (lf 62772939) (lf 62772939)))) (node (node (node (lf 3936775) (lf 66973367) (lf 16789594468388) (lf 3936775)) (node (lf 10280715587439138) (lf 13426116558906) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 33065624742) (lf 7190141419416616) (lf 33065624742) (lf 33065624742)) (node (lf 32940337813) (lf 15972892200996) (lf 32940337813) (lf 32940337813))) (node (node (lf 27560059533) (lf 198933) (lf 15968178829368) (lf 27560059533)) (node (lf 31317118601) (lf 8948394743058448) (lf 31317118601) (lf 31317118601)) (node (lf 8740695583) (lf 24473267246) (lf 8740695583) (lf 8740695583)) (node (lf 108235) (lf 16386969361516) (lf 108235) (lf 108235))) (node (node (lf 28093784717) (lf 203071) (lf 28093784717) (lf 28093784717)) (node (lf 8468585999) (lf 7190826466705432) (lf 8468585999) (lf 8468585999)) (node (lf 54365831) (lf 8950049647657018) (lf 54365831) (lf 54365831)) (node (lf 28625445) (lf 8313701114325004) (lf 28625445) (lf 28625445))) (node (node (lf 29167530633) (lf 199555) (lf 29167530633) (lf 29167530633)) (node (lf 5516420680164066322) (lf 13217266434078) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 106063) (lf 14527762571272) (lf 106063) (lf 106063)) (node (lf 29152847) (lf 16787446984724) (lf 29152847) (lf 29152847)))) (node (node (node (lf 9804452357) (lf 65918651) (lf 12941557526566) (lf 9804452357)) (node (lf 85543) (lf 15418975371328) (lf 85543) (lf 85543)) (node (lf 10981929802819624) (lf 7895478133890088) (lf 10981929802819624) (lf 10981929802819624)) (node (lf 111315) (lf 15349720840234) (lf 111315) (lf 111315))) (node (node (lf 21378702987) (lf 218399) (lf 8317830725410876) (lf 21378702987)) (node (lf 10492233332311050) (lf 24465402896) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5733016363415923742) (lf 7473266470984750) (lf 5733016363415923742) (lf 5733016363415923742)) (node (lf 30122813644) (lf 6624850704607240) (lf 30122813644) (lf 30122813644))) (node (node (lf 47001235) (lf 214345) (lf 47001235) (lf 47001235)) (node (lf 23802500775) (lf 41434140) (lf 23802500775) (lf 23802500775)) (node (lf 31325523593) (lf 7472856570040384) (lf 31325523593) (lf 31325523593)) (node (lf 27577895) (lf 6909074999375884) (lf 27577895) (lf 27577895))) (node (node (lf 12803069781130) (lf 14044983498768) (lf 12803069781130) (lf 12803069781130)) (node (lf 7664330277) (lf 24469072926) (lf 7664330277) (lf 7664330277)) (node (lf 107089) (lf 28356672524) (lf 107089) (lf 107089)) (node (lf 17486885526702) (lf 22322114598) (lf 17486885526702) (lf 17486885526702))))) (node (node (node (node (lf 99975) (lf 124531) (lf 25274907708) (lf 99975)) (node (lf 15277240429710) (lf 13422887981086) (lf 15277240429710) (lf 15277240429710)) (node (lf 25414690469) (lf 27690310686) (lf 25414690469) (lf 25414690469)) (node (lf 25469457) (lf 29972572180) (lf 25469457) (lf 25469457))) (node (node (lf 7047339141565572) (lf 199939) (lf 15965762911274) (lf 7047339141565572)) (node (lf 8104935922943110) (lf 58769443) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 12944407090330) (lf 13218612281398) (lf 12944407090330) (lf 12944407090330)) (node (lf 23368217) (lf 28369254456) (lf 23368217) (lf 23368217))) (node (node (lf 6581132813) (lf 220463) (lf 6581132813) (lf 6581132813)) (node (lf 31855040165) (lf 8952243033784336) (lf 31855040165) (lf 31855040165)) (node (lf 25953394848) (lf 7190418176373814) (lf 25953394848) (lf 25953394848)) (node (lf 58981) (lf 12937530994696) (lf 58981) (lf 58981))) (node (node (lf 14592728181394) (lf 214359) (lf 14592728181394) (lf 14592728181394)) (node (lf 12869137) (lf 13218583964700) (lf 12869137) (lf 12869137)) (node (lf 8247326714725514) (lf 8951425916250184) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 31332864681) (lf 8386818906552334) (lf 31332864681) (lf 31332864681)))) (node (node (node (lf 18106885) (lf 64342709) (lf 6626366291203108) (lf 18106885)) (node (lf 15418974875792) (lf 15419380908078) (lf 15418974875792) (lf 15418974875792)) (node (lf 8470687283) (lf 6415535471877160) (lf 8470687283) (lf 8470687283)) (node (lf 15421267873936) (lf 31733923948) (lf 15421267873936) (lf 15421267873936))) (node (node (lf 7118946179815563) (lf 204045) (lf 23907037234) (lf 7118946179815563)) (node (lf 14107824677) (lf 17474107488272) (lf 14107824677) (lf 14107824677)) (node (lf 25953662637) (lf 54089806) (lf 25953662637) (lf 25953662637)) (node (lf 63051) (lf 29981968446) (lf 63051) (lf 63051))) (node (node (lf 23794622093) (lf 201017) (lf 23794622093) (lf 23794622093)) (node (lf 8315629705185420) (lf 6345164579691544) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 28642216581) (lf 27696602166) (lf 28642216581) (lf 28642216581)) (node (lf 120515) (lf 8177086256685064) (lf 120515) (lf 120515))) (node (node (lf 6414433838244998) (lf 199021) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 13217941772456) (lf 11842340016158) (lf 13217941772456) (lf 13217941772456)) (node (lf 28105345677) (lf 34150087776) (lf 28105345677) (lf 28105345677)) (node (lf 8812479994762410) (lf 8385170444404756) (lf 8812479994762410) (lf 8812479994762410)))) (node (node (node (lf 39654023) (lf 33081643224) (lf 8316453114640420) (lf 39654023)) (node (lf 24338846373) (lf 15418170064954) (lf 24338846373) (lf 24338846373)) (node (lf 16929599868054) (lf 6768203829113896) (lf 16929599868054) (lf 16929599868054)) (node (lf 7755433910044820) (lf 15347303863334) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 14041896524426) (lf 217369) (lf 27938290744) (lf 14041896524426)) (node (lf 31319216777) (lf 45162512) (lf 31319216777) (lf 31319216777)) (node (lf 17062723103) (lf 7260785847333934) (lf 17062723103) (lf 17062723103)) (node (lf 128667) (lf 5779876012365832) (lf 128667) (lf 128667))) (node (node (lf 28097979017) (lf 213313) (lf 28097979017) (lf 28097979017)) (node (lf 6319525391) (lf 8950045084254232) (lf 6319525391) (lf 6319525391)) (node (lf 10890808901) (lf 27429214266) (lf 10890808901) (lf 10890808901)) (node (lf 62247653) (lf 13490529011724) (lf 62247653) (lf 62247653))) (node (node (lf 14864921996424) (lf 211867) (lf 14864921996424) (lf 14864921996424)) (node (lf 32662973107) (lf 6415534129699870) (lf 32662973107) (lf 32662973107)) (node (lf 6020685853485732878) (lf 16385201724424) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 29138479) (lf 8175713477752852) (lf 29138479) (lf 29138479)))) (node (node (node (lf 9808654857) (lf 33355375) (lf 6909078489036838) (lf 9808654857)) (node (lf 5299825684777029154) (lf 51216448) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 10981929802289176) (lf 30108860456) (lf 10981929802289176) (lf 10981929802289176)) (node (lf 111255) (lf 16247771682858) (lf 111255) (lf 111255))) (node (node (lf 23529857679) (lf 202021) (lf 8390123615475772) (lf 23529857679)) (node (lf 23533541003) (lf 7894100523119632) (lf 23533541003) (lf 23533541003)) (node (lf 8740698673) (lf 28499814446) (lf 8740698673) (lf 8740698673)) (node (lf 48671) (lf 21510516744) (lf 48671) (lf 48671))) (node (node (lf 11416119827) (lf 203083) (lf 11416119827) (lf 11416119827)) (node (lf 32124526247) (lf 17477328719900) (lf 32124526247) (lf 32124526247)) (node (lf 31325522569) (lf 27430787136) (lf 31325522569) (lf 31325522569)) (node (lf 61198023) (lf 8386818638116876) (lf 61198023) (lf 61198023))) (node (node (lf 9998687764228108) (lf 13424765463576) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 8201201173) (lf 7190414955148318) (lf 8201201173) (lf 8201201173)) (node (lf 10892384785) (lf 16247763818508) (lf 10892384785) (lf 10892384785)) (node (lf 29153873) (lf 12942120613930) (lf 29153873) (lf 29153873)))))) (node (node (node (node (node (lf 5639) (lf 56881) (lf 16378899782704) (lf 5639)) (node (lf 10069194215795726) (lf 14594741413912) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8202250773) (lf 8949633572697118) (lf 8202250773) (lf 8202250773)) (node (lf 13040393745) (lf 15346760698894) (lf 13040393745) (lf 13040393745))) (node (node (lf 22720877191) (lf 17557085609182) (lf 16377544473638) (lf 22720877191)) (node (lf 23532490375) (lf 52528712) (lf 23532490375) (lf 23532490375)) (node (lf 16524801579) (lf 13217538539566) (lf 16524801579) (lf 16524801579)) (node (lf 126687) (lf 15349722413104) (lf 126687) (lf 126687))) (node (node (lf 23529856647) (lf 200999) (lf 23529856647) (lf 23529856647)) (node (lf 6556273527833738) (lf 7894512839983120) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 8740172337) (lf 24474840116) (lf 8740172337) (lf 8740172337)) (node (lf 115297) (lf 7329637663262728) (lf 115297) (lf 115297))) (node (node (lf 11422415381) (lf 213327) (lf 11422415381) (lf 11422415381)) (node (lf 32123997839) (lf 12392873352220) (lf 32123997839) (lf 32123997839)) (node (lf 8177645701663940) (lf 8951012525644864) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 64868007) (lf 21512092686) (lf 64868007) (lf 64868007)))) (node (node (node (lf 99987) (lf 65922739) (lf 16792827258940) (lf 99987)) (node (lf 25946308241) (lf 44123688) (lf 25946308241) (lf 25946308241)) (node (lf 32930883221) (lf 8952244912832542) (lf 32930883221) (lf 32930883221)) (node (lf 28105872017) (lf 16247765915668) (lf 28105872017) (lf 28105872017))) (node (node (lf 71179) (lf 206083) (lf 12942899703856) (lf 71179)) (node (lf 14103629349) (lf 66668158) (lf 14103629349) (lf 14103629349)) (node (lf 17205014647962) (lf 13219149152314) (lf 17205014647962) (lf 17205014647962)) (node (lf 59093705) (lf 31197024312) (lf 59093705) (lf 59093705))) (node (node (lf 6581131785) (lf 197939) (lf 6581131785) (lf 6581131785)) (node (lf 23801973389) (lf 6766277536267288) (lf 23801973389) (lf 23801973389)) (node (lf 102083) (lf 8949636793922614) (lf 102083) (lf 102083)) (node (lf 6381115388755739682) (lf 12937531521032) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 14430743) (lf 207763) (lf 14430743) (lf 14430743)) (node (lf 10700453750263824) (lf 14182002491420) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 14651005453) (lf 8951426453121100) (lf 14651005453) (lf 14651005453)) (node (lf 28628523) (lf 12116141563924) (lf 28628523) (lf 28628523)))) (node (node (node (lf 39131781) (lf 126707) (lf 8597103459721252) (lf 39131781)) (node (lf 84643) (lf 51210292) (lf 84643) (lf 84643)) (node (lf 5586648824694721558) (lf 7259960408300584) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 124627) (lf 15348377084964) (lf 124627) (lf 124627))) (node (node (lf 9434636550935556) (lf 211217) (lf 8386823738390578) (lf 9434636550935556)) (node (lf 14107824649) (lf 6133644954980368) (lf 14107824649) (lf 14107824649)) (node (lf 25416001708) (lf 66672766) (lf 25416001708) (lf 25416001708)) (node (lf 113363) (lf 32807643198) (lf 113363) (lf 113363))) (node (node (lf 23798817423) (lf 215355) (lf 23798817423) (lf 23798817423)) (node (lf 6589011495) (lf 24199063576) (lf 6589011495) (lf 6589011495)) (node (lf 8036632797480068) (lf 8952248134058038) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 117349) (lf 6624438924614668) (lf 117349) (lf 117349))) (node (node (lf 9857679021583380) (lf 218023) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 91699) (lf 7259546749259806) (lf 91699) (lf 91699)) (node (lf 31867640461) (lf 15346759126024) (lf 31867640461) (lf 31867640461)) (node (lf 31871060172) (lf 6908251439390740) (lf 31871060172) (lf 31871060172)))) (node (node (node (lf 43855495) (lf 64082136) (lf 6204154091426854) (lf 43855495)) (node (lf 30783396517) (lf 51213370) (lf 30783396517) (lf 30783396517)) (node (lf 8739122713) (lf 7050091124785192) (lf 8739122713) (lf 8739122713)) (node (lf 61017) (lf 29974101030) (lf 61017) (lf 61017))) (node (node (lf 10611335695) (lf 217373) (lf 16243057785916) (lf 10611335695)) (node (lf 15966585310344) (lf 7893275889392656) (lf 15966585310344) (lf 15966585310344)) (node (lf 17062196783) (lf 7261198164197422) (lf 17062196783) (lf 17062196783)) (node (lf 25475613) (lf 8172413332232200) (lf 25475613) (lf 25475613))) (node (node (lf 7330465535302792) (lf 200005) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 8468057615) (lf 28494047256) (lf 8468057615) (lf 8468057615)) (node (lf 5912387943877872708) (lf 7895892866672698) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 62245573) (lf 8385306809617420) (lf 62245573) (lf 62245573))) (node (node (lf 15482395) (lf 221567) (lf 15482395) (lf 15482395)) (node (lf 6556824359486610) (lf 23395327006) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 32132931215) (lf 15346760174604) (lf 32132931215) (lf 32132931215)) (node (lf 34288291535) (lf 11429486808100) (lf 34288291535) (lf 34288291535))))) (node (node (node (node (lf 71301) (lf 55857) (lf 16791485081650) (lf 71301)) (node (lf 5155429569463331854) (lf 26221245468) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 15718443541) (lf 7472302250819614) (lf 15718443541) (lf 15718443541)) (node (lf 10891858449) (lf 14525079779342) (lf 10891858449) (lf 10891858449))) (node (node (lf 22720877189) (lf 17557085609182) (lf 8315766725174314) (lf 22720877189)) (node (lf 24607805063) (lf 53577292) (lf 24607805063) (lf 24607805063)) (node (lf 5660817894048293914) (lf 12531149073460) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 126615) (lf 15350796159024) (lf 126615) (lf 126615))) (node (node (lf 7258857692533894) (lf 214313) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 8245948290253962) (lf 7261743893483536) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 11263474171670576) (lf 26890768436) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 15491736383696) (lf 6626362533106696) (lf 15491736383696) (lf 15491736383696))) (node (node (lf 28635900563) (lf 211285) (lf 28635900563) (lf 28635900563)) (node (lf 16378903745678) (lf 14179586563100) (lf 16378903745678) (lf 16378903745678)) (node (lf 8177645701663880) (lf 30115151936) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 27562537) (lf 6626363338413070) (lf 27562537) (lf 27562537)))) (node (node (node (lf 9703941) (lf 25579378755636) (lf 16381584137284) (lf 9703941)) (node (lf 30241272465) (lf 27425588812) (lf 30241272465) (lf 30241272465)) (node (lf 32930876053) (lf 12530074283048) (lf 32930876053) (lf 32930876053)) (node (lf 30253882001) (lf 29976772656) (lf 30253882001) (lf 30253882001))) (node (node (lf 37558923) (lf 198921) (lf 12942900230192) (lf 37558923)) (node (lf 7661178377) (lf 7188076613873680) (lf 7661178377) (lf 7661178377)) (node (lf 8202775069) (lf 48846906) (lf 8202775069) (lf 8202775069)) (node (lf 56988313) (lf 29979868220) (lf 56988313) (lf 56988313))) (node (node (lf 9575649051678728) (lf 214325) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 31856089741) (lf 6133646028722200) (lf 31856089741) (lf 31856089741)) (node (lf 5840188786643076100) (lf 25817546806) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 117443) (lf 8316449356544008) (lf 117443) (lf 117443))) (node (node (lf 40185479) (lf 217441) (lf 40185479) (lf 40185479)) (node (lf 25950510761) (lf 17480549957660) (lf 25950510761) (lf 25950510761)) (node (lf 5984585725245949964) (lf 8951426721556558) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 62248651) (lf 21513665556) (lf 62248651) (lf 62248651)))) (node (node (node (lf 51718789) (lf 66973427) (lf 8597240898675748) (lf 51718789)) (node (lf 84517) (lf 51211318) (lf 84517) (lf 84517)) (node (lf 24608853655) (lf 6767791512250408) (lf 24608853655) (lf 24608853655)) (node (lf 6128983214411523140) (lf 29973576740) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 27560057483) (lf 220433) (lf 25249216568) (lf 27560057483)) (node (lf 31317118629) (lf 7259544870211600) (lf 31317118629) (lf 31317118629)) (node (lf 8740697631) (lf 6556823522405422) (lf 8740697631) (lf 8740697631)) (node (lf 114379) (lf 16385220598864) (lf 114379) (lf 114379))) (node (node (lf 23794621065) (lf 205117) (lf 23794621065) (lf 23794621065)) (node (lf 8468586023) (lf 8949357889481752) (lf 8468586023) (lf 8468586023)) (node (lf 60658375) (lf 7472306008916026) (lf 60658375) (lf 60658375)) (node (lf 27576869) (lf 6624851241478156) (lf 27576869) (lf 27576869))) (node (node (lf 21649239701) (lf 205173) (lf 21649239701) (lf 21649239701)) (node (lf 7933290003) (lf 12392632707102) (lf 7933290003) (lf 7933290003)) (node (lf 8318658068976780) (lf 14525078206472) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 16317982808236) (lf 12251947361300) (lf 16317982808236) (lf 16317982808236)))) (node (node (node (lf 3359904263) (lf 66975467) (lf 6626778876502054) (lf 3359904263)) (node (lf 8033879178167428) (lf 14182024780864) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 7664325145) (lf 8950047231737896) (lf 7664325145) (lf 7664325145)) (node (lf 36375) (lf 16385209588774) (lf 36375) (lf 36375))) (node (node (lf 4866634042318787590) (lf 213279) (lf 8176268602279996) (lf 4866634042318787590)) (node (lf 14376787499) (lf 6556819495873552) (lf 14376787499) (lf 14376787499)) (node (lf 17062194719) (lf 26889195566) (lf 17062194719) (lf 17062194719)) (node (lf 59095765) (lf 7328125834763272) (lf 59095765) (lf 59095765))) (node (node (lf 4938833749578622995) (lf 209221) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5442533085787212814) (lf 13765120637980) (lf 5442533085787212814) (lf 5442533085787212814)) (node (lf 31325523653) (lf 34140126266) (lf 31325523653) (lf 31325523653)) (node (lf 60132005) (lf 7330462833860620) (lf 60132005) (lf 60132005))) (node (node (lf 49102491) (lf 13216054804496) (lf 49102491) (lf 49102491)) (node (lf 8527424342803602) (lf 6767927609027614) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 7825252091006094) (lf 29967282188) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 17486886587566) (lf 22053682212) (lf 17486886587566) (lf 17486886587566))))) (node (node (node (node (lf 71303) (lf 27566641) (lf 31180509240) (lf 71303)) (node (lf 7821947101064334) (lf 83484) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 15717386773) (lf 26885001246) (lf 15717386773) (lf 15717386773)) (node (lf 25469513) (lf 15972886433806) (lf 25469513) (lf 25469513))) (node (node (lf 27022140041) (lf 49729) (lf 8175716430542890) (lf 27022140041)) (node (lf 8104935923207842) (lf 55658068) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 33738290867) (lf 47274036) (lf 33738290867) (lf 33738290867)) (node (lf 23374361) (lf 16385212210224) (lf 23374361) (lf 23374361))) (node (node (lf 7259959083209862) (lf 204075) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 31856089771) (lf 27686640656) (lf 31856089771) (lf 31856089771)) (node (lf 50690208) (lf 30112006196) (lf 50690208) (lf 50690208)) (node (lf 15491735330976) (lf 7330462296989704) (lf 15491735330976) (lf 15491735330976))) (node (node (lf 28635900549) (lf 221525) (lf 28635900549) (lf 28635900549)) (node (lf 6589010449) (lf 47212572) (lf 6589010449) (lf 6589010449)) (node (lf 54368971) (lf 27432884296) (lf 54368971) (lf 54368971)) (node (lf 31333388969) (lf 7331287736023054) (lf 31333388969) (lf 31333388969)))) (node (node (node (lf 18094597) (lf 64349909) (lf 11429459545124) (lf 18094597)) (node (lf 15414813339792) (lf 13424502794286) (lf 15414813339792) (lf 15414813339792)) (node (lf 16791892478100) (lf 14591658600488) (lf 16791892478100) (lf 16791892478100)) (node (lf 14390073069712) (lf 29982015556) (lf 14390073069712) (lf 14390073069712))) (node (node (lf 40705675) (lf 198925) (lf 8316454725253168) (lf 40705675)) (node (lf 6587435529) (lf 13213483677712) (lf 6587435529) (lf 6587435529)) (node (lf 11122667829094428) (lf 52516936) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 47643) (lf 16247776401468) (lf 47643) (lf 47643))) (node (node (lf 9575653213214728) (lf 214327) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 31859235469) (lf 14591654406168) (lf 31859235469) (lf 31859235469)) (node (lf 30789702341) (lf 8950598866604086) (lf 30789702341) (lf 30789702341)) (node (lf 118467) (lf 7331836686534664) (lf 118467) (lf 118467))) (node (node (lf 41758343) (lf 201065) (lf 41758343) (lf 41758343)) (node (lf 23801975441) (lf 55617564) (lf 23801975441) (lf 23801975441)) (node (lf 31863445189) (lf 30120394836) (lf 31863445189) (lf 31863445189)) (node (lf 62772907) (lf 11289873106964) (lf 62772907) (lf 62772907)))) (node (node (node (lf 10228231) (lf 64868023) (lf 12941289617444) (lf 10228231)) (node (lf 10280713976038404) (lf 13770116599866) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 33065624726) (lf 7260510164118568) (lf 33065624726) (lf 33065624726)) (node (lf 32941386389) (lf 16247770109988) (lf 32941386389) (lf 32941386389))) (node (node (lf 27560057477) (lf 211225) (lf 16243057784888) (lf 27560057477)) (node (lf 23800924809) (lf 11980312173584) (lf 23800924809) (lf 23800924809)) (node (lf 17062723127) (lf 8949360842271790) (lf 17062723127) (lf 17062723127)) (node (lf 128723) (lf 16799286225004) (lf 128723) (lf 128723))) (node (node (lf 28097979021) (lf 205119) (lf 28097979021) (lf 28097979021)) (node (lf 14914708015) (lf 7472301445513240) (lf 14914708015) (lf 14914708015)) (node (lf 60657287) (lf 7191380785926202) (lf 60657287) (lf 60657287)) (node (lf 30722629) (lf 12116139466764) (lf 30722629) (lf 30722629))) (node (node (lf 11015690987656) (lf 201607) (lf 11015690987656) (lf 11015690987656)) (node (lf 5516420955041973266) (lf 45169694) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 14919441935) (lf 15352396292104) (lf 14919441935) (lf 14919441935)) (node (lf 29152815) (lf 12939142133780) (lf 29152815) (lf 29152815)))) (node (node (node (lf 5509489161) (lf 17488499299514) (lf 22296424486) (lf 5509489161)) (node (lf 7394316839) (lf 15419385626688) (lf 7394316839) (lf 7394316839)) (node (lf 10981929802819608) (lf 27692932136) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 114393) (lf 29975149610) (lf 114393) (lf 114393))) (node (node (lf 23526186635) (lf 220447) (lf 8388199470112828) (lf 23526186635)) (node (lf 10492234942923786) (lf 8949356815739920) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5733016294024305694) (lf 7895478939196462) (lf 5733016294024305694) (lf 5733016294024305694)) (node (lf 49759) (lf 10188752431112) (lf 49759) (lf 49759))) (node (node (lf 47003283) (lf 216393) (lf 47003283) (lf 47003283)) (node (lf 23802500751) (lf 13216704909340) (lf 23802500751) (lf 23802500751)) (node (lf 31327621829) (lf 7895069038252096) (lf 31327621829) (lf 31327621829)) (node (lf 29150759) (lf 7331287467587596) (lf 29150759) (lf 29150759))) (node (node (lf 3899402765) (lf 42803216) (lf 3899402765) (lf 3899402765)) (node (lf 7664330261) (lf 8949358694788126) (lf 7664330261) (lf 7664330261)) (node (lf 10892384841) (lf 29967285260) (lf 10892384841) (lf 10892384841)) (node (lf 8953285932850350) (lf 12941583743014) (lf 8953285932850350) (lf 8953285932850350))))) (node (node (node (node (lf 75403) (lf 30729779) (lf 14318926078012) (lf 75403)) (node (lf 15277104901262) (lf 42810398) (lf 15277104901262) (lf 15277104901262)) (node (lf 25414690453) (lf 8951007962242078) (lf 25414690453) (lf 25414690453)) (node (lf 28105874121) (lf 15346493835284) (lf 28105874121) (lf 28105874121))) (node (node (lf 7048438653193348) (lf 201607) (lf 16240641866794) (lf 7048438653193348)) (node (lf 86569) (lf 58803808) (lf 86569) (lf 86569)) (node (lf 17205151229098) (lf 14043246008374) (lf 17205151229098) (lf 17205151229098)) (node (lf 59093717) (lf 29979867192) (lf 59093717) (lf 59093717))) (node (node (lf 10876100109) (lf 198961) (lf 10876100109) (lf 10876100109)) (node (lf 25412589197) (lf 34129116176) (lf 25412589197) (lf 25412589197)) (node (lf 99907) (lf 7260786921075766) (lf 99907) (lf 99907)) (node (lf 51747) (lf 18269892616) (lf 51747) (lf 51747))) (node (node (lf 14592727393412) (lf 217431) (lf 14592727393412) (lf 14592727393412)) (node (lf 8737018385) (lf 47737884) (lf 8737018385) (lf 8737018385)) (node (lf 105037) (lf 30117249096) (lf 105037) (lf 105037)) (node (lf 61182633) (lf 16374323248142) (lf 61182633) (lf 61182633)))) (node (node (node (lf 37032581) (lf 64334517) (lf 6274934884556836) (lf 37032581)) (node (lf 18979) (lf 45696558) (lf 18979) (lf 18979)) (node (lf 7664854567) (lf 6556272961281064) (lf 7664854567) (lf 7664854567)) (node (lf 43603) (lf 32002359406) (lf 43603) (lf 43603))) (node (node (lf 72205) (lf 206093) (lf 16791473516594) (lf 72205)) (node (lf 14103628297) (lf 5921851526102032) (lf 14103628297) (lf 14103628297)) (node (lf 25416264365) (lf 17482441096270) (lf 25416264365) (lf 25416264365)) (node (lf 38427) (lf 29985120318) (lf 38427) (lf 38427))) (node (node (lf 28089589389) (lf 202041) (lf 28089589389) (lf 28089589389)) (node (lf 8316454742348940) (lf 6767377047903256) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 8036632798268098) (lf 8951011183467574) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120483) (lf 8317823746088968) (lf 120483) (lf 120483))) (node (node (lf 78361) (lf 203117) (lf 78361) (lf 78361)) (node (lf 12186746441872) (lf 6133646834028574) (lf 12186746441872) (lf 12186746441872)) (node (lf 31867642573) (lf 15343269451784) (lf 31867642573) (lf 31867642573)) (node (lf 121453) (lf 8596276678510612) (lf 121453) (lf 121453)))) (node (node (node (lf 43848327) (lf 64612584) (lf 8386821859342372) (lf 43848327)) (node (lf 30781297317) (lf 15419384053818) (lf 30781297317) (lf 30781297317)) (node (lf 8739122741) (lf 7260785042027560) (lf 8739122741) (lf 8739122741)) (node (lf 8600134121530516) (lf 15348109172774) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 14041895736452) (lf 220441) (lf 31972686904) (lf 14041895736452)) (node (lf 12117354301576) (lf 17477870353424) (lf 12117354301576) (lf 12117354301576)) (node (lf 8471211567) (lf 7471892081439790) (lf 8471211567) (lf 8471211567)) (node (lf 8811378329097370) (lf 6202088480577544) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 28097987217) (lf 215361) (lf 28097987217) (lf 28097987217)) (node (lf 14910510631) (lf 26883428376) (lf 14910510631) (lf 14910510631)) (node (lf 9816541705) (lf 8950874281383994) (lf 9816541705) (lf 9816541705)) (node (lf 64344805) (lf 16239308101644) (lf 64344805) (lf 64344805))) (node (node (lf 14864921995400) (lf 213375) (lf 14864921995400) (lf 14864921995400)) (node (lf 25146254995) (lf 6556271619103774) (lf 25146254995) (lf 25146254995)) (node (lf 6020685853485730830) (lf 15343538936844) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17074789935) (lf 8316450967156756) (lf 17074789935) (lf 17074789935)))) (node (node (node (lf 4757210232804084740) (lf 33355327) (lf 7331290957248550) (lf 4757210232804084740)) (node (lf 5299825134215644166) (lf 17480969944128) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 95803) (lf 34135407656) (lf 95803) (lf 95803)) (node (lf 108231) (lf 16385210637354) (lf 108231) (lf 108231))) (node (node (lf 27824824975) (lf 204069) (lf 16381571008574) (lf 27824824975)) (node (lf 31587130027) (lf 25002275856) (lf 31587130027) (lf 31587130027)) (node (lf 17071677) (lf 8951422426589230) (lf 17071677) (lf 17071677)) (node (lf 115423) (lf 12940772145160) (lf 115423) (lf 115423))) (node (node (lf 7121154581) (lf 211277) (lf 7121154581) (lf 7121154581)) (node (lf 32124526223) (lf 23398997020) (lf 32124526223) (lf 32124526223)) (node (lf 31329723081) (lf 8950875086690368) (lf 31329723081) (lf 31329723081)) (node (lf 61197991) (lf 14312462646284) (lf 61197991) (lf 61197991))) (node (node (lf 9998691925767188) (lf 13425302336536) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 15719492147) (lf 7260783699850270) (lf 15719492147) (lf 15719492147)) (node (lf 13040393801) (lf 16385202773004) (lf 13040393801) (lf 13040393801)) (node (lf 29153841) (lf 22858988586) (lf 29153841) (lf 29153841)))))) (node (node (node (node (node (lf 9735) (lf 55913) (lf 23932727346) (lf 9735)) (node (lf 10069198377858070) (lf 15419375140888) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 15719494197) (lf 7050089782607902) (lf 15719494197) (lf 15719494197)) (node (lf 21274129) (lf 15347297571854) (lf 21274129) (lf 21274129))) (node (node (lf 22722974343) (lf 34291182814) (lf 8387371883595814) (lf 22722974343)) (node (lf 31050257063) (lf 17481641819208) (lf 31050257063) (lf 31050257063)) (node (lf 8471209515) (lf 15416561811502) (lf 8471209515) (lf 8471209515)) (node (lf 114327) (lf 28366109744) (lf 114327) (lf 114327))) (node (node (lf 27824823943) (lf 202023) (lf 27824823943) (lf 27824823943)) (node (lf 8245948290520738) (lf 25807585296) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 17070649) (lf 25011713076) (lf 17070649) (lf 17070649)) (node (lf 12391577405141072) (lf 11425701448712) (lf 12391577405141072) (lf 12391577405141072))) (node (node (lf 4974933053048890372) (lf 215375) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 12118160657550) (lf 13217510218780) (lf 12118160657550) (lf 12118160657550)) (node (lf 7614145052117128) (lf 7895893671979072) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 60657319) (lf 16376747580430) (lf 60657319) (lf 60657319)))) (node (node (node (lf 6836920372497540) (lf 8813030826419378) (lf 27959271486) (lf 6836920372497540)) (node (lf 30241275537) (lf 51204136) (lf 30241275537) (lf 30241275537)) (node (lf 25414683285) (lf 34132786206) (lf 25414683285) (lf 25414683285)) (node (lf 30253883025) (lf 29973626916) (lf 30253883025) (lf 30253883025))) (node (node (lf 3938827) (lf 208131) (lf 23638601776) (lf 3938827)) (node (lf 7663276583) (lf 66684542) (lf 7663276583) (lf 7663276583)) (node (lf 96829) (lf 14181221833786) (lf 96829) (lf 96829)) (node (lf 115417) (lf 31733897272) (lf 115417) (lf 115417))) (node (node (lf 10876099081) (lf 199987) (lf 10876099081) (lf 10876099081)) (node (lf 31856089765) (lf 7188490004479000) (lf 31856089765) (lf 31856089765)) (node (lf 104131) (lf 7050093003833398) (lf 104131) (lf 104131)) (node (lf 118501) (lf 6909074462504968) (lf 118501) (lf 118501))) (node (node (lf 14433815) (lf 211297) (lf 14433815) (lf 14433815)) (node (lf 23802501801) (lf 14594320924700) (lf 23802501801) (lf 23802501801)) (node (lf 14649952781) (lf 30118297676) (lf 14649952781) (lf 14649952781)) (node (lf 29152811) (lf 12253580518420) (lf 29152811) (lf 29152811)))) (node (node (node (lf 43326085) (lf 130807) (lf 12254093272100) (lf 43326085)) (node (lf 85667) (lf 13218609922102) (lf 85667) (lf 85667)) (node (lf 5588619561984091174) (lf 7893279110618152) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 108179) (lf 29973573668) (lf 108179) (lf 108179))) (node (node (lf 9434638161548292) (lf 213265) (lf 8597929972496434) (lf 9434638161548292)) (node (lf 5335924988247820296) (lf 6555857423192080) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 25819441324) (lf 6767792317556782) (lf 25819441324) (lf 25819441324)) (node (lf 113355) (lf 15352412020804) (lf 113355) (lf 113355))) (node (node (lf 28093784719) (lf 219451) (lf 28093784719) (lf 28093784719)) (node (lf 8468586027) (lf 8949220450527256) (lf 8468586027) (lf 8468586027)) (node (lf 101959) (lf 34139077686) (lf 101959) (lf 101959)) (node (lf 28627557) (lf 8383657542163468) (lf 28627557) (lf 28627557))) (node (node (lf 5047131659050690568) (lf 199029) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 7933291059) (lf 22590017566) (lf 7933291059) (lf 7933291059)) (node (lf 8318658068976836) (lf 15347295998984) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 31871060140) (lf 8385995078131732) (lf 31871060140) (lf 31871060140)))) (node (node (node (lf 52252295) (lf 128635) (lf 6626366559638566) (lf 52252295)) (node (lf 30783392389) (lf 13769707917376) (lf 30783392389) (lf 30783392389)) (node (lf 7664849433) (lf 7261197358891048) (lf 7664849433) (lf 7664849433)) (node (lf 45591) (lf 15352404156454) (lf 45591) (lf 45591))) (node (node (lf 10615529999) (lf 218397) (lf 16380497263676) (lf 10615529999)) (node (lf 15966585309320) (lf 23391656976) (lf 15966585309320) (lf 15966585309320)) (node (lf 17062196767) (lf 7894516866514990) (lf 17062196767) (lf 17062196767)) (node (lf 24422989) (lf 8313150821636104) (lf 24422989) (lf 24422989))) (node (node (lf 7330465535301768) (lf 202053) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 14914706983) (lf 30104666136) (lf 14914706983) (lf 14914706983)) (node (lf 5911824443228325896) (lf 28502960186) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62245541) (lf 6626363069977612) (lf 62245541) (lf 62245541))) (node (node (lf 15480339) (lf 201089) (lf 15480339) (lf 15480339)) (node (lf 8527424343074466) (lf 8948808938970142) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 32132404879) (lf 15347297047564) (lf 32132404879) (lf 32132404879)) (node (lf 34288291503) (lf 12254120535076) (lf 34288291503) (lf 34288291503))))) (node (node (node (node (lf 75397) (lf 28615217) (lf 25274906680) (lf 75397)) (node (lf 21650814615) (lf 25812566044) (lf 21650814615) (lf 21650814615)) (node (lf 8201194005) (lf 7894514719031326) (lf 8201194005) (lf 8201194005)) (node (lf 25469517) (lf 15349713500174) (lf 25469517) (lf 25469517))) (node (node (lf 22722974341) (lf 65121) (lf 12942094397482) (lf 22722974341)) (node (lf 31052357287) (lf 17482178690124) (lf 31052357287) (lf 31052357287)) (node (lf 5660817894048289818) (lf 13218343845940) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8670640303869078) (lf 15352406777904) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 7259957204161670) (lf 197931) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 23801976485) (lf 26881331216) (lf 23801976485) (lf 23801976485)) (node (lf 25953657505) (lf 27427641396) (lf 25953657505) (lf 25953657505)) (node (lf 7931769028452512) (lf 7330049980126216) (lf 7931769028452512) (lf 7931769028452512))) (node (node (lf 24333593221) (lf 212309) (lf 24333593221) (lf 24333593221)) (node (lf 16378768215182) (lf 14591904996380) (lf 16378768215182) (lf 16378768215182)) (node (lf 8177645701662856) (lf 34141699136) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12673603213496360) (lf 6626775655276558) (lf 12673603213496360) (lf 12673603213496360)))) (node (node (node (lf 18092549) (lf 13096641922902068) (lf 16383194750032) (lf 18092549)) (node (lf 30249665177) (lf 88227) (lf 30249665177) (lf 30249665177)) (node (lf 12943601780884) (lf 12804952192040) (lf 12943601780884) (lf 12943601780884)) (node (lf 30253879953) (lf 58540088) (lf 30253879953) (lf 30253879953))) (node (node (lf 40704651) (lf 200969) (lf 6909079831214128) (lf 40704651)) (node (lf 14107824679) (lf 20438855696) (lf 14107824679) (lf 14107824679)) (node (lf 8740170269) (lf 17479756741690) (lf 8740170269) (lf 8740170269)) (node (lf 111257) (lf 14526165583932) (lf 111257) (lf 111257))) (node (node (lf 4902734445166467080) (lf 219445) (lf 4902734445166467080) (lf 4902734445166467080)) (node (lf 25412586125) (lf 22588444696) (lf 25412586125) (lf 25412586125)) (node (lf 5840189336398889988) (lf 8950049110786102) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 117411) (lf 8386818101245960) (lf 117411) (lf 117411))) (node (node (lf 48050839) (lf 220075) (lf 48050839) (lf 48050839)) (node (lf 23802499729) (lf 52465692) (lf 23802499729) (lf 23802499729)) (node (lf 5984586550283113484) (lf 30118821966) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62248619) (lf 16239310198804) (lf 62248619) (lf 62248619)))) (node (node (node (lf 51726981) (lf 64874167) (lf 12941289091108) (lf 51726981)) (node (lf 13569905189) (lf 17480967322678) (lf 13569905189) (lf 13569905189)) (node (lf 33199842983) (lf 24203257896) (lf 33199842983) (lf 33199842983)) (node (lf 6128138514200037396) (lf 15350793013284) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 23257750149) (lf 212243) (lf 13494268229688) (lf 23257750149)) (node (lf 23800925833) (lf 7892863572529168) (lf 23800925833) (lf 23800925833)) (node (lf 17062723131) (lf 6767929756511278) (lf 17062723131) (lf 17062723131)) (node (lf 128735) (lf 16248993536104) (lf 128735) (lf 128735))) (node (node (lf 28089588361) (lf 197951) (lf 28089588361) (lf 28089588361)) (node (lf 6589009423) (lf 6768201681630232) (lf 6589009423) (lf 6589009423)) (node (lf 52792967) (lf 7894518477127738) (lf 52792967) (lf 52792967)) (node (lf 30726757) (lf 10189289302028) (lf 30726757) (lf 30726757))) (node (node (lf 21649239689) (lf 203659) (lf 21649239689) (lf 21649239689)) (node (lf 5514450355327091730) (lf 12530071661598) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8318657665534092) (lf 15349711927304) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 31869474988) (lf 12939141607444) (lf 31869474988) (lf 31869474988)))) (node (node (node (lf 9802355207) (lf 66975419) (lf 8174891259944998) (lf 9802355207)) (node (lf 8034428933981316) (lf 14594341644352) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8739115545) (lf 26887622696) (lf 8739115545) (lf 8739115545)) (node (lf 60951) (lf 15348110221354) (lf 60951) (lf 60951))) (node (node (lf 4866635141830415366) (lf 215327) (lf 8317006091683900) (lf 4866635141830415366)) (node (lf 10488934797427722) (lf 6767925729979408) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 17062190623) (lf 27426068526) (lf 17062190623) (lf 17062190623)) (node (lf 59095757) (lf 11015016163336) (lf 59095757) (lf 59095757))) (node (node (lf 40708755) (lf 211273) (lf 40708755) (lf 40708755)) (node (lf 5444222897855681550) (lf 14039999593500) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 27030030985) (lf 7191381591232576) (lf 27030030985) (lf 27030030985)) (node (lf 118375) (lf 12938067865612) (lf 118375) (lf 118375))) (node (node (lf 49100435) (lf 13426105548816) (lf 49100435) (lf 49100435)) (node (lf 92725) (lf 7260508821941278) (lf 92725) (lf 92725)) (node (lf 8389164252632206) (lf 14525079255052) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16455422287022) (lf 15964972306468) (lf 16455422287022) (lf 16455422287022))))) (node (node (node (node (lf 75399) (lf 41521) (lf 31985818680) (lf 75399)) (node (lf 15277240431766) (lf 99868) (lf 15277240431766) (lf 15277240431766)) (node (lf 5552520258781471764) (lf 27421874206) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 13040390673) (lf 16247764342798) (lf 13040390673) (lf 13040390673))) (node (node (lf 27022144137) (lf 51572686912) (lf 8316453919946794) (lf 27022144137)) (node (lf 8104385361822854) (lf 55674452) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 25145726619) (lf 17478951435316) (lf 25145726619) (lf 25145726619)) (node (lf 25473609) (lf 16797529073712) (lf 25473609) (lf 25473609))) (node (node (lf 74257) (lf 207147) (lf 74257) (lf 74257)) (node (lf 25412589221) (lf 28491950096) (lf 25412589221) (lf 25412589221)) (node (lf 25953394848) (lf 34138553396) (lf 25953394848) (lf 25953394848)) (node (lf 52837) (lf 6626912288924680) (lf 52837) (lf 52837))) (node (node (lf 12389946041476) (lf 210263) (lf 12389946041476) (lf 12389946041476)) (node (lf 12869161) (lf 17478939338780) (lf 12869161) (lf 12869161)) (node (lf 61709003) (lf 27701320776) (lf 61709003) (lf 61709003)) (node (lf 61197001) (lf 8175712672446478) (lf 61197001) (lf 61197001)))) (node (node (node (lf 9710085) (lf 64349877) (lf 6626091413294116) (lf 9710085)) (node (lf 15418974878872) (lf 13217536180270) (lf 15418974878872) (lf 15418974878872)) (node (lf 16792832788628) (lf 45174824) (lf 16792832788628) (lf 16792832788628)) (node (lf 15421268400272) (lf 29985161296) (lf 15421268400272) (lf 15421268400272))) (node (node (lf 44899979) (lf 199949) (lf 8386823469955120) (lf 44899979)) (node (lf 14105727525) (lf 14175560022032) (lf 14105727525) (lf 14105727525)) (node (lf 21723960600604) (lf 53565516) (lf 21723960600604) (lf 21723960600604)) (node (lf 42571) (lf 16383604743228) (lf 42571) (lf 42571))) (node (node (lf 19499129481) (lf 219447) (lf 19499129481) (lf 19499129481)) (node (lf 6626779844921484) (lf 15416288133144) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 30791799493) (lf 27428165686) (lf 30791799493) (lf 30791799493)) (node (lf 118435) (lf 8176261622958088) (lf 118435) (lf 118435))) (node (node (lf 48053911) (lf 204137) (lf 48053911) (lf 48053911)) (node (lf 25950509713) (lf 58769436) (lf 25950509713) (lf 25950509713)) (node (lf 31863445133) (lf 8952252160589908) (lf 31863445133) (lf 31863445133)) (node (lf 65918635) (lf 6625951826855956) (lf 65918635) (lf 65918635)))) (node (node (node (lf 10231303) (lf 64875241) (lf 7331290688813092) (lf 10231303)) (node (lf 5263726380768838660) (lf 14044994508858) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 16929599868054) (lf 24471694376) (lf 16929599868054) (lf 16929599868054)) (node (lf 32939281045) (lf 16385209064484) (lf 32939281045) (lf 32939281045))) (node (node (lf 11839114384516) (lf 213273) (lf 16380497262648) (lf 11839114384516)) (node (lf 31319216805) (lf 12392629037072) (lf 31319216805) (lf 31319216805)) (node (lf 8740691487) (lf 6768204634420270) (lf 8740691487) (lf 8740691487)) (node (lf 128715) (lf 5005819820644360) (lf 128715) (lf 128715))) (node (node (lf 23798817417) (lf 209815) (lf 23798817417) (lf 23798817417)) (node (lf 14911036943) (lf 7894513913724952) (lf 14911036943) (lf 14911036943)) (node (lf 8106588688450694) (lf 7895068232945722) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 30722597) (lf 21511565324) (lf 30722597) (lf 30722597))) (node (node (lf 14864921996436) (lf 213919) (lf 14864921996436) (lf 14864921996436)) (node (lf 25146780339) (lf 17477874023454) (lf 25146780339) (lf 25146780339)) (node (lf 6020685853485732934) (lf 15972884860936) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 33349199) (lf 6909076073117716) (lf 33349199) (lf 33349199)))) (node (node (node (lf 9804456457) (lf 130687) (lf 15965226037286) (lf 9804456457)) (node (lf 6319001095) (lf 50364451) (lf 6319001095) (lf 6319001095)) (node (lf 10981448363298840) (lf 8951009304419368) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 111303) (lf 15352405205034) (lf 111303) (lf 111303))) (node (node (lf 27821153931) (lf 198949) (lf 8319479992864828) (lf 27821153931)) (node (lf 5372024291182003210) (lf 6768200607888400) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 98881) (lf 27694505006) (lf 98881) (lf 98881)) (node (lf 48719) (lf 7328538151626760) (lf 48719) (lf 48719))) (node (node (lf 7400970914441363) (lf 221513) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 32124526251) (lf 15415736553500) (lf 32124526251) (lf 32124526251)) (node (lf 28104297097) (lf 26893914176) (lf 28104297097) (lf 28104297097)) (node (lf 62771943) (lf 8175712404011020) (lf 62771943) (lf 62771943))) (node (node (lf 8194894349) (lf 51191824) (lf 8194894349) (lf 8194894349)) (node (lf 15718443571) (lf 6768202486936606) (lf 15718443571) (lf 15718443571)) (node (lf 13040393805) (lf 15350786721804) (lf 13040393805) (lf 13040393805)) (node (lf 29153897) (lf 22322117670) (lf 29153897) (lf 29153897))))) (node (node (node (node (lf 83595) (lf 65923827) (lf 15968193531964) (lf 83595)) (node (lf 21650813585) (lf 51199006) (lf 21650813585) (lf 21650813585)) (node (lf 32932981427) (lf 28495620126) (lf 32932981427) (lf 32932981427)) (node (lf 30253883085) (lf 15348104454164) (lf 30253883085) (lf 30253883085))) (node (node (lf 7048439726935172) (lf 201987) (lf 12255703884848) (lf 7048439726935172)) (node (lf 6587436581) (lf 58769475) (lf 6587436581) (lf 6587436581)) (node (lf 17205151229082) (lf 14593001826358) (lf 17205151229082) (lf 17205151229082)) (node (lf 56994505) (lf 58489912) (lf 56994505) (lf 56994505))) (node (node (lf 6581132809) (lf 201009) (lf 6581132809) (lf 6581132809)) (node (lf 31859235499) (lf 13214557419544) (lf 31859235499) (lf 31859235499)) (node (lf 35395) (lf 7471893155181622) (lf 35395) (lf 35395)) (node (lf 54887) (lf 14311925772296) (lf 54887) (lf 54887))) (node (node (lf 14592728181380) (lf 210267) (lf 14592728181380) (lf 14592728181380)) (node (lf 17064489) (lf 13219120837660) (lf 17064489) (lf 17064489)) (node (lf 10354461197) (lf 34143796296) (lf 10354461197) (lf 10354461197)) (node (lf 16042568028328) (lf 8387368662370318) (lf 16042568028328) (lf 16042568028328)))) (node (node (node (lf 39129733) (lf 16868812368052) (lf 12116654317604) (lf 39129733)) (node (lf 20003) (lf 51207214) (lf 20003) (lf 20003)) (node (lf 15986880051) (lf 6767379195386920) (lf 15986880051) (lf 15986880051)) (node (lf 42515) (lf 15346766466084) (lf 42515) (lf 42515))) (node (node (lf 3896777227) (lf 197903) (lf 12943168665650) (lf 3896777227)) (node (lf 7663276553) (lf 6766276462525456) (lf 7663276553) (lf 7663276553)) (node (lf 25953659565) (lf 15421662085204) (lf 25953659565) (lf 25953659565)) (node (lf 63003) (lf 31197024318) (lf 63003) (lf 63003))) (node (node (lf 21647138441) (lf 205113) (lf 21647138441) (lf 21647138441)) (node (lf 8316454338906252) (lf 7048852026711064) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 7473132551373956) (lf 28501911606) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124611) (lf 8388192490790920) (lf 124611) (lf 124611))) (node (node (lf 7656974857) (lf 209261) (lf 7656974857) (lf 7656974857)) (node (lf 13217941772432) (lf 6415121812836382) (lf 13217941772432) (lf 13217941772432)) (node (lf 31864494733) (lf 15343537888264) (lf 31864494733) (lf 31864494733)) (node (lf 25028547102796) (lf 6274245542300692) (lf 25028547102796) (lf 25028547102796)))) (node (node (node (lf 52236935) (lf 64612568) (lf 8597928093448228) (lf 52236935)) (node (lf 24337795717) (lf 48788515) (lf 24337795717) (lf 24337795717)) (node (lf 7664855593) (lf 7894103744345128) (lf 7664855593) (lf 7664855593)) (node (lf 8599858840176788) (lf 29974097958) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 14041896524420) (lf 211229) (lf 16383181627448) (lf 14041896524420)) (node (lf 15966585310372) (lf 6556269740055568) (lf 15966585310372) (lf 15966585310372)) (node (lf 8471211551) (lf 7894104549651502) (lf 8471211551) (lf 8471211551)) (node (lf 113245) (lf 6624300948789256) (lf 113245) (lf 113245))) (node (node (lf 6203464102779016) (lf 219457) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 8468059663) (lf 8950594840072216) (lf 8468059663) (lf 8468059663)) (node (lf 10890807817) (lf 7895480549809210) (lf 10890807817) (lf 10890807817)) (node (lf 61196997) (lf 16376747056140) (lf 61196997) (lf 61196997))) (node (node (lf 79387) (lf 215423) (lf 79387) (lf 79387)) (node (lf 32664021683) (lf 6767377853209630) (lf 32664021683) (lf 32664021683)) (node (lf 6020685853350202382) (lf 15344344246284) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 34288293583) (lf 8597925945964564) (lf 34288293583) (lf 34288293583)))) (node (node (node (lf 4758337232222555140) (lf 33349183) (lf 8175715893671974) (lf 4758337232222555140)) (node (lf 5299825683971458054) (lf 14045667956808) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 8471737907) (lf 12392904812590) (lf 8471737907) (lf 8471737907)) (node (lf 126675) (lf 15348380230704) (lf 126675) (lf 126675))) (node (node (lf 27829019279) (lf 207141) (lf 8390126299830352) (lf 27829019279)) (node (lf 25144153739) (lf 8949631693648912) (lf 25144153739) (lf 25144153739)) (node (lf 8740696625) (lf 30110433326) (lf 8740696625) (lf 8740696625)) (node (lf 114383) (lf 21510519816) (lf 114383) (lf 114383))) (node (node (lf 11416121877) (lf 212301) (lf 11416121877) (lf 11416121877)) (node (lf 23533014671) (lf 24204306460) (lf 23533014671) (lf 23533014671)) (node (lf 29180138121) (lf 7473268886903872) (lf 29180138121) (lf 29180138121)) (node (lf 64872167) (lf 6624851509913614) (lf 64872167) (lf 64872167))) (node (node (lf 9998691925767180) (lf 13216056901656) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 7126927893) (lf 7471889933956126) (lf 7126927893) (lf 7126927893)) (node (lf 21274185) (lf 16797519636492) (lf 21274185) (lf 21274185)) (node (lf 56937) (lf 23664291888) (lf 56937) (lf 56937)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aa8c96417570b0b49e3e21e847e40e8b9677b82d61e9924e44e920a492913249c853a16b9e763b98b1e23984f602b9e0227b8686776916b0a2877d2e5c2d212280962e59e7a3b384da13885ae1f788422169e7678c9e823a491692e8d20a4ea924d2e5c0960b49e3e1228b967718ba21f7884e210885a7949e327a0848640e8e9e45a84da394905a4e39132492936a1e888fa2419e1e05886154dac876798516b40e84864da9e3d2e8cb9677180960b49e3e12284e21348e563a28ec23b5859279d9e827858ba2787916a1fb880e78c9e520b8a2060ce832e0d78d460ed8a1e263516b7a0853a45a81ae0a89e0145acee600e815a776a1b648191324e391a60ce4ba30b4848a025a20e1348b967718162184875e8a94b972e58ba278780960b49e3e1f788422169e327a0848640e8e9e45aa2fa4dac53a16485ae7859e7621e905a4e39132481924a2c7800f00387a545ade3205e8f7a0b49e3e1229e6a0c38b4e45a84da16485ae785887a64e909622b8cf6430516b0b49e3e1228e4e3948ec21309e76619855e78586e6392c52e2f3c02a1844ba30548b96392884e7944b9705e8f7a02582d278f848a13884d23958ec23b68ed61649e6a7a08b4e0c399221fb9e3288190964308cf622c430f2e88d8e2e542d3122864e191864a1879e7a7949dc67878f4a054a2fe2f39e6a3b6830e137853a1d3859216b9e1678f9e763b9916a77b82d20ce8e8e2918c9232b9e8220390664e4939644e91424da937a3c78f7e2ac8b3a2a042d312082d20b89e32241887a17a92264e787e2494879d45ade3e7719e520fb880a5c286b2798430f2f39e6a3b6864e79e8646794864a771861e787a2fe0548f4a1f78e4a77b830e78c88467a08e9e7a09dee0548f4a120916a44c921e17a93672409e6145ed34a45e516b01883ee291916a4e3818e2ce8a8a469cc92419430f01883ee291815212089060b585ea487913245a91a6063830e2ce8c922a24e4b1f78f4a12088422169e327a089063a7903a17a921e44c938e4164bcf1929dc61879e1e054864e79e8f4a12086467948ea22d38bce4d99e3224185ea392921d4d9c06a28f88422119dee7a083ee325818e29892cf45c939e4b34bcf1929dc601a864e79e8b4e3a88a3e1919e521879e1e8bf81523d284821228bce1378e563b59e823df93764de9132450921e4b385ea29888fa2418c9678ca2d677b4bcf1929dc61939e7a2d38ea2191861e7878f4a122853a1d3859216b876a7859e3e79d8ee62f38e4b44c93763df4bcf79e9dc62d38ea22948a3e0548f4a1209e52481921e4d9a1b617985ea3929dda1ae88fa241903679f9e321f5802e00e82e20879dee2f383ee2028b965c962ff0548f4a120848a007805202784c60259e6a77b8a3e3a88b4e0fb818e45a917244c914248792ce17a8a6223e89063259e327a08ee341087d5133c09677b808e7718052007801a28f848a3948e563a28ec23b38ed61339e7679e9e822d38c9629892c64b391324509206487936645c8ee278784823d2815217a818e23e83ee2629e513b8c6121a186ee1ba86e679f9dda7858f463b880ae11f8e4a140903a21c87d278c62fb122809e3b684d98bdd39e47d62f33a9806e12c62ef0b8a2eb41089221f562db8b69dee8b9de3e20287ea2069e5278c9e82248a2e33b5a2df41087d600784e18b6c0961388e563b59e3e7a0880e1fb9e5278c89228b5c2e21f5545b51684e23b3a2d34049e798b3d16a4b1818e0c28a618b2c69e1a8a2c77769e7e05b8f9f3da86113e5cf963948f9d86dc48202b86b613e561b46282274ed91d5088c22200a8225585d61a30c8c16585561b86d96162fc961986dcc263039b217a1de8686d89fa8685e872808a0e8705e6f7948a0e78f562379b9e862d39dc9585d6222ff96158b0c0aa3b984f98afc16e3d786198aecf063d48fe94bad38a4ba62b77859e2a1a29e1d8accdfa3528c5e38762af37e8c8234e8d1d8aacdfa3538e218a9c16218981ad2bcc7028a84adb2bc8ada34762a33da8fdd745dd1a7458d1d6f9dbe66fa8d1d8a7e28a3f5629b43990e23a1629788d843a8a4c3d60134b1f3b984fd2c4cb1e33b8b118a3ca4632b8ed22a2628b3d98f6236e628735683b18a0cd5a0ed627f4eb931d89ecdd232783f689dd32289cd3a2471626f37283f6383a26b47093ae4d462672c88b55898c45e5b5625f3528dfa311a2523638e19896cdfe2a58b2a30e8bd9895c5f21d38719894ca9637e8c462f6624f4379111892cdda60f624737e8c523778e19890d0de41287d588fcf6a1864fe73998e724128fde4464fe33f98e623f8623b47593b646a53c735783b524ed1e64d793c50eec3c625689190eac3ba33d83a924dc93a36d893588dc3620f4843988cc70a14d622f1d18c26061826188acdf60f0a21d889c3da10b622328f8c2a3078a59887c9a6886c34e103621779f9e7a3fe9e29884c15e0598db9883ce7a3948096138620b12086c224085e1881c2e21f4620311e84a9) (ReplayFast.packedGroup 6 0x7a089222039e518d2c48278787de122a32e3b3863613544cf1f784ce122a32e3b384d613786620259e528bae2ea77b62cf79e82d278a8ec28b36347122809e3b684dd8d0ce9e2d38f7d133c4ce78c9e3e1f88ca68cfde52198a32d8cad142483545b12284e23b69e6a3b39e7a0b49e2a771830e2d39459329c7de12287ea1fb9dee3299e818b5de3e1f7848a1f887ea1fb9e5277b9e8218b8ca70258ed61384b133298cae3478b12031ca4a0318bd23c08aad133c7de0b49e2a12284ce77b80968b584e28b4cec23b3a2d279d63273d285e18b5de3e8b584ce77b87de0b49e2a122a32688190427a0880e794866225d9e7a79889fe4049e761669e162209a598c9e32678784ce77b82e2025853a1f782d278a88728caa306487913249ca32e1989e5228288f20de832d8cecf8a8cdcf563d68db98ccd01a79e632f79e8b970b48b958cade1e8ca9e298b5c4ce77b82e21f7848a3b89e8278f880e79486628b59e798cac68e79862d70b8848a1f590461f280960b49e2a8b5832e0d788b18c9c4ce77b82e21f7848a18b9e528c9a3233b8a3218c9c62e79484ba24c892e17f86028c990428c8632779487de32aa3237a0880e78f4cab122a2060b880966e99baa1488a4e36e8caa0ce45233a1804e1488e8601390aa0dc88b1133c4ce787a2e618b9e528bac80a78f62e712287de8b944cf1f784ce21ca2ea8c89e822069e3d8c8c48a3b59042138801e1f444cf133a2eb8ba9e3d8c1c79e1789dc63d2866679e62eb0b4880a79486628b6cb9679e62d7166a2cf4049e752e5d01a78a44cf78f881a1339e811e7c15217744cf14e87de0b49e2a1228ed641084e20098052023809e7719e6a0548a3e798868e177921e488913244e920a1339e161669e763a5a2ce4048b3a8b544cf28f84f638b8ede3baa2ce3a19e7e2d38f5279e42d312282d278f8b9677b879e1f787ea8b6881a1339e327879e8214e859216b90421208ed67859e761388ee6007808e3b887d277188fa21c9e628c384f68c5a2df4828b1f4ea92211e7de622c7a30616484ce8b7879d392c59212286e68ba84da3938e52392630716484ce0b4848a12084867879e321b9a2ea1368e4e394852a1eb89698bac016006852e39886118b7c59213382d212288fa8839e1e1b9896a1828e5200684d9883c902243a2dd25ac6e618344cf0b4a2fa79a848a13584ce134479f2e59dee0b48b1e164a2fa79a879e7a08c963aa848a25a801a00a814a1368e4e3b3852e79e86861b99e1e3d285ee487913288362df78c8836794496b2e582d22c785928be9e6a1e79e8225a808e77b8c963aa807228f90664e691464b48a627808b3a0a881b15c0e306259496b2e59dee0b48b1e164a2fa78f848a771896a21c887678c883679489f25c08ece136801614986861b9a30a787496b7718b9677b82d22c785928be9e6a1e79e823258eaa78fa2de20d9e5227c83ee25a9296450939641962df77b9e823258eaa78c903a8c6924a4a9d1324e3905d1e7cb1e1648b9677b82d278f848a3b584da135808e21188527719e3279483ee0b588fe21d89f21e7924a44c92922584b1f2e59dee0b49e3e1229e1611f8b1e7a08ed679888824a99e5221484d6138853a16b801a007808e79d9dc63b9a2de8c384f6482913a488924e8c59e1e8c6a2ea78c631b0b5879d8c5c15217b8f423d28f8e79e630f1aca31a78762df23e8ee278c890e78786163d78f6a79e96fb3fb9e7d4a9de622c79e823b582d212292a623e88fe78c88468b752a712282d27859e628c39e1e8c69e3e27c888211f8b9677ba31677183ee5be86ee1ba9e7e7768eea02b850248391424a9a31f43f89e15bec48a79896fa8c6c6861b386ca8b1631778582d278f9e622208b1e7a08ed611f8b9677b848a023816213684e214e85ae2119e7678c8ee60b5879e493913a48284f61a186ce8c4c6123da9e7d8c3c2d278f9e6227c9e162208b1e7a08ed611f8b9677b848a1ac89028c29dc602384da138853a16b884679d9e323b982d613d8ba21e7630b0fb8152258a307177a2ff64e9291619cf5e3e34b1f7859e3e2c7970b2209e614e4ca460278eda2a0536f3ff9e7d45ace723e34e93291809e3b68a852c7de165c29e322e59dee0b49e3e122986614e85ae79d8e923b98b1e3248c9679a8a460278eda2a184e22ac88363c7936e451927e79b88e52c7de1661985ae79d8ee60b48e9214e847e8bf913248184f62c7868602b9dda45a927644e9392419516b78f88e627b916a78063033508cbd8bfce92883d38e41958672e59dee0b49e3e8be9e6a3aa8c966199e7688390658b5cf9679e620f1578ee611f938e4e4913244e920649d84f6239868627b8775619cb9677b82d28be9e6a325970a78c848a3b084da135808e20d9dc679483ee61957037719dee0fb970279a593b4e9921d619de523aa9e6e5c9d0664e591424a5896d3e4cf5e3e4570379e830e2d397015c2c47e2e59dee0b49e3e0b5903a21e87a649291324e3970a8be9e6a)) (q (ReplayFast.packedGroup 6 0x78a89fe1309e1e120a2b600384f646e92052e0c00a1794a0b4ea916d003de3e785970a00382d21309e1e78a8a0a0549dc6199a331282c4ce38f9e3e13082d28ad9e1e120853a12e9e2a179921e44c927279889fe239400f7858e3e13382d278f84c28ad9e1e120853a12e9e2a003808e77181521799e6248789fe22091b9003ce4213382d21728ec2130a2b67859e1e120853a12e848a13891762829e5220d8b8278c9dee00382d60029001282c48a13382d21728ec21388e3e130a2b67878482282a20e1784a0b0b49e2a78f8a0a45d84ce14e84ba48791bb44c9272239517778f970a785400f13082d28ad9e167878482133853a12e8e3e39085e6488922644e914278f920a494887a00384f1451cf4e79f513739c8fd9400c7a62e884f1130c2d278a9e3e13089fe79844c31309e61329cf5e88544c34519e3e133853a0b49e2a12284c244c92063299e1611f869a2208e3a13d84f23ba80ae8b14ca7400816205b8ca5400c4ce1669e7645182d278a848a404900279e9e7e3d787021844e471bf80c21848e6214d4ca777184ce1669e7645182d278a9dda0b186a608d913656a44c348e84c2133853a0b49e2a058816e7719dda1a982361d244c30b484c2329923a1338e4612f914614e82d278a848a18486861d2a21608b870606b9dda08d9dc5130c4ce39184c24519865391d1460b4848a39191763b084e202391ba1c1986688551bb77184ba0b49e2a77682c608d95ad45dce4613382d278a9e7617291371c0900279f4e4745184ce0b4848a3919e161669e7644d86123d78ca544dd14644d5157166902679d51470b4a2d944dc01a0589459419d13600450633b38f8d3a7d39e4a54e4712e82d278a848a8b298fd38ec68611f888213d84f23ba80ae79f87067764ca73daa2152a2cb862a24b9728f8eaa3258a612e0c48a025884e1384b6b2e08b6a36e465f4e9924918bd15646e44cf78f862e7948b967a082d278a8a0a3299dc68cb865e38c8e3a3aa9e6a8bea34618d9e1e1338152179921e44c92923919dee2108e9d391ddc679484ba0fb896d197e32e3b38ca677182d278a862e7948a0a2e59e8212e848a3a7906619784de18d884278784ce77b848205483ee018896e4a492964a691324509146487939645d85e60638e462ce90623248c9679a92a72918a89419cca677182d278a862e7948a0a2e59e8212e809e0259e6a77b83ee32597253a7e32e3b3862e2e5848a78c8e9e19784d602588653a7c4868cb82d278a862e7948a0a12e863678784ce3a7505f0338d1d3e4ceee3cf4ca70b49e2a18b9e5228284ba122808e19786321999e1e13384828b384de3299dee2109e323a7c9068c1a2fe2594ca718b9e52023865e1998b967a09e7a8b38e9e18c9e1e3d284821338f923248c9679a8a462a28b3a3df8ca64dd4f93023865e199863278784ce2e59e8218b9e5279e8e9e12084ba419938e329d13248793668c1465f0b49e2a122a2d2136462f2e59e820b49e2a1229ba6329884e77b9e3e18b808e19784da8be8ec279a9e7632585828c0986918bcca620d9e322139dee2e59e8212e9dc6018862e8be9e6a28f8eaa325905e2988b3a4a98b4e79e8ece3e452a7771862e8be9e6a2e59e823aa8ca62139dee32584ba20d9e3240e9e1e13392a6329883678c8486487a20e1e7505f40e92d2451939a417462f329884e77b883678c82d62e59e8240e848612e862e1989e1e1339e7a3d28152179922645092521eaa20f8839e61329c2d278aa2d22e59e828d19e6a3aa8a3e12284d6137862e1978662014809678784ce7719e7a77b84820548f4a2d38c961798a6248793a64b14b971228ed62e58ca6794885218b84d5329cb960b48ca68b6c6368b662e3030852d8b5d3aa48f537f79f9dda05ba23d4dade16149852a00a8e621864cab3be9e75329ced612e82d278a848a13584da21688460239dee78f9e3277183ee2828ca623f9e61329c486258929244c924a4daa3192e5ced612e82d278a848a78784821338b9613584da2168846214808e77b9e3e78c9e527718a0a241a3092e5c2d28b69e1e3b5848a1989e522e588fa2419e322118ee200784dd2e5c666771866279484ce787848212e82d278a8b962169dee78f8a0a8c244cf78782d278aa2b61a484ce0309dd92e5c66677186627949e1e1208ed612e82d278a848a13780160259dee1338a128c244cf78782d278a848a1a1a2b61a5852e3c19e7d12ec4ba13388fa1f7848a2e59e3e3299e324df9e822068ca94dfc48a8b84cab77b80960b884e239587d52e5de3e32a9e3212e84ce23e87de1228b9679e8662794880a2039dee7a082e23b84cab12e8caa1339e1e241a33d32ac62e7948caa8b59e31454d1524df4cab32a82e28ba4cab12e84ce23e87de122a32124bd3a648144bb1f7848a12084867879e328d29e3e8b984ba18b9e52202880e77b9e820b88ee241085fe180893224b8ca98b9de3e1219e321209e1e1f7848a8b99dee02582e21388e563b587d6) (ReplayFast.packedGroup 6 0x78288122059dee4da9e8125bc96e1959e7a297900e79d4a5f25b86227879e3e1259e628baa20a78586be297536b125a32d297e356776496f78f8a5e787800e782847a794880618a9e7a3a98626771806612c91ee4e992068c1896e0de800e782847a78f9e522018ea601984b247d939e4a591f24ea92761259e6e25988f623a88fa14e854221c9369297de3e297a2ea78553973d4867d297de3e0039e0a7948806125847a297939615d9e768d59dda79881561af97014e5de3e0039e0a201896e0dea33e47b91f24e993aa4879276663a34e1bd93958d3c4960039e0a11ea35e14a802e0308e663c187da7769e7e23e81563d386c617b4a5f78f800e7829e52201847a14e874e8cf91ee4e9921e2978f068d69e7e776a34b3d386c68d0c1561794a5f25b837a794853a78f800e78288068cf91f24ea9276663874e12585360309dda79881561af8a5d663de3e0039e0a201887223889f2798496f125896e787a342785a34e03086f28d29e528d78766663a35a14d634b8d4a349663e3528d09e168d386f225b9e1e78f800e7829e628829e5220189f2240998e1eb99ad8d4c4968d09e168d3a35679d80c21bc8caa25b9e1e78f800e782a35279488068d6853621c9e6227ca3218d6c0c232a9e3e0039e0a201a33e47b93a6487a3598d7ccaa78f800e78288068cf91ee4e9921e125852e8d6cf064e563571bc8efa168a2e132ade3e125800e782853a15d8caa14b635325b9e1e1949dc6054800e78280661959e7a3d28ea68d09e168d386f278f849611e84aa47b91f24e993aa487927617a88fa79889ba1b0899679f8f068b885a279da3528d58ee27a08816239635778f87de239635378f800e78282e277b88128c8634f25b9e1e776a34e1af9e618d3c96e78781568d3633f0039e0a11ea33d297c00e782847a79889021779226487939e4e991f629784a67718ea61969e798d3de3e0039e0a8d29e52201896e787847a798970327c89025c0634b25ba20a787634325b9e1e8ba9e3d38cc0ae1ad847a38c84fa38b8e3e129a2d25c24e3311e920648293a64ea91ee48884a638c97098bac00e782854211e9e621ac88828829e52201a2ea4e991ee8cfc4a646e84a23a99e822a29e79882c00e782847a195865279ea20a77162c7212a2c54a6d3824a663333bb8fd98cbc2e22128ee18c8c47a3a684a68c0c8e647c93aa49d570b05586b6179539b22097094dec90225951a73768cb9416d09640dcd563ce90c125bd0361899dc61889e5277b83ee18a9e7a0039e0a11e8ea60199e3e794880612c91f64e7929679b896d40dde3e0039e0a11e862a79e8ea61899dc60198622794880612ca30247d939e4de849640d884a7a0905a0b8800e782847a3a9806678f880612c91fa4e0939a46983318c2c47a15086ce13d63070039e0a1b99e16798854238e505b0039e0a3a9801a0269e6a2d38f7e3d08f4618686ee79f50370b88622794862a79e8626771a3020039e0a11e8ea60199e3e20184b247e93824e684961f58ee240d905a7a063030039e0a11e8ea60199e3e20184b247d939e4a588fa79889f225962cb05ba2c98bad20648797098b9c00e782847a4dd85de79f81561be9dd98b6ce3e14062d364e91ed8b3d34a4b562cb1ba86118b1ceae7a0620f2db8b8a36e620b3d28152297993a179586b022832d5c9c0ae140570b1ac890217885de38f800a140513b1a4815644e55ab1258e6239c8536516c02e1f6536705593654e5de7e79893773d3a2094d9c00e782936644e5003125868640092d300a803a14d8e661f650031a184964b4853600b80c21f69dda39c869240052d31a18e623c1861a79f8696787524b0039e0a014807601b9e6a77b8cae0b883392a2cec60039e0a014807601b806679a9dee7718a4632b8a8946ec47a3ab8822129517747d939e4a58965450d21e48185e21778e3e00284f944ec47a17750031869e1d297c1520039e0a0199e6211e91ee29785e61778e323d289028809e7a79486564e54a5f48991424948a5e785922244e920a47b800e7828066798800e782847a400a20238b84f62209e3d400c00e7828adb1509e3d297d2c647b800e7828066798900279d8efa45d9e322b687de46ea2024929e6a4dd9e7a4b49e6a14e9042297539778a856678f4a5f3ad8a3e3cf8ab22978c9241f537728f800e78291ee019a20214e93764b18f4a2d3a3422969e822ac938f3ae8f3d492c7de0039e0a4929e8278f881277b82e20268cae0ce524b003924a78252d37a0924b2059e3d46ec7de0039e0a3a28eae3ac9e8279a904241f8cae78f881277b4adb3be848e0039e0a11e9ba66ea84b21288e8a3ab8eb214e9e8279a8f3e42b8ada22680ca14c517747b800e782806611e890e44c84b238d916f1e8915721d9e3d44cc00e78290bb1f99e3d400d1ee0039e0a0198e9a880857678f44cf026a28d130d04288142d342e8cf2432400f00382d278a915613344bb0f883de013400f133853a78f9e16798888212e82d2))) (q (q (ReplayFast.packedGroup 6 0x23b9226487939e4e991f64a4889a1f48e564118f3e227cd56347489b27b88fa0039e0a11e87de25c9e5225881ae77180660fb84b28b19ded212de6225b9e3e125800e7829ba66ea889a22788e6212883a79489f264d9862233888215d96667859e763578efa14a85321bd80ce0329e7e347908e43f9965212c00e782896e798889a227884a7a08eae23987de17188fa78f847a77b886e01b892212c9e1e47b93a648788ee618985a26988ca5dd96560d5896b35783b123bde3e125800e782847a15085767859e763bea35614a9dda1a18156177484b2399e3e125800e782883e2129e5227c993661888ce22085765999e1679d8d5e0ec8efa0d68531239de3e125800e78284c2647991a2319855227c5c6798896e78f87ae2278a02647489f17187ae2269e6225b9e3e125800e7829baa20488162019dee7a09e528bb892a7878a02618854215d9e1679d889e8d5910e77699661af90fe64286f679f489b17188fa798896e78f84960039e0a11e9ba66ea853a2399e1e2269e16220a30e45093a647b88ee1eb88f620488162019dee7a09e52492892a24984aa24cceb23a99e6a79e809a2daa28d23dc00e782847a12984a23ab924a7a048ef78f8a0264d489b14e88e678785c623e9e3e125800e782847a1689e763a6889a1a185061bd9e7e3d385e2489939e47d84a61f784c3204881677b84c27a0489b0039e0a79d8e9a2399e1e1719e6225b9e3e11e9ba66ea88ee21c87c21eb889a2278a02647990a20488161af86c277b9e827769e7e4928b1212a91f24ea927623c837a0cd48ef23e9e6278f84960039e0a11e88ee14d8f0679f8f4e1b085e2642990248988ba4e791f612948ef7989e3e6ea80c20329dda1af990a64089f22699e525e5892610e48e71719e6225b9e3e125800e7829baa2488932794880627ca33e64791ee1eb93a664d9206220a306785990a27599661829e7e44686d63c2a2f1182cf063da8bce14d45c7798896e78f84960039baa29788ee14e88e617188f679489f28cf91ee4e9920649c994a5158902787a30625a860a64295aa00a801a05b89c6226a2965e95273297853a125a33e47b93a64879e3e27c800e23985c679d896e782875a4de9e7a49c9e1e24093766419e7e1af8f0677680c288c88728c8537b297853a8cf91f64e7929678f89f2598937a787566300388e61719e7625b849625a8f6a5be545b2879e0149ccf5e25a48f725b985d239c53a297896e78f84960039e0a1689e16220a30e49c8a0223948ef23b9e6225b9e3e125800e782847a23d854215da20a7859e76787a35677686be055945a79489f22409662177990623392221bd93aa79f92a28c7545b78f800e7828542785857679d8efa516896e8ba9e7a3ad8f3e355898a20f90bd516c496411889e516853123dde6225b88f67879702794985f6269e015c0c90261748f723d9e61432c00e782847a20f883a7a09dee3ab806e12b48f7297896e78f84960039e0a11e985623da30648193a647ba33e1289e6e79448f7614860a183a30e00a8e6214b9e1523bca5e79888ee79488f65c09e1e432a20b25b9e3e125800e782854215d9e1679d8efa88257031259e3e27c896e0039e0a11e9ba66ea8902617854215d9e1679d8efa8d59dda1af815664185de1bd922279f93aa4a8970221ca31d5c0c49614c802e03380ca1f68d5e4118d1d23dc8f612588ee7949e3e79889f20de8a5e25b853a1d6a33e47b91f24e993aa481921e49d88e25c088722209e1e78589024dd990679f86be3c1a2f3776998f030853523dc8ee7949e3e79889f2297896e652890278788f614e90cb8cf91ee47c93a64ea920649d970123dde3e27c896e125994a2409e1e0039e0a61888f6150860e7858e6288248f727c800e782986265285422409e161b99e1d23bde6225b9e3e0039e0a23b9e7a6639e1623d853a15d9e763ad8efa3cf90ca626ca1e26150cb12583aa8a082e220e835e1f248f778f896e6639e16280837a297849623d927e4e091fa4328a1e0ea82e220e87d645ace5645a50cb2978d5e43285a2626883e20e90be34683b1432c00e782847a79d90ca3a68a8a12b5e6f01b883a77b48f778f8a0223d598f0de8a5e25b9e3e125800e7828542220a30e663927311e927249f93a64e0920647e84f613c8e2e00084ad23bca5e798800e782847a3a988ee79da2ea79b927e4e091fa12962eb0039e0a297896e78f849611e853a1509e163bea356776a20a7878f4a05586be17992264e791f68bc9dee20e8989882c6e6182802a14b5e6f79888ee79d800e7828ea60de8a5e7989e3e125847a12991ee4e9920648797027878f4a66388722209e163be85a28d5852a77686868d0598f28088e15c0c37a2979e6225b9e3e1259baa8c1860a183802a006803a010816e39c8f6a1f69dda79f88720d786d6238a296641899a5e548ef78f800e78285763a9837a297896e11e84a647b91f24e993aa481921e49d88f623b89a226499068c9a3067874a5f78f800e) (ReplayFast.packedGroup 6 0x2269e7d248de621a184c278c800e782847a1bb86f61be9e1e7859dda23d888602b92268ca850123dc47a243a32523bde621a184c278c88768c18a02787890e278489b1398ff279e44e71399e762269e161bd936d226de621309e323b184e679d8a8a2269e521959866787890e1a1800e782847a221854a13d920648293a64ea91ee48884ae8c585ee1ff9dc6052815677b9dda022827606b44e72a284e6794889b1309e320039e0a1fc9e6223f868611e84b247b93a6481921e178889a7879e161ba88865c99dd9139cec62a29e621a184c278c800e782847a1958f8e3d79e1e24384e6771a316489939e47d90ba12c44e71958ec63e38f523d58f5e39e8e623e584c26e99baa2e18b8a88484e678585a242b90b23cf8b0e34580ce22a8531139de621309e32787890e1a1800e782847a13988861c7827606b808a77b87fe8c692564e0921248a88e7140800a17b484b0039e0a11e84a2129805201d806e0198ea63ab9e6a77b9dc679e9e822e1a28d130de6223d868623b9e162128a5e23991ee4e9921e4819e3e0039e0a1309e2a159847a2208e3a13d84f27878e3e2e048f700384c223b85ba785884a29788e647b93a6487920678f9e0a78a856611e88f6787a2b679889fe4e6896e79448f723d896277648f723b9e162128a5e23991ee4e9920678f800e78284c278a8566125847a1a78e3202b9e1e13e8eea79fa23e0589dc6285892123bde622128a5e23991f24ea923e47b93a64879e3e0039e0a1309e2a159849611e89fe27a8872400874a23b9dc608d9dda23d870a1bf9e7e7878f4e05485e523dc0c224a85ce14948ef78f800e78284c278a856621289ea21c900227f8a5e23991f24ea923e1d2822e47b93a6487849611e9baa23b88f656a81be7878b96794896e1738efa24a8536776801600ba34a1f69e7e3f68b1206c4b9723d9e1e1309e2a21289ea21c900229788e647b93a648784960039e0a11e89028d385de173815624a9dd923bc4c278a884a27a88724009e3e27f8a5e0039e0a15988e647c93aa48f874a2f39e1e2e59dda1c288ed2e5c22e2128a5e23991fe4d292d647b93a648784c278a9002125800e782847a6e99baa4d9815679485e63d29e7a19a81b62ce8b8a2e19e6a2e581ae00ea21241287d92e5c00e78280762128496007808a1f29dee20f8b967a04bcf21284c212587022daa215248c84a2979e3e0039e0a1309e2a15989212dacf5e058864218549eb1309e2a78f89fe0039e0a159884a297a302239496f614987225f987d23dde3e1309e2a27f884a297800e782856623d8962776896e0589dc6248c23623989221d2496f21284c2125a23e3298619258c84a130849605ba2be88fa215248e2d647c48f721284c278a84961aa86a64df484b78f800e78284c278a88fa79889fe23d9e1e2489e52201917621249332208eea8c2492b3be998d23dde3e1309e2a79889fe23e800e7828566125847a1a388f624a9e5221291ee47c93a64ea921e4a7914248f85de1789e161d2814a0558f423c1822e776870a0308fda88c821643b887210189e924ade621309e2a1a3800e7829e3e27f88fa159847a6e99baa24a892624c88e647b91f24e993aa487923e1e7a3261d29dc679e822e883866a06d49331309e2a0039e0a78f856611e9ba66ea87de204881677b9e82492893212a91ee4e9921e1e7a3261789dc679e8f42883866a3b18f9924cc00e7829ba66ea893123dc4c223bde2a4029e7d239c84a7949e3e0039e0a1309e2a15990ca23d484b78f800e78284c278a8566201a33d171c83e0b441bf12592d106dc1b600681bd130de3e0039e0a21284c2201945a79444c317184c21eb887221289ee798896e78f84960039e0a23998561d698fe8c39e16168a32279d48e717184c21eb887221288fa798896e78f84960039e0a11e854215d9e1679da35677688e61a186e61bd9e1e79f815623b85de4aa938248a48ef27ba31d239de3e0039e0a1509e161258caa63f802a1af86d68c49e1d226c6861b9a2e678744c321289ee17188fa25b889a14e88e613087de25c9e528cf89623a791f5130c4c25bf48e7212889a1dc875a14e85c6798896e78f84960039e0a6ea88ee771806623984c264695ae63f888206189d62749e16648992e5e690de0f68b121f4803a0b9a23610b8e4628789412c4c49639990463f985362ca80c20338bd9130de3e125800e1309e0923bc8ee212889a1dc875a14e85c623e9e6225b9e3e125800e782847a8a981ae787802a00e814a0569dda1af990217788824899e164e785a214d91f679d8e663a687d21f784a523bc84a226875a14e85c6798896e01488e6007801678f84960039e0a1f48e6641085367a09e16205888264648e727b88fa0039e0a11e87de25c84a245d9e51226c84a27b85c623e896e22688e61f7897279491768cf48e778f84960039e0a1309855226c8fa25b9e3e125800e7829ba66ea854215d9e1679d8efa14a85321b98762005802a00b80ce0329e1e)) (q (ReplayFast.packedGroup 6 0xe093664de472747587264ed92b228652534e792514a1d1c65be83813f9cfe64a1635b42590c58d4d0d22709909130ce0613041a3068804d8d3cc7a327634306183fd8cfcdd28cbc2fe3e7631f2e592b58c6d2e64e891918c5c0f68c4ca922b452334e292321b8630f4c1918978ccdd678c62b3116a2b1390cdd2390630b35790bd8c1d0c63bd8d1d8c0c30a39062f342390bd8bbca562b262eb0c283f9225d1de49a8895452c0124d291498b9c3460e2621b37d89da88644e738084e58b7cdf6274a2198b6cb9646362d74ba91b5466d2c246662c70e096fa46453074ed9305481ceee3f5439712492050e0c39633383818adc9d679e594b37e8446652628f35f8d660fe62735be92b932ccc8232c62270618bf609848e732088e5885c9a228653874e29385883ccf634690bd882c1f611d591b34a99197a0e1022d29ec5079c356381843e10a83b60eb81e60c49dd948dd2c248d5e7b13a889579dd38a48c5e6f0bf83f932ecc8232e5e6b4d9838946ccdd606191b289c83f50c6c32a0c6804d798ce060db83da10e5e3f0f1895a0be83f978cc1860fd48a737e84e5228c8a234688a578ac3463e75e1f0d78d460eb5e173648d9624f51473819145782cdfa6525e03049a281776c116041804d771c3ca6e9c8922469267499998f4eb9285659cc7a2958c99498d3b6498594b3548e2164dcfc264b532f4ed932e338592f42690a23a159231fc9fd14f0d3c24c4d38a4c4591f03b8391646c2fe0e2510f38190de614910d642c78e0ee4cbb0c98cb963fc1fa896589b3be8f3d61cd09642f58671d88a25618ccda0e1585f03b8385135cec2135585b381a225615cd2e30b8e0d614cd0a346a2255e9c1fe89651a732091a547ad2c247a579b807a04a2059fd55ddcdde3168e1d5c9d1de5c0c89249ad3a249a56ff4d596fb4e891b1599d0924228e85598cce246a93b64cb5657380842e36d910d56bc34a26f95ad488cdea0f28e0e4d393b60d189c6488524b49291d556bcd3237a83ca4c8840d56ad0da4358e85516c6c685b511b38090de44654573208de232e53b33208cb932cca6632c539b3ad8f8d4dfcc8232c47cb0b887c94dec3c625583f94dbc3fa4d9cb9646b535f0f083462b6840d4c8e23a0e241470d19131050c14200581454c7ceee4b5ceb63cf52d33f08fce3a152bf41b90763a152ab0bf8e4331e8e414a8d0c63ae907d4a4c7ae24d52771e3a17d49cc7ae24f525735783ad493c8c2224524b4ed934d488d1d6103521f381836e10b4cab3578ca9473d35e47383f9484c3d607984293e7cd2a31e8f9d483d35e4af52073d7861147dd3b64ec51c308c83f545bd0960db91571eb88a9451c36e88951432a58b1944ccdf626683ca10350cb1d88a3142ecad6412d31e4eb92e138dcd5e38d50034e893213f9d3ae4ee4f9f328838a3e6d31e4eb91ad3c3d0de3a7d08e3a2ce024434e474c793ae4764e433288e3b4c893a247183f938dc4420d583ad38bceee4424cab0d783ad329c1ca0994bcf32090728a28e852e8d35e4794b974eb91c12e2c35e2e0d0a622a4b130f0a22a2b6c3fa2a2d1d64ed91bd297c35688949eb42389e341e896f35090bd258cd3238344ab01d84a9239cde22998cb5226c1621c08f9d212cf0e3c28d1d17bcf6a3f644e743784c3429910d0bace7239e82ea1f544af39e8e6202e852d127c4ae1279e2a79884c278c800e7829e3e21d856627fa30221244af130913278c449f79886861309e320039e0a11e849e7a088023ab903a139890e78786ea1b986ee7769e1679f80ae2218eea140920648293a64ea91ee49387a60018ada12b44e71309e321279e8240e800e7828802798868611e84e678788e678586f22269dda05585ee489939e494916d239c4e678784c278c849e7a0903a0039e0a2009e621a1847a22187a24959382484922a2589dda1be9e7e3d38eea239496305580ae8b685ed139c4c278c849e7a0903a0039e0a2009e621a1847a1ba86e61bb9dda7859e7e22180ae3ba87a22e88501127c00e78289621398e8a3a99e7a12788ef18a9865127c9621399e621a184c278c800e7829e1e24388ee77686f2785896e22192264e7849d25bde621309e32243800e78289621a1847a178449f38d8e2e11e920e49484f612787a123bde621309e32787890e25b9e7e0039e0a258868611e815617b9226488939e4ea9e3e48392a243f88ed25bc9621398e2e79886861309e320039e0a11e86ee1bd86fa7879e16776890e22180ae05585028b785ed258de621a184c278c800e782847a38f889a78588862589e7e1bb86fa7879dda24380ae055850248293aa48885dd258cf423d38f467879e7a18a89233b18f8d226c6e61bd914678744e779884c278c84e64559e621a184c278c800e782847a2269e7e1bb86f61be9e1e7859dda24380ae05585ee489939e4838ada13c489b3909e621a184c278c800e782847a3ba9e161b986f27879dda243815617b92264e7925242e87a1139c4e679e8922) (ReplayFast.packedGroup 6 0x373a2669028c9993ed1be089930692be4ae10264f78898ffa2d763ff31e8df60d3a21a476a3fe4774a7b3b48a7993cca962f564ef0f083f993ac7068a864e7043835a25a64e334683ad937c1ca10464db2a4a3bd082c43a080c202082804d1e9c0c21e964d74928e0d934c1220ea64cf04883b5413c7c641364cb33b8d160ec64c73cc8e85930ceda4a9628704ba28592fcd1a0ed64bb0d583b592ce4b232864b78d3a4b389f935238364af3368bb192ac9be0f2a3b5929cd7a102570b34e9709928c0ba16f649f2e583f5926cdde8aa56ff5bfa3b9925cd122f864932948b5542eca5637390ba8d3648f2739379922d05232864870248a81920c34607283865be939d91fcd1a10b647b2a481ca91e939d8f3e3ce328647b4838ad1618cad62b48c9661864773528e2191cc36e2e0646f36b8b9d29bcd3e41c8a6e4df646b02c8135919c136918c02e0cb645f4378e89916d31247864578c98b15914cb8e0248a85913cf9a0e0644b2cb8e85911d09e1ed904d910cce24ba8ad190fc3da10e643b00e832d90dcfd22f7504b2b5904a32663f70d9a3f54e7d1de4c3939d90cccda2b3642f2a58bd990ac08629f642733d8439908cec6430641f2cb8db9906cd162f664173538e19904c3460f084098e7c12a3558f3a8e7640f4f08bad2d4ca568d38b52902d3024c963673738a568d9a34d901c362013640336c8be14efd2f24ef91018ffe27e4bc8aba8d363fb3c590c18fdc7b20bb63f33b48a818fbcfb62ee63eb3538e298f9cd7a2ec63e3330939221b630337582fe6468a568c063df4298e898f6cd4a38663d73af8a818f4cfee2eb63cf3e683858f2c50622c63c73768d3a38663c30278eda13863bf2c88bad8eecdca8ec63a31eb88a18e6d37e4ec832a2a0632734490c58c8cb2a2f663033e6a34d8b0c50622862b73558f3a2c5a29734490c189ecb6636e626f3778e19898cfae2eb62333af8a7945cd13e45c585742590c15c2cdda38853b7233a3994ebc07e0218cb54eac3724e9c0be3474a7329c937d4e8cb522eb93064be4bcf41a8bcd4e7cdee8e8538b374a3014d7cdf64d752ab37492a94e0c5768c85373381a2954d2cc7a89e4deb37aa26d4d1d0868ad522334c922120ac82620a534337a985512aceb212a447f11f9709182c492182533f158a2c11e7c4821e7533b120a3254cdc446898441337d841113cc47e13c47a7123a231121c4861e947a312187a11eac4861ea44fb11f84f9140c47e14044f711f84f5179c48217945df12085dd17ac48217a45e312085e1296ca3e2964a6328f8a61129c47a12944b311e84b12eccdee2ec4ca331e8ca1326cc7a326441b37d8419102cdf6102441737d8415440cdf24404bbf37b8bbd2eecdee2ee4baf37b8bad2edcdee2ed44a311e84a144fd39e44f527b4e792792c9d3aa2c950674ea90654b2d3aa4b251f34ea91f14c0d38a4c051974e291954bcd3a24bc42db4e882d9486d3a2486525b4e892594bdd3ae4bd514f4eb914d4bfd3ae4bf53334ed93314a0d3b64a052af4ab93714b6d2ae4b651874d29185458d34a458527f4e0927d4a7d3a64a7517f4e9917d360d34636053334cf8d814bdd3423604ce34ce8ce14bcd33633851a34cc8ce12c9d2f22c9519f4bd8b250b6d1a20b6514f46782d9004d14e004513f44f801113fc47e13f63b70d3840f37d840d8eccd32383cdea3834cb334f8de232c63af0d5842d887cdf68874e2f3808e2d5ddcdfa5dd635b357a3591f2c4961f2492b12389298d2c4828d262cb124a2c98b8c48e8b8489b12488998afc4928af4ee31258ee12bccf062bc624f380a24d890c496890623f124a23d138c48a13844df12284dd29eca4629e4a872918a85413cc8a41342ef32382ed136c48a13644d312284d114cc48e14c45371238535389cdfa3894e2337e8e21387cdfa3874e1b37e8e1914bc48e14b452b1238529149c48e1494cc33208cc132dcc8232d4cbf3208cbd2cdca4e2cd4a7f2918a7d2a0ca462a04bdb37f8bd938acdfa38a4aaf2928aad186c492186460f124860d185c492185461312486112f7cdfe2f74bd737f8bd52f8cdfe2f8510b3809109444ce0244447d712587d51f6c4961f647d312587d11f3c4961f36207125a2058eac35e4f14437381843510ace0610a442f381842d10cce0610c511738091158dfcd4a8df4b6b1248b698d5c48e8d54e4b1878e49891cd4a8916237381a23510ece0610e63a72a68d1d8e8c40a35e8bb18e7ca963128b198e6c34a258cd3237a83925bf89618e5cb2a2e6639301e81318e3c2b20504e2f4288e2d8e2cdfe2a58d1d20ac81a20aa09d8e1d98e476521338192118e0cae6347637f37e8dde3148e1d8ded08e431637741482d18dccec23cf636f0d783b18dad05242f63674128ac98d8d36e0e0635f3778c3e2e34a5f37e8446297537b37d834610352e737482fe4de52c32fea311135c48a135520f4e892e5327cc7a0bf937a89d8c9d479d1e64838a19474d2c247451d737482fe)))) (q (q (q (ReplayFast.packedGroup 6 0xb7816a013673b3318cda383924a1036737183861a05886819cccf32430672f425835e9cad0c20eca7270218ebe2bd8a819c8c63202381b99c7c2960ac8b919c6c4ea275a0e99c5c7523f667131bb86119c3c752289670b3daa5999c1cbda3f767030ae8a299bfc86e0b887d99bec9ee1db845605f66f71ac85e19bcc01600b83319bbc54a155a0819bac42205a82159b9cb7e31b66e30e881319b7cece13666db1d98a2592ccd2292c613784d890e23fa12984de1c6241a1359b5d19a4d866d3110842d9b3c70214a66cb92aa48b348a4899b1c95a4e266c306182699afc76e28966bb30f8e1996de5b647666b746b8b960fc66b31bb925d9abdfee21ea021497cf6a18351cf80887e67f64d6b0d2882f34c9e691e9c82e473925d100cf061e943f30fc8d6a10066ab026804d9a9cbb69a8cd6238350a3444911642895a99a7c0929a6c15a06c6697025809e32d669339a8e763f74d6f35b8bad9a3d1e24c491de37d81ca2a492f235b8bb1927d1da0618dd6927668b2a492f19a1cd9236589419a0c186306825999fcc7231b88e734f88e57b6cc260619ed97b5ded60fba15999ec9d69036677022809232d640f3ee8a922c8a40e44066734c48ce18a4e65610d84320daa291046d92e445410b046810a013666f056821d99ad6fe646666756a99373a2993644466631128a2d2e3cdae2e3665f3b48e85996c3da10c41f32a981f22f663878e18919995c3d20d8842d948e52229640130608011994d6961e396a179ac2fa3729e6a78f664f2f28c6d992c07a06c66472c88bb5990c5f224d640736b91118f4c36a90162633058b222a4a2612d4cc162c8a3d22d4663f07d8431986cdde986663b0619e9198dc2fe34a83c24c866333138e2598bdb5a3ed99f998ac1f610d647f91f8e22989ccf233d965591fcd96364a47e3a266233528c5e38a644337b8a92910632f374834a8cb661f0f09379986cc5a3896617084843149bcba249b6613074a60f9698419940cdce295a5014c8c34e4c8a3b5920ca92920660b3648e89981ccf638865f397c9ad5980c0963b584e197fe5fa97f89de27297d597fd7b6273999997ee5f627089da5ee65f727489ba275980978acdc278a65f326f984997bc3464c8937997ac09a4a965e73738b228d9900e2d453bf3eb8a924ef648303ba4812b8cafa2b88d1d978cef63bc8d1d977cdc232865db30590b9975cdce2d7a40a32865d30d28389973da7e60f89da6dc65cb295a34d0e5c6420e565c717c8941970c7661a065bf1808e85499c34a1e389c2421a35249988912c7cb1e48f65939648b09967c2fa9675e1725c87ae78565b72e583fd96cd36e0e1590327689de640648b492a5790cfc0ea0e043370cf801e0cd417f05f99818ffc7c61eb907d3cdc01a04d417f59c99625c18f3611497aa05f846256d91c2414994f3539871470c3460f08d2a0bf8dd28f38ca24c6932a08991d24708409391c40e3918ca105fd672114846205f8d2a0bf8dd256d97aa65083c20d1908688691da4778b965be83f60e181868ff996e891996956ccb960fe417f353998a34a82fe3748f0e423817e92290bd05fd31a089817e5eaa4aa650417f5e8993256c83c20d1840a072994d004c18605f8a5a4b6801194ec08e06b566b1dc8a254a8c7360994f3766096723cd966a94e92a266165832f28c714a8d096658911e662945e51897aa44584c2112836e36d90d656d88b210e92a230d81c21c28d5695e991265a93621cd80ee960653b3cd966a5c199860bf8dd265899425ea834a11295b630da57a4d4935689f96fa328838641480ee94e8d5665a65ab3da870218450633d790613cdd9825c1840611a966a59c996296aa5ae96d99864258e8a43582fe37483c251794624a88d5665a8c2a95e8f3696c935196ecefa0dc852d96dc4e696b65b32e587620fe894e28965ab96a8f0e96bd98a447998596ad942661834696aa4aa65665ab0bf8dd247691de089a27e5be934e328a34e0e1991a8ee905229480d6233986e30aa2b665a65a79168bb9968cd8e386659f2308389966c162184659749891a9964c0864a9658f2938db9962c1d2102658703c8265960d19a099654f277a54d95fca920738bb995ecdc238365773cc82d14a8d0a695992a28bc65731cd81c6099594f954a4aa641994e95bcfd2445656b089a4a9959d0968bc90c63a2911641da5633bb95a9957d08e956ce8a445a2f2955d0c643690d63bb8eba3a16553274a54f0718415952d5aa442654733d8cf245565430f2a53f27184113cdd95a48899113cacf2a3cd8e8594ed986447a2f266265371d6986d94cd0a63f2997d94bc7ae437893d929c1ca9298bb594acf3a43146071818941923c1ca102597f56a8e8959bc3ca923566b59b966a34c997d59bcd2a348966d949c0ea4ed65234b69201947cfca3ef8e85946ceca2a065173468e89944ca560c29349943c30a8d9420701383d60818429886c3c2886650b0f0840d941caae3476503326a40a2d864ff) (ReplayFast.packedGroup 6 0x50dce022ea9d1e50d89ce26f81ca71682a657a54373808e063eb97ea264a7c13fdce023818ff643f98093fdce027168ff650d81ca57689da57f543737f8e026b189da68e4ff70a98ff6747419f37f9be2067a79a62e958e2ea9c5a238c2a6747419f21c9d0a1f78dfe38088fe73f87b274089f2238837a50d89ce63b9452072804e06795a550dcdfa381978650d8a22013819e11a5be314c8efa3fb9d2166dc9ce5df537737f8e0214298fa3eb98e924cce0238197829ec98c5177c1621248e02186a23e3988e7239d9d2a1779cba9de9c121b5987a24c802e14487da97f9cfe23f99c524cc7de3428d0e14d887222a9d021ec89f2238804e01e808a6e4837e70f45df37f8e063ba86ce13e80a202b822a70442771c4a7a21f78dfe38082766f49d0a19c9cde240893247b892e64e937674a8fe21a185e21778e3e002815613e9c121c29cb924cc47a3418d0a3438cea12a84a246e9d1601b9d2e2e184ce70f42771c487de37f8e0609d99b676491ee24b993a6f889321b093768d2987a707876a088493324c8fee73c493376a987a1689ce224c9cb576ac6ce1b59cb68d59c0d61ece02381987a62589ce5de5be36f893766f3865a73d5d9311e84aa12884a6016806e3a68eae3a9a7de712865a6fb9b7a6efa6f66ff59b73808e061d3875248199b647b84a63a99be224098b762d978226d98c5712dbb27129daa764a6f732ba74166dcf4e1a1892e64ea34a4dd85e6707800a1bca7ee73152071d58dfe37e9bce1969cf63a98f4612992024548f7e2ce8ff631b9ced09dc7129e887de37f8e0266da6f609d9cf23a684a647b892e3f886fa70386861bd920672d4ffb02b84f909dc2760708e321afa7f21bd8ffa1969bc93fecffa3d29cd509dcdfe381a7d29fa867e70b82761be82219facdfe380865a6ee86fa3f867df767865a6fc5be375a865a6f867d33de8f4a9fc86861bd86fa3fe66f737f8e066fe9cfa7689d721968e9a2409da61298f4a47b993a17886861af9c32678c27608859b71c487de66d9bfa73e9d7219689027698f4a3a984a647b993a178a6f61af9cda8d59c3166dc7de37f8e023bba7ce3f88fd61a186f61be8f423fe9cf672d9c0e3a980ae12991ee24b84f22209ce13fecffa70b9c1e7028ea6240a6f68b484a53fec15638c85e673592263a9a2f612947139e88da23679bc63fe9c8266d99e21c49cae9f49c861d386521d586fa72589427269c06240a79a56367d39f3901a72a67cf3bb8dfe3808f523f547136789c8237f8da23678e027268712721874e1949c9625089026318fae62e47133e88dfe38187221c6871205680c29f48219678dc829f39c869fc9cae72686963d390fe28199e19f3e7f637f8e02194a7ce9f78fe272b67cf3438cea0a8829a0eda7cd9f7dc967208dfe38182229fa9c069f786c625195be2409c999fddc8237f8e0238189ee25fa7f61db87660888fe27019cae9fec6c69e795899fddc8237f8dfa3819c8619ca7f272b8f4e1a5a7f60889c060558b1e091a6e672867f71a58f4e37f8e0608b81922c7874a00281564909c068ca822a0309c7e9fbceea13e59e337f8e0237ea7ee08b81a62c79a0267c99e20558bee701827a72867f337f8e023f867ef37f8e060889c061a4a7e19fadc8237f8e060889c069f8a7e71af9c999f8cdfe3808e065f399f207295d166de7a27299bc666d902672167df3688d9e726a5fe25e894197fce02381a5fd66ddca6196900e72a55bf37f8e065ee99b607295bd9f6cf823a167d711c9c4d9f3cdfa381846e71367bb2859c8d3fee7a26f186421899caa721a7ba17e8ffa9f3520702b8ee613e4ffb37f8e023fe920672b67bb1899c861909caa9eea7cf1899c86190a7ce72a67cb37f8e029f267d309c9c4d9f3d01272967cb3da8f063fa67bb9eea7c737f8e023da8eee3fa67c39b698259efc29616e67bb3fe9cad9edc16e88f67b327698a19ebcdfe37e959a301959d9eac3b211b49473688d9e25167a312da7a2447a7a737e98f59cbd07a9cb67a338098f995ecd2295e49471eb89459e7cdfe381977a07298899e6cdfe381978207298b99e5c0b2086559737f8dfa567959a2fb95959e4e78e737864a6f3678f18786326f4678b3418d0a3438cea6f94b1f2c787499e1cf068b8678301984a19dfcdfa381822e11c9c799decdfe381816e03082299dbe76e7529d0215b9c8d9ddcd5e4316773202881282f676f9db9d2215d9c859dbc5661609ca55e8dd1273786c274a488f27289de5e8488b2238cde222676b3558d5e04f6767016a2019d8c0ce0308bd99d7cf5e18aa2c99d6c06688052db2bb93912c7cb1e17946131c18611459c0fe4b691659d5e7567e4881e82367571fd87f27da526723092659d4cd5211697759d3cd5211783ad98fc44a98f674b41087d19a6c07a09ba6996c8cc1e6c85b272fc8bfe6c95b233018c2a6c867473d48f899d0caf63af80862a1672f3578326515a72e32f673f328a27678c6503349a501908ceb6908416b)) (q (ReplayFast.packedGroup 6 0x1684a247fa2ce47b993a17981567048dfe37e8ff24059d2a747827a9938c722ce8b762ac8a5a74640a31f7871201684a247b892e067897e9e885e227d866a38f80a246e520744a91226dd51bb4069d8144ec22e11c9c65028c7de01684a247c923e47b892e44e8dfe37e8e0608b823e11c9c02056821a02880c271484f22209c5d44eca061d24e3f37f8e061a18e3e1a386a61a6983940ace0238189b226b89966024e3f1a18dfe3819cea1a4868a70897de73249f71c8864319d900a6fea7ce4099bf1178c63a127c63e127900a6fe449f3fe86869f29bca1a69be9067c7129e887de37f8e020678722481849e01684a247b91f224b993a48f85e219086826fea7ce6fc91ba1a18fe1190c19e481849e1f7871201684a247b892e47c923e9e8993a178864227d868637f8e023f88e3d13fc0aa13f50132849d5938fc19e481849e1f7871201684a247b892e47c923e9e8993a178864238f49f727d874a28499e127dcdfe381822e08f89f6088870638fd01a76949f73fe9c31178c0d61c8847a19c866e4049a7a27d85e29f385c238f8f529f38dfe3808dfa3f58ede67c933e40a9cce2df9c520a98c6d38fe7ce0358dfe3418dfa33a913a38f81a609c827a2c69c6e6c89b266394e3f9eb8e3d44ec22e0958e3f3818dfe056821a0288f523808dfa3f58ede13e9cce2dfa64d178dd7273680aa13e8e3e6f885e127dcdfe381913a05680c2086822a08b870a1d29d7227d9d8544eda3a75c9c3244e9be32409d8569ecdfe3809ce673ea7ce73c933e72da2ba1c29cea70389f608f8749404cdfe381868669e815a08a82220308272714868a715449f481819e1c887129e887de4048672127866d69ec68637f8e0269ea2ba6f89c0e1a29c096f8c6921a79cb569edcfa1a49c31127c49e73e9bb669e98ba70c8e32736807a37f8dfa6f89da240aa6e67665be302e85a604e8b0276682469eb58bb37f8e0662e449f37f8e069f3849e73c9bae6f898ba70a5be39f38e3268e9cd1127ce9a12991ee64e9be26e39b9e1279b7e44e89026e8449f37f8e0237e902a3f8849e2df827a9935be337f8e0668e9bee6f898bb05698b96fbcdfe37e8b7e0a78c6d6f8d02a73b9c2638c9ccd68ecf5237f8e02407cf063f55013481819e1c487de40486426fe9b7a9f39bf23a684a647b892e40791bb46e9bca1c0a7c946ecdfe3818ee613e80a202b9bba05b870608a501f37f8e0238186868ae9bca1a79bba05b9a39404d20606787221c4a7a237f8dfa1a091ba6f89bb676990124079da27668b020a78c716f8c6869fc5bbf37f8e0668ec0b208a51bb1f79a3a67891ba47b892e3fe9bb669ec29671e5a3b1f78dfe37e99e246e91ee24b8ffa6ed9da6404901e7689d9a2c08c713fecdfe3808f6a3f88af23f587063b78eee67c901270b8ffa73559f37348ffa70a59e337f8e0275a9d724048f6a3f58eee75851bb11e84aa12884a646e806e3a6958f3a9958d66ac9f627f9d3962ec26e9e5583b72d9c0e5f7c0c20568229563dc4a7675207402819d177c4a21298eae6ff8e9a6fc8eb26fb805a01b9b7a9bd9bbd067cd063428d0e33a819e17792061899be550dc0ae1b4a7ed481c7de1c485de76491ee64e819e50d920673a958e38c9c221be9d85563c68651481561798f4a9e2865a76052071a19d9247b993a24b92063d3a34a179800a9fb945370886f273254371f787121779d9247b993a0678dfe3819bea73aa7f2761a34a6789c21238cfe271e45df0679d1109de7ee72e419f1c4a7a21f78da23678e02381819e23e894224f85f21eb82766f49d0a1909d263a984a647e929a17788e266a97b626d8965238cdfe380943627699f27169d022209cba9dea7ca7049d2a9f88baa238543774287de3808e065f389aa25945df1779d022209cba9dea7ca70486d674a45df37f8e0238185de5df97de5fa8fba74aa7c64dde7ca16f45df37f8e0238189de69e81d27049c5a09c822109dce0218a862609d85de4dd89de26b98b29709a5d4ddc5de3808e065df97ea97089b25f645df3808e0627589d226894525e442773808e0609d85de5f3977a26a9839177c9da269937509dce02381987666a97b697089b6667419f1c4a7a21f78276067862a1899d9247b892e17794361a186e61ba9bca6ee80ae13c5437380943656398ba67198c626ba5c26a958bb563943626d89de66ba5c261e558f50d8e02381980a5ee978226ca5c25fb54373808e0650d958e272899e61e983b97097bd563ce0250d8e065f397922659453970982550dc9ce26689c64ddd89697099d5177ce02381a5f6177a5fa5f389be67145df18986e66f288826f6419f09d87121f79bd274286427498ea612991ee47e892e49f85de0679cba13d888274044f71a184f613c8eea02b9d2a1c19c113fdcdfe3808e06514419f74287de1909d263a984a647b892e47e927e17781621248dfe3808e061c086fe74a9c124dd819e1418ff650d9453514983a27097dd514cdfe38089ce26f9a79) (ReplayFast.packedGroup 6 0x20d98d622a84a224c8007266899e5e440030029c9a002897e25e80020019c869ee897e25e800a000800672180a201b817a635848619d900a72ba7ce1c285bd121c7064029cad0b0c9da27097ed028e7ba018868e1aa869a7209cae9f29c7d018ce0238199ae5ef89ce675400737f8e067268006088876a197400737e8e061d5a7d5000c00a25e897e01b82c2701800218886567209c4e72a817a3668dfa3818d8611c82ba08b87561da9ca22e680062d29c9a40a9885001d8d61d3876a9f995c1000c06e00282c2701814e25f87de72180a209d84a600080060189c3a9ee885620e874a72c9c8a490923a40e925245f84861ea81d626f9c990b0c852067ccea34290bd028c0a2002897e01b8dfa3819c067219b860538276129a7ba1d2923e2829c4e11b84720ac81260489ca263298d23048189028c00a01b80d6067814e08c80a24579162282924606282c272184a69ee8749129c6a672642c32ce897e01b8dfa3438e063618cea13184ca198885221383b24ec846e4a99c762d39c69067c00a25f8dfa3438e0633a9c0621383b211b9c01028c0d6002897e01b817a3808dfa38180a608c80fa0de846e0af9c4e12d95925679126569400b25f806e05e87de12680669e091fe458800a13d80a206786763de84a638f9c11067c0a213d800a1f7806e9e091fe458917a47b993a019897a25f8dfe3808dfa381865606781520b0847270080a68d2823203f818a2ac8b3a31984fe1d38fe25859d9913fd59671b42c3054817a37f8e0208b87561da818a3f88b3a0b080a67089c321b098790b0c22e0358dfe37e8e0603f80fa2ac837a318846e0b0419f37f8dfa73d9c0e05380a608c818a03f8b3a2d28ab23189ced028c4f600287de01ba78247f917a47b993a24b806625e897e37f8e0602886561c4819e72d84fe08886861be85c273e44ff1d5876a1979ce9067cdfe3808e06054819e13f82221da987a3f886b21b09cd913fc6861be85e63d28f4e769419f0708dfe381819e08886861be94521709d85067c22e0a486a206240a313d800a01b849a25f817a19d84fe028819d1c4c0c237f8e0619586f2088822a08b876a0a4814a062865e1a8dd822d29d79197d87a40a98d513fc0d61f7a78247b865e37e8d0e3818cea7379d121c4a7aa71644f700287de01ba78247f916247b917e24b8066126897a25f86221a884fe13d9d2a1709cba38f9c121bfc6fe9de4e3f37e8e06029823203e837a11b9c59170c0aa9fb44f774484fe0358e0217087061c09c1272e814e029823207584f627689a638cc9be6a945c361ea7c69f285c113fcdfe3808e061a19d1297d88f674a8f6a3faa7ca3b784fe72e48f71a186d61b39c129de9cb91a8d01a12941171a186ae1a89c229de9cc9002c116406800918fcdfa381822e11c9b8109dcdfa381822e08d8472700400b01b897e01987de9e091fe45e811625e88f638c91ee24b8dfe3418d0a37e8d0e33a9b92737800a09d8b3a2d28b4e7479d162bb8c660ac9c5909dcdfa381863e062400b052800a0539c126ef86861c186fe09d9d2938cc6226e3864271548f73dea78247b993a126817a3808e061748f4a054867617985ea23d902a27dc9c6272982523dc6866e887a27088e321b19cca761859e02e88773c1852d1e8cdfe3818282088411725f84a60459d266ec9c76190cdfa381863b0ab8471045c06e129863a05487de9e091fe45e806625f8d063428dfa3438e0633a86566e486420628b3a716846e11c811604982b27478b469469d151c4c7de215883a7409d2e73f890e21d903a1e8464337e8e0618fc22e11c9c5918ec63a18f8656737463b749862273d44a71f7806e9e0849a05e8722028819e1298675177c47271d44a747b892e4029da63fe86869f29d821a69cd5067c63e067900a73e419f9f3902673c40a31c887de01ba78247f917a47b993a019849a25f817a37e8e06174815219d819e1a3900a1798f42028822e9df84729f3902671c419f05e849a1c885d219da78247f917a019819e40281527618f52028449f8ae9cc9067cdfa3819139028cdfe380818a2ce8f8a3938eb63f59026768406f1f7a7a21c4819e028849e194866a18e806e128d1ba744406f1f785de01b901a73d406f1f7806e47b993a12898ba4069bb1128c6424069c2d01bc47a12a84a2129806e3a68eae56346431f78e3237f8e02178a34a3d08f4a769901e73545df6e49d2673798ba3a98f4a70484a68b485e1127db7a23d9bd217791ee24b86421279bcd190dbd2174864123dcdfe381862276486566f391ee6fd993a3d2a78a1789bba27d80b20a085e60528219178c6be05585e5028cd063428d0e33a85e26f985e206780a26f486566fd86226f3897e1c488f61af89f66ee48f71f7805a12891ee64e80d637e8d0e3818cea23d9bd620e83b211b9bc127dcdfe38186861ac86c20889bca6fe876a9e145e302887120678dfe381865219a863a7499cde74485e21af86861ac9c125f79cb9178cf4a3a987de))) (q (q (ReplayFast.packedGroup 6 0x7654a1337f8dfa6de9bb20198f463a984b248091523df8b3a2d28c6e6ea493b14e9c16701857615c9c2a01b9b7d140c7120008dfe38085021db8fe22c78e3e187893a3b79c162849c0938fc7de0008dfe3808fe22c7876e38f8ede7059c0e3d38f4270285426ee864a7014f4327b8152179922a4a689662409c213b7cdfe37e8eaf9f88fae44799e938fc9ee70c9cda73e893a1939da63d2847e48a929a6f889652c7cb1e3199c3273686b673e4c6731986d21ae9c0d319dc0a1b19cb52c7c61e18a893a2c78ff27354b1f1b49c16284c542701493b7369d521509cad140c7120009c127409cba1579d2214086d21ad9d2a9f19cdd140cdfe38085023f89d29140c7127049cba02b9d0200085fe3ba85028d2a79224e9c3e0fb972124edcba7408d0a343884273f88ae21e99a5140d2268ca85022209d111c4c00237f8e0607082221db871272e9d021568939282cd0a34388b126cc0c2149471314e8dfe381871270482228b88efa7489d02162893b6e4827e716471314e871224e9c2a3be852e02e9c1615f9b7d24ec582705471314e8dfe38182228b88efa1c4827e71c8582717471324e87126eb493b161857e75248f77448da23679cde25089021eac7aa1e7d02a1e747ab3808e0601897ee2779aa5018ce0238199d6018868e1ea48e367281ca57047bf38187be26c89ca27789d65fb868e5f647bf3808e061ef982640a89a21a397e91efcdfe38089ae0749b091eac7aa5ef89aa5ed47ab26d89da667479f3808e061e799c626d97b91e7ce02381899a26797cd1d2cdfe3808e061db95be9f88fe227397c23eb9d722409cf91c4c5821619b951aac53a7449d3e153857e16086a30459cc91a6cdfa381846d1a3cda2367927118fc07e04e45ff9db868e18f9d02150857217f468f9db853a7219c8e153857e71f806e6e1463f14e853e159856a72f806e6e545ff14ea76e72e806e6e4449f02e852d045c52a1498efa02e9bad028c0ba149406f02e80073be852d000c006000a6da028800627b800201b87de3688d9e04588fa24f87ae1279d5a5bc83ee711884272691769e045239af8469142c23202980f9127ce06142849e5de89da61d450b3808e065e4989627498b1127c9de275977d09dc93a4404117028850a001800237f8e0609d81169af8222562a79e70841171428dfe3808e060459c22148849e5e2979255e8fba1db9d86744a7ca1a79cc9148cdfe07181d29af9599045cdfe381822205b876e88f8116761450b380987a14289de27198c5142ce0238197922729781127cdfe38181ce071978909dc0a20018dfe3808e0609d876e0888fe2127987a13f9c0e1b59cf913fc6c21af9c31127ce0637f822273a9c229fe9d8509dc0a200189ee000806e05e8dfe381866e19e84fe1429d5a73a849e09d822e9e78222708449f37f8e021a5868a1279d85142cdfe380987a1a3869a1aa9cb68ae9cf913fcdfe3809d12737987a1ac97a28ae9cb909dc74a48e993a3428cea73a81522c7879e3d389067619d329f3884643041bf3618cea21088464ec400b3428d0e00240a300187520008a25002c8aa1ec87b61484007000800a02880061d3819e06f400702880023688d9e09da5c6001427702881be1d5871106fc7aa00240a300080a200287aa067d9aa74289f274040a3002800206781be1da84fe02841bf3688d9e000894200187121a89c65067c00a06784fe1da912a9e9419f18a8dfe38088e23fc9c75002c00a01b87de37f8e0238198d6142819e1da84fe0888fe27139c0271ea78247b892e64e94368d29c5271585a218a9c723fb9c75067c50a635819e002800201b817a37f8e061a0866e09d85fe06f88f600d804208a863d17fdc5a17f87ae71981161a686a671e9c521009c0117fe2be71986a67004277000806e05e800a19b868214298d606787de51c81be09d85fe0189c6506fcf5e1258dfa38184fe11b812216e85ce3ad8efa3a187b61ef81be186463f045863d23de7ce4dd411704586aa23d41170459d1118fdc3276186a674a450b635819e002800201b817a1f78dfa38186861d3866e17c85f609d84fe11b84963438cea04883b216e82e20c7850614287da39f804d09dcdfe3819c4e716a78247c923e1d2822e09282769e5863d1c4c4fe719419f0678dfa6c6819e380865f4479b1d067c0023688d9e06784fe197893e1a88712213ce06213893326d89aa26797d5213ce02381884e692899a5fa484f3808e0626489a660247ab00087134049d111a8cdfe380876a0ae828a1d580063f89d8675e9c222ea988a3ec98ed197cd0a34388a9170ca0e2849d0113fcdfa3818471067c002028dc622839c5d002c00a0008da2367819e211893d002c4b663584b60018002028800913ddd3a2859d09129c27e77685f605d448744998f5028dd5a2558e0237e96ee44996f5002c4b63808dfa62f912663140073808e0662d8e0238180065e189ce63640073808e0600140033428e023438e0625f897a00084b61918662) (ReplayFast.packedGroup 4 0x27d8061140cf0614a44ff27699a5002c0021f78dfe3808dfa1c4800a7079d0a1db8fe275c84fe73986c63ab44ff37f8e023f89d7274e861e18a86267258a121509cc5002ca26140848e1c4800214e87de37f8da23668e021db8fe22c78f4613f9d5272b84c6192800a05d9da21629bb602e852614b813239a804e0c4a3f513fc7121408f461f780022c7853a13f8efa14a89460029c8224e86c61d29c99002c00214e8efa14b803600a801614a8dfe3808fe21238d9e36684ca1938f7600244ff1c485023d187de0008b1e37f8e023f88f7e19286d67039bba3d38f4213f9c211b5c7de00085021db8b1e3b786d61b19ce93fbcfae67b4f7f3ff9ca53d1c7de0008b1e37f8e023f8853a126893a38f8f463df857615c9cf204586c6251874a75f4f7f3ff9d493d1c00237f8e023f88e3e14e8efa14a852e25180ba3d1857273886c61d29d3d3d1db8e1b1874a6e84e3f14e8e3e7544b1f37f8e023f8876e14e861e18a86262c79d5272b8e3f15d8572768806e6ed4b1f2848ff272a4a1337f8dfa2849d4e6f68f463a9806612c92024548f7e2ce8b4a31b9d45284c53a37f8dfa15d857228480ba14b8efa6fc9d9e0198f463a984b248091523df8b3a2d28c6e)) (q (ReplayFast.packedGroup 3 0x1b9ba1018c00a00087de3688d9e1d285ea1a886d623e894218a86261c489fa01889661ef92968bd81167239d4e6f68ea601984b1045c11670187a21bf9b861569c7d045c53a150857615c811670287a26e2471314e9d3a725854215d85720459cc51a8c53a74f9c9a150857615c86a117ac74a0028da2367861e192864e25086d67569d3e73a8a0e3428cea3418d0e6f981527608f4a75687de1c49d3224189668bf85e91c4cd0a33a8d063439be675688421c49c451d2c00a0008da23679d0a17f9d0274488f69e389f21b5893e2109c3e1c4c3ee5d546d73808e061e787aa) (ReplayFast.packedGroup 2 0x19186521959cea7269be676081523d2806617992268bd8ea612c45eb3428d0e17f86aa20d88a9045ce061e7811627789ca5fb41173808e0660989c66a9400b00281161cb8001045ce0237e8063681911e67f400b018800a000853a3428d0e1a385ea22c86d674f9c9a01bc57615c9d7e))))) (q (ReplayFast.packedGroup 1 0x719400b000853a3428d0e002897e25e80660459d3e17a86461a89c9a01b88b1019c00a25f897a00087de3418d0a3438cea674879e17a8622) (ReplayFast.packedGroup 0 0x19c56615c9d126e88642)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,29978090024),(1,16035036089990),(2,29978090669),(3,14315832778760),(4,242125811912511557938190854),(24,34150112302),(25,7859317451805221),(40,12530342776457),(49,32130567823),(66,3500750621911618697),(70,8988401584932002),(80,13766483845257),(81,19662509981209),(90,3500503850672786564),(95,14591656800320),(103,15349722415679),(104,1894291770786889143430),(109,27425579149),(111,15353079228069),(121,1995749532796755456657),(124,14321487258247),(128,3500961729889246852),(129,979322120102171023838340),(130,1792492405704369972356),(136,14179607584911),(137,211743),(157,10106658568592446),(176,3465319681768848951),(180,125160),(182,7586950330472474643),(186,16174088808091),(187,12252775786643),(195,16245767637132),(198,3843905110712587398),(205,28501422229),(207,9855477985060881),(224,19248976242696),(229,16309914770058),(234,21515020424),(238,5660817893912503325),(252,19524392069132),(256,32125832847),(258,19657937923086),(259,19662099985430),(260,19662099985422),(261,19662099983374),(262,10066995192540174),(266,11016497343630),(267,21516596374),(268,21516596366),(269,21516594318),(270,21381065870),(287,20492642438671),(289,15415744692776),(295,15828877659785),(296,31733932094),(297,128273294933175891998214738745481),(298,20075358734882),(299,16172475043465),(302,6838640511356036),(304,34291150495),(307,32936921749),(308,12392635386500),(309,16035842445477),(310,15691170269828),(311,15692244011652),(312,15692245060228),(313,66942647),(316,10347922430381574),(317,15349722415676),(318,10351220965264902),(319,6415529971309599),(320,16448428265639),(322,4757210232670917124),(328,4042028792460688536),(329,12530342776454),(330,15829952975015),(331,15828877659782),(332,15829951401606),(333,15829952974470),(368,29976724029),(369,31188150963),(375,4259294697840255084),(376,20492647683599),(377,20492643227146),(379,17486885510315),(383,15348111329321),(385,8812267381284506),(386,8421595273057959),(387,16105367754923),(388,8425168417136266),(389,16105367230090),(390,16105367754378),(395,221977),(398,7894517286255753),(399,7048439326118534),(407,34141684288),(419,15349725359797),(422,29980967576),(457,5172423625082428969),(489,548644145078153740825620),(498,12806297577109),(499,16655125670067),(500,16654588274322),(501,16655125145234),(502,16655125669522),(522,12941304031765),(523,1749476388784845334),(530,8142874722520726),(531,15349455553087),(541,16447352950406),(546,10911423485731878),(547,6556134198246959),(549,5174288396265999382),(550,16447085301389),(551,8670639496203414),(552,48063654),(553,34284598967),(568,1903479536090854473231),(569,28642218644),(571,31869461163),(584,32945591468),(586,16036111404687),(587,199463),(588,6556821393015359),(589,25282045098),(600,1750639122732821512),(602,20574709896),(603,64612565),(620,12530342776463),(632,64596661),(634,66955957),(642,58551974),(662,11406618723912196),(663,30248091289),(664,11406619798702596),(667,30793640649),(668,8600753134480077),(670,16864779538629),(671,14595962014340),(672,15695473642116),(673,15696547383940),(674,147229),(683,15833181032070),(694,10104245042033684),(696,4439755275993715350),(700,32132126375),(708,1659615777616837140),(713,7083393528007263242),(717,16108059989642),(724,808059146121764171745102868),(730,31858448013),(736,34273584278),(738,34273584281),(739,8847524773337796),(741,213789),(744,219935),(747,11759150178276422),(748,11757088458443790),(749,11759150178276366),(750,11759150178274318),(751,11759150042745870),(755,1159188325357606077547674),(757,16383207118022),(758,14321487285390),(759,16383207117966),(760,16383071587470),(793,7857819604278831),(806,11970670340647492),(807,850138489812765391385),(808,11970670340647444),(809,4902736579635454472),(810,24603865748),(812,32805067465),(813,15147331848340),(814,8600134121515673),(815,16796599290004),(816,16797136160916),(824,7642263195390348310),(858,1749476389059574297),(859,11759150581194310),(864,7642403933415576602),(890,1750498381620848652),(899,24202299093072),(902,30256771280),(903,15491466895520),(904,30256771232),(905,30256767136),(906,30255718560),(907,34291176167),(908,2346201814835402665503),(909,25945780884),(910,12004201134830612),(911,4295284939864691237),(912,2092772301059929108),(913,548644650502274721262612),(914,23801450149),(930,66974966),(932,28506688165),(935,130810),(952,16861283575442),(963,130747),(970,4367733621030212258),(973,7047339142091398),(996,16455287541928),(997,62232748),(998,174873),(999,2092913038010362900),(1016,34154060974),(1017,196411),(1019,14179599441454),(1021,15348891418171),(1024,215893),(1037,33081627305),(1042,548755403131451269744648),(1043,8813030826407607),(1046,32801910441),(1047,4439367835572841607),(1048,31854778021),(1049,7081983121665035268),(1064,17555470255266),(1070,960818955081270700040),(1074,25949978769),(1088,13449173917031486),(1090,34291182830),(1091,34274623647),(1092,66974958),(1093,66972910),(1094,34290130107),(1100,19662509981206),(1101,17487424769198),(1103,7154040715702963204),(1104,8177645703238280),(1105,25146769567),(1106,7298155903778819076),(1107,7514892736434546707),(1109,16930138057366),(1112,207625),(1113,5857215541300956164),(1114,63822508),(1115,25146780319),(1116,4848197706489269252),(1118,207629),(1119,199439),(1121,207631),(1125,217873),(1126,221969),(1127,7137436723535709194),(1128,7498148007314492438),(1129,16797808044692),(1132,9892103855810577),(1136,4087232486191633),(1139,11291485301299),(1140,221981),(1141,1533514919464677896),(1145,10102389892739120),(1146,221983),(1148,201509),(1149,211839),(1153,66699329),(1155,215881),(1156,11016496292491),(1158,215849),(1159,24603868826),(1160,1750639123141246489),(1164,7659993914521963534),(1165,221999),(1170,181023),(1171,2861373215666866762262),(1173,21515021460),(1174,215861),(1175,16448965138603),(1176,211767),(1177,4472477100292633),(1178,215863),(1179,159519),(1181,3392974006690541109),(1182,203577),(1183,204601),(1184,211771),(1185,19592573626376),(1188,12944408406698),(1191,199487),(1192,9575653078998024),(1193,15696548432516),(1194,2092772301059929113),(1195,208745),(1199,8636282440346274),(1200,5912388563428479496),(1202,201541),(1203,166669),(1204,4602202692570930850),(1205,16317849112744),(1206,14389802781321),(1209,9998211568384537),(1210,217929),(1212,7588219999861902358),(1213,7516303143849202714),(1215,213837),(1216,217933),(1217,211791),(1220,217935),(1223,16455825723560),(1224,812775606059383927316),(1227,7444104811786046486),(1228,7444245549811274778),(1229,7927568107846684),(1230,20493049027627),(1232,24202299085329),(1233,5588935808879710742),(1234,1588262417285523468),(1239,1659510221278818836),(1241,146201),(1242,32932193941),(1243,9893138809500692),(1244,3500504125684649092),(1246,19662099985433),(1247,16797136956100),(1248,3698764780431397),(1249,217969),(1250,2092772301066222106),(1251,16867604926632),(1252,27432946341),(1253,4313722513733011596),(1254,31871062700),(1255,7568867561991580686),(1256,520458097440493121604676),(1257,4439367835568378503),(1258,4439367835577029255),(1259,15147331818117),(1260,16797136956052),(1261,1750639122602799624),(1263,307644376947381586209569814),(1264,196431),(1265,21515021448),(1300,7858301827566606),(1301,16796599294612),(1302,2198555448270330287631),(1386,8989294401258658),(1387,1749476389053805076),(1388,14678213413581844),(1413,14183645126737),(1414,147217),(1416,2180902046927863978504),(1429,17556526153366),(1432,5066204208534424598),(1433,17005177570466),(1434,25953391249),(1435,19670831480345),(1470,215833),(1471,19323213068825),(1472,7588217796536591382),(1474,59091616),(1481,5174288396266005526),(1501,15490927116433),(1510,8597928104982581),(1513,14252499099281),(1556,33200881823),(1557,32810053815),(1558,25140739734),(1559,5047132827281795089),(1560,794378681293528072917889544),(1561,25953394321),(1562,12389946041485),(1564,64073911),(1574,16042292236455),(1582,29968112265),(1599,14252499091089),(1600,6415536027893279),(1602,5660817893913029149),(1606,9857472864203286),(1607,5047132831443332113),(1608,5781240340834867),(1611,8989020060222626),(1613,8989225404423842),(1614,199467),(1618,30256742041),(1619,64078519),(1625,6128983214411520585),(1631,8988950803874978),(1635,213819),(1645,1681685697523796962344),(1769,295535712162958065967576086),(1861,2272847611142675662896),(1905,295535712162958065967578646),(1910,3500503712831706249),(1920,13834129845393),(1922,30256742553),(1925,15212957494965),(1927,14661852410516),(1930,2093088959872381460),(1932,9997656972077073),(1935,9998691797842457),(1944,25146769038),(1946,896254434377112760854),(1947,5119331988141257753),(1949,217903),(1950,2861373215735853896214),(1952,2180108357854895044646),(1953,27966611521),(1973,3392908998331087381),(1974,3753196970533992977),(2125,8175716430542387),(2157,10351220562611727),(2176,20079519484420),(2177,16654588274325),(2178,4041992713124262031),(2179,125079),(2180,8811378329066123),(2181,5766898637919248431),(2182,19670830431773),(2183,19662508932634),(2184,11406621544843780),(2185,4902701257823887886),(2186,19662508932637),(2187,9575449339634190),(2188,16040145817797),(2189,41756302),(2190,147225),(2191,16448965138058),(2192,17557202495122),(2193,59087561),(2194,15491585845278),(2195,66968763),(2196,15489718391438),(2197,8386754632831630),(2198,27836912270),(2199,30253355662),(2200,22969371630153),(2201,5984022775561750540),(2202,181021),(2203,30255718605),(2204,164633),(2205,174877),(2206,2310120247737570400922),(2207,213845),(2208,13834129845384),(2209,13835337804948),(2210,8425243860378778),(2211,19532855917076),(2212,6836922257054852),(2213,32810053831),(2214,8847113526539938),(2215,2347050046295766572186),(2216,16454879108267),(2217,12186336434820),(2218,59095200),(2219,16935246204054),(2220,15491462935185),(2221,16794581553800),(2223,16311526184591),(2224,24608595625),(2225,18767939905544),(2226,16104159270543),(2227,207685),(2229,168729),(2230,146193),(2231,19661164658202),(2232,15828877659791),(2233,9857679023157780),(2234,5119331988147550746),(2235,3027142627610009571910),(2236,66971864),(2238,26486067365),(2240,813190677337222689302),(2241,8671259586045078),(2242,64612505),(2243,171793),(2244,5912387943879447048),(2245,3027142627266276905497),(2246,168721),(2247,164637),(2248,14321488071822),(2249,60928199),(2250,203559),(2251,4087235848452633),(2252,17486886589102),(2253,8354875116201114),(2254,4277449768890374298),(2255,4087235841634838),(2256,5119331438385443857),(2257,26488164517),(2258,40026002959),(2259,11969020535539732),(2260,11056628142729757),(2261,31319215759),(2262,60911257),(2263,8319001532142788),(2264,849633063622406318088),(2265,960818955081270725652),(2266,64598133),(2267,14868009003144),(2268,16042560671909),(2269,118901),(2270,66965720),(2271,30252831392),(2272,2273154701721233337481),(2273,5174429134292280346),(2274,8670227180917398),(2275,7367300252774537),(2276,5921439235773062),(2277,8318658069502604),(2278,2254617815286635663541),(2279,27835847313),(2280,25146780326),(2281,4439684908055106198),(2282,24603865736),(2283,21516596377),(2284,24202299088921),(2285,19662106279450),(2286,24202295917081),(2287,11759150178277958),(2288,26488166565),(2289,59091664),(2290,16929599083158),(2291,1071571583007286896648),(2292,6836922120737924),(2293,16039071025796),(2294,30256767177),(2295,66974903),(2296,2254473452981572430484),(2297,11757088457373198),(2298,59089056),(2299,11757088457383438),(2300,16863704746628),(2301,12599998097555),(2302,33081634921),(2303,8635867705732787),(2304,16383070516878),(2305,66968779),(2306,174925),(2307,600867923232154303364143),(2308,19657938711054),(2309,59095248),(2310,14321487261326),(2311,4511883240118262426),(2312,33079806680),(2313,29167006862),(2314,14595962014345),(2315,14321487286926),(2316,5911824443227778568),(2317,8986336369925774),(2318,12389946037892),(2319,25140472974),(2320,558200063828146558086152),(2321,17212682104501),(2322,4367592540483716258),(2323,23440864323592),(2324,1116585389422719347036301),(2325,15971962423432),(2326,171807),(2327,66972859),(2328,12389946035844),(2329,3609223354269110916),(2330,7047339143139972),(2331,8847524772546700),(2332,34273584287),(2333,30256763552),(2334,491939214894153164399112),(2335,34284585119),(2336,813100675710062962705),(2337,15695473642125),(2338,38545959504),(2339,10068163423644689),(2340,5987717959399019532),(2341,17005708940430),(2342,59087520),(2343,10103210088343569),(2344,8174891678372487),(2345,3085762254072306215953),(2346,38401764895),(2347,3085761198471752987662),(2348,4088065321902100),(2349,1750639676395390996),(2350,14864923570824),(2351,17002743804552),(2352,14595961211524),(2353,4367733624922526370),(2354,26749511816),(2355,7611459477777553),(2356,11635106588817),(2357,19735533105232),(2358,11759150178277961),(2359,10068167585707025),(2360,17002743804564),(2361,22722979975),(2362,16454879106703),(2363,9998691926293012),(2364,16383207118025),(2365,210766988145300670569625858350092),(2366,5136923763748385806),(2367,1071499419523797518348),(2368,2093475991198667276),(2369,1163827537165161588665478),(2370,19662099986966),(2371,491939305001610611550749),(2372,813190677336820036620),(2373,66974871),(2375,4602202692574348450),(2376,10315903189158404),(2377,1750639122602799633),(2378,33074287273),(2379,8984959291058842),(2380,4602096380721852066),(2381,13286661511208),(2382,11841933744778),(2383,10066791182906382),(2384,19661701529102),(2385,29174361781),(2386,4602343361617167522),(2387,10071464107322385),(2388,10066516304997393),(2389,2356490155647788221602),(2390,17556540851362),(2391,34282243234),(2392,4602519352599741602),(2393,8986884375931554),(2394,55447416351),(2395,34290114223),(2396,9575653082669576),(2397,64080553),(2398,47270111824),(2399,6020684891277254161),(2400,8424486196027535),(2401,4902736167321215502),(2402,10068165572441110),(2403,8811378329093786),(2404,1097695851433646593772681),(2405,159513),(2406,16103756617357),(2407,5047131594091147798),(2408,30255718603),(2409,10105484690099214),(2410,16447085301386),(2411,66699436),(2412,435270455049298007042056),(2413,10104245042033676),(2414,8210557758951063),(2415,2236207379969595496098),(2416,4258201574576572556),(2417,8809037428513434),(2418,6128138514198729236),(2419,8951423508719679),(2420,9857679029449236),(2421,548792224456107534854156),(2422,1876599521239377928),(2423,11970671011736084),(2424,8213862748890262),(2425,813190783305485945876),(2426,15696548432533),(2427,1587452352362197524),(2428,2346778277795059498551),(2432,16860476164757),(2433,30256742551),(2434,66972893),(2435,520199608483262426000398),(2436,520199608483264574796822),(2437,14248461811354),(2438,30252810385),(2439,19662099986969),(2440,30251761809),(2441,34282487967),(2442,12047425023121),(2443,4583130487890435668),(2444,15491464511633),(2445,1533409160056289817),(2446,2887520679655385105),(2447,13286388872337),(2448,12944407092909),(2449,11759150178277902),(2450,14038137640073),(2451,8424486197076111),(2452,6556820568303128),(2453,42024595),(2454,25140739726),(2455,4422058364147958946),(2456,13288138161809),(2457,8987851014889122),(2458,1750392832129249814),(2459,7259957204163206),(2460,6038981728046451734),(2461,15147331820165),(2462,600867923232154303360559),(2463,7895964702025872),(2464,4902630611648519176),(2465,29711496874),(2466,3885168639929296392726),(2467,1356409126571194286091281),(2468,32132138670),(2469,15147331832453),(2470,27417975433),(2471,14045251968653),(2472,24202298040395),(2473,3252647643033599254030),(2474,3555673427145200774),(2475,11428924255795),(2476,16448965925035),(2477,19318233638924),(2478,15491466895053),(2479,25953393297),(2480,4902736442195976712),(2481,2092772300932004378),(2482,3418736001052191),(2483,8424894881419431),(2484,13284240077462),(2485,181009),(2486,25953393321),(2487,16309645560452),(2488,3032093892064644228),(2490,6133165420781190),(2491,3392910653373043239),(2492,28494080647),(2494,14594479571601),(2495,2254868888900110476964),(2496,14388324033169),(2497,2208609392785905769614),(2498,16447354001037),(2499,25953394349),(2500,8425169088501386),(2501,4584082397615973037),(2502,5849340670926377),(2503,3970394376047501961),(2504,14041767811722),(2505,31326309001),(2506,2273352648172213972116),(2507,28636441241),(2508,16937800544425),(2509,2180937797416389269156),(2510,1750639124755791386),(2511,548644650503305244977169),(2512,31328406153),(2513,32140282060),(2514,16860746704530),(2515,15487826472084),(2516,30252806801),(2517,6274108106240053),(2518,20079519484429),(2519,31856088719),(2520,14321487269511),(2521,20079519484425),(2522,14934711012484),(2523,15972895377449),(2524,4402139183844715029),(2525,64606361),(2529,16447352950415),(2541,16448965138063),(2543,3176491726038966925),(2550,2236333553466789681826),(2556,62766766)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s37264,get4 s37264 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s37264 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x292908e3578d1e42f835e0e6948a3c38a4650f93ee50b94ca41f949a0f08dca2568cb692a8de2476951a2e5a3412dacb6a11293ee522941650b8f0e30d8dca5328c678eea26a78f4b6b0128f0e1f5943e532948a505942e0d1895a34c82fa372935e79a89c626f88da1c4949a8b0944d2d4e48a1034b330c283c239149fb25789f92c7c3027e44a870db88b1284e58277b4a0b355a52927ec30a3748b1127dcd5e8bc49f35508e85259e1ba83087e686544e31388766137494725e84b621841ef07b8b322f649179d18f8a3d59109244ca923758d3629582fe8d3a3664c693062d448f73768cb5223ccae2a1484f2458d7e24448433c9a4c51efcd2a4aa47a33bb8f623a146ff353a55d1b5d1169558e89184c16e3da8611177c9da2739931170cb6a1c644f713d86d617086fe1d6800261b85de37f8dfa73286f67618fae44799711bfc6d61bf85c2000875a1d88dfe3808e0661b97ae56e997a0729452177dd3e15785421569d7e72680fa6e845c317080026588842447888e21086d61d885de0008e0238187a21bc86e670387be5eb47a31d88e0228287a223d893a302884e1d68e021ba9cee7389cb622098b2156855e6e3819273c493b57f89be57a48f737f8e023fd9ac5223c88e1e8888e1b58da236789421b986ea1a38762213ce026a387be213488f44788431b587621778dfe3688d9e37e8e06210868e25086ee1ba86e622388f660c97e23eb9cda2209d5123dcdfe37e89da69c95e23eb81ca70c488f37f8e0237e8e0661296366d89a8a072884f702888270548431d88dfe3808dfa3818842612963697c9b626a281ca28286f21b99c0d210cdfe37e8e06210980260c89c23eb97e228286f61b99cf9210c76237f8dfa27389da57d9abe6908fae0728a0a1bd86f270c45df0008da23678dfa174894217789026558da236785d225085de2408e0220dd11e6b647ab0358269177c7aa70786d61bf876274e85de1e887bf38087be07296391efcdfe3809b651e8ce02381984d177c6d63688d9e174894217787a21bd90fe75c47a30008e062829cc622087a266d98a11eac6d63688d9e1748942177800237f8e021be86f275c8a0a7319d3a22087a262c8fae62a47a315685421579b9e72580fa75846ff00085c265845df3428d0e1d6a3ca17746d71b586fd1e7c01600682291bfc6fe37f8e0670882220a29c651c4d47a51f8e851bfc6fe0008e0237e8712645911e64347130708d0a33aa7f21c486c63199ce24318efa168874a14b986e72080ba15c9b8d1c4dcfa1ad9cda1c4874a1689cae38f986d1d2cefa1648ec2136801614b47133428cea43146ff1b5800237f8e02381991266299765ea8fba0749d867088f6a8b246d70008e0238186d65e5991664089ce1a399051b5c0023808e061bf97ae1b5868e22346ff0008e0227789c6274995e1a399451b5ce0238197ae5e589d65e7439705883951aacf763a146a302e81311a6c08e9b746633b0864302384d9188cefa14a45f70f2937903ecec216c8082136400b47f916203e400300280021d484f713d85c33808dfa48144f73808dfa129c65e6c641bf3c18531064cdfe37e8b020a18c7105dcb023e44117066804d019cb0204e40030198a26000819271940031a6806600085c213d40030008192129853a17d817674f854e15f811505dc00a0008d0a343862212587b274f88b2159857e1469c9a6e881be211884205da7425389d8a7118c9675d46230028d0a3438cea22b848e14686420ec831218846430028d0e34288ae146848e36883a28fd862353d817517dc19274444a77449d3e1609d7d128c8ce98d41eb3be8531067c0ba02c8715064c0660028da2367a5c6019819e381982212989ce6a841770028da23668dfa3438e0633a846e11c84a20ec831e01385f607a819205d44a33688d9a12844a73809b1d128c296129406700280023428e023438d8633a897e25e80661778a0a128862219088aa20f883a4ec83ae1aa86a25d69b1619896b51aace065b5981a19896491a8c9ce5cf9a9a5a786630bf9c35190c5de3668d0a3808dfa3438e063618cea11b847222a883620f883a9db93b20eca7420ac82969c786421989a9660489ce6be466319886a21599d1e2d19bd11a8dbda2d19d45198dbc62d19ca1190cd063428d0e33a9c9e745856675046231778dfe3668d0a37e8d0e3818d8633a864211b88aa20d883e20ea76e4ec83b29d0862211c82b2049a71e26d899e60097fa5ff97f25fd8bfa2959d8d188ccea3438dfa381846e0ec8d864ec8d9a38086220ac82969c786a227f9bda7559c42750866275146a33618cea4ec8e0274b9c3e7469d1e6f486633258b466d246432819c59188ce0237e8e0611c9c5a1ce958626695fd128cdfa38186561d5847212886f63fc9c79177ce02381884e17782c217ace3260945df2138e0238197da69784b32739a31128cdfa38185dd019c066726864619884a1019c97e000806674f41177329ba23be80ba14c406f3d285e5) (ReplayFast.packedGroup 6 0xf082fa97b44c7131866d44cc22644c5bff125849224d5bfb4ba93596fdca922fa8acd6fcc0c214c5bef0d389d279e4ecb3b28ec64df48970d389d28b784ea2255beb4c591ea1025bcf2ff8a920749bcd6f9ceca3e35be312d876a1a05bdb12d85f225e86716f5cc428c85bd32c8a4916f3c9c63eda60d6f2ca928fb5bc702c804d6f0c3460d396950f7c18629593490bbc3de0bb431f1cc8746573411f047831e0ea5bbf58682656eed9ee07295cd68eda3a104599b26b9999284c3ca2845bb725ea6416ece67606c5baf2faa4d96eac5066e8d0a622c5b9725797416a9ca526a95b930728b2293e83fd6e3d1d24c544b327684b16e2d19a4ca5b8742991196e0c4ea67f5b7f0d7a285678cc168bb4f7335299e12cdcf722cd597b2fda265326d97a3265b7b8758b4e7ba567b1cd96796d8ce4e3f751a734e91a56d2cd4a2a58c462c35b2730682696c8d18a0995b1746282616b1c5068e85aa70bc88f56a6cd3a99d8b6169ecc462a58d4a96496f569cd1960995a4b14185b968ed61a0985a33674874e65859f3947910967acdf62c881ca2fd96ee1028cd24bd91d9678cc4638659c78b5838566dcb2256957271cc873e62353230d193228ed87f65c959af2fc81d25de59ab2fc81d2106a45a5de597b4c493254cccb224c19332334a3bd65cc08e5fc595f86c881e82947ff9d5a09e85c87fe7e74f4f39f8e762938f4d24ac5ba24a85cd3d0ce6a2928e762938f41655c15a64559476a289d2680593318a8f95645c0b2085590f22c88a242787d5641c09e93059038988a9299c58ef02584dd639c4b621b58db9bf8861632c15a08558b70b887d562ac52614a80ca2124b6334e91a68fc88f52bbc52e03288a92a0caee4eb8a812d6cb5a3588b61622c4b697058872baa3d561ec1c61cd826161dcece137583b3d78f8960cccf233d88a9576c1ca2ec493b24e89ce27695d9609c0b204c581b1938f95604c8a222c83661f5580b42991155fec65a3e557f7141870d0b2cbe60b257f33b584dd5fad7ea27389de66f57eb6b589c66804aa72a98be15f7cf7a94057af5eb85cd5f3c9c617d57c369980ee57957af92881355e8c0ea09a579f10281c22f841ef2a581ed5e5cbde2f88a9631d578b4ec8d3e8f85787122885d5dfc1c6104499f269899a692493324c899e602577b3eda6455bdcd4a31191415bbcb22072840a9168bb15a7c73e61b4903240a13a86489068724903240a12e23fa119240c90e240a185592ca4a3218d1d57fc6f644242ef1ee83520bb55e333ca4e1034c35a03455bf125848e22b499f266899d4a9cb1a2c38ebe4a955bb02c807a04e55a731e8dce4bd559b0d7a4cd565d0a6563c35e8f247db21b885e41087d9561d43a50f804d55ec43210d8d9698141ff07f9473312a42d387c36e10d4db33138e1e33b8cf62f68db210a5453373a5c9267c99226797e950dcdd68d053a30d2a59d42ecd2697649ab34990b90b0c9aa0b0538b01fa6e14dec97e9b65377370a4b14cfc81a9dc52ab0d3a551467c9769714c7f372a4ed0b6cc7e0b6514f31f914d290ca424674b272908b25449ce02449488f3b4888d4a8cf069b3529b377a6b94a5c3569b452733daa711494c1629c85247112a62912acd4e8bc447b11e84a9182c70218252433488dc292d51770d5917523dcd3a23d523f114a47d48ec85a980522b8aba3c62f192133c08fdd480c35e9d351bb117970945dc442616515f2c893a1454c0ee4a8513b10f83560ed921277651273218a4a357908e347503b86a9ede2d3a19d40aca46293a35d407cd3a376937d3d1ca4e39d8a4a39a8c4e3d18bd9404c76e3fec97e28d4ff73778e213dfd08e9dd4f773eb89da9834f4f43a8db93d1c1fe3f68bd53d0cfda2f84edf16a84d9258c0ea2584e479cd86712cccdd22cc4d0f3808c862928b6b4298d0d284c9ce93749f33a189f244a911e2848b6938fc5ae1984a1353d954e42389e24238026012803654b8e3e33d8d5e35594165428c2a391943e3a2965650b83324458db611282fe10e93ee04d80ee2844e473708f0e532908e488a57a1c4934e089911692a949a22a88b214186f63cf85c62894e3f54b8f0e5328e024238c862928d1e8bc9052391943e3b78f4238f94153d0cdc23488d9a526a4aa476822689f934e3288e0e0bc8c2a30d83aa54281264fb4edf50f952e3c394ca3808ede1158d9a4fb949a30da6c93b7d42e50f83ca54b941611a87be2538eaf9be8a25391cdc20d5941638f844a50b93ee0bf8c3692c4e3f28a894e50b8d0b0f187bd2dac9f2447912a3a18b6a3424e333508cb5366cd5e3218a4a4258d0f0d78d1d342d11e0098c860128a4a522954e50b908e3c38e0237287d6532895a0f18d0a3508d1e34382f20cb83fa0d7835646f949a95a943d343d08e0128f0e1f594ca3428d42291a60a32d4d0b50b83c6522895a009804a0ce952e348830a7d3938a1fb9f5133ac3564954b6b3a194f62da954d325c95a0f183f92dacb6a11084563808c86)) (q (ReplayFast.packedGroup 6 0x420a3fa8c4559b354845a566525f139860e4979109227cf3e425889d930cd2a0d183c20c29d9697b880e2cc64bf1569df992dc572156a06d754ceee3d489f1657e0fa150a0ad20add5220a995d823c82282364b31fe87f192be4ae1fb881682464af827880285c64a716b84d5928c5ae3cf5d434299d422e2649738090a63478daa3a2504b3068a5641264932a48c02072a60d922e7763ae89f5041c35e0ec88b204181267665133333913246f62eb374a2e991fcd5e423835638184467828d8a3648d9634791120318429913c4468bf640f357a5298fdcea69d663f311484318fbd09622a433b32aa3aa01f83398f9d0960d788aa35798728d68eba8ff63e32a4a61182fc4420d5929682f8435829e0a610d63db357835e4258dfa653845e480a1928bfa7768ea936a3628ae23aea5e222b85a63cf63d7445a2f23a290c63f38eba56a63cf04e83b18f2c33a0ec637b9078e8505ac446354816a758515742591558d9c0ce14b522f353a37905ac16a10b41130d681128a0514b452922d8d7cd4e42390b5479c8ba479a3b58d2d3ae701634337693ae2d863273ad82d1882c42e88284397d8c956658482742391151aacc863228da636a86a9206c8267d5a04a206a01d209c8267d4880e7d84827202882680c63032d08abe29662ff3548e2923fe2f680d88fe2439ff58bdc8fe2419ff98bbc3c222562d700a801a04e518700a801a04c41df055a34a077918648b62d39a7a69a2c362cb36d84398aec8ca9746287113a621889cc5e8f661d71169e09647cd3664761b302ca66d44ec3560ed913a0a183d210a61977d487ca8035b170729d226c561931179e09863e44e5145c374c182260f09c3536ccc4e36c61873558d4e31d403b00b803a08742df0b783e585ec45684ec76e28c611b122848e16e610b3759b4d830c16e186587717385be02e8535184c3da917a24e346861210e44d361d867a13456571108356423965582fd65633c8169829cd5e05ac3b60eb80b201f8169828c082826cec21375fa73238c820ce5f6b41087cd63bc85a63b5e7b3338cda2b44cbb3518cb979acf6e18547f31fca09a863880685e47f31fca0be1f9a1b11fcc7e21fca0a578acc364dd5def425a3c9776d0a6350a55976ac4ea1b85da738c907d138c0821385da30538189767e07e828855681a5d9b212a505183cf6e1835d970be935d764c75225d8a21763cb222fd81ce2ed9d8b8c3a225761c2de0cb5d833208c8a41f515330c91515bdcf3a04b96f570fcc2e70f5d7f13990a61868f6e4424db307e8db21138d8e3658bda345842975ec4161048cda3378d7a35f8bbe4f0d3c24405d772c88bf60728dd606183c21029bea47691e24bf919693d5d630d5844610d5d5b27584ea8425d572b18a59754df9e7e988227da5d4f0f1a6c5079c1e60f49139752c2fe97b5d4727d8f7e3a291164108eba1e85d438908e89427cd4e3888d923a74aef2288e664278aed74fc37222a5d3b0bf935d5e7c342345979d74cc35e42595bd74bd0a695b5d2b22e8a19749cf2e3c895a9748d3060899c51747c73a9615c334789c324c48cc62ee5c4f07282264c191163e89c4d746c03200f821529cd07229c577b3cc90c529ccd4229c499f2fc977924cc99e24c4db31138db1745cd22977504f427904d514cd2651455bb09b95b9618cd366184f770d38f75740cdd29cf5cff2ffa5e573ecc029a35cf72faa40d73cd08699e5cef349a50d412cd264125ceb34aa301739cd26944597f429997d738cd2a8f349132fc89116f9dbe62e45cdf9259115258c8da2585cdb1419811335ccd64405cd72119cd3410907d733ccee8c95ccb44a911e5845beb0729bea2ed5233071872a13a92324784a9b3c88a9a2c25cc744a9b1172fd12a6c15cbb0c0937572dd11e6cf5cb323588c26965caf3c18fdd72ac8e66cf5ca742490c5728c8421735c9f3c890c51f0c7c222a5c9b4479a2d4d1c8ce4d15c9744796d1723e25a1be9c41722d11e6d94aa72ca8aa5721cc060748fb670c8415633d87e07498cd6b8cc2a6b85c8331082c571dc0ea71d5c7f30da525515cd425155c7b1eb893622886e628953b703d93b571dc8ce0e45c734c1822607284161048cda8f941ef31281ed71bcc86963560330a8c365805c6b2e7830e2ca8c71719c35e22a5c63043a36d5e1c4965e15c5b29d8cb5715c1d258a5c530729c4f9298cda2ee5c4b071915170bc3ca70b5c4703c8ad1710cb2a30ea4f170fc0ee0995c3b47882264c4934e9a88bb11b7c4121b79e764785c372c881ca92b5c3347882264c4934e9a95c2f071a53d70ac30278a5ae33019ae1709c94e31f5c2333ca4bd707cfae5d25c170bf8ca10b3c17a0b35c1300880460cb4b3f2cf95a5330d3b23308d3e4e45adf30a8c1e6b75c0f0b880960ce44fb24b84f9702c76a702488f026888d702d0a694b87ae44689360f8a5aa228599b2699999701ccb68fc93b10bbc3120bb42cf0af82ce0708be62ec499f26d899d6edc7ae6ed5c03) (ReplayFast.packedGroup 6 0x94f9e319e5d98a184a3c68faa78e117a79344899619e3c4669e2c9ee05f678365a822e2ce81b65c18186662912265896722ce861211791ba29f9eb62959981617cd36617642b26b9d4929fca7e90a83a9614c3460719852106677f1458fdd9deccf24426773377a1919dbcc0291e675b313a5859d5cd3603ba47996dcdd279b621f37581860f0a5b68875d9b7528a0e74e505f4179d99662e7126625ef77bd8ff27bc6713184946251786fd9b8c8ca8cb5b8b0bf80ee5149b8a9b066ab117909d99ec3c2071a711989c3c21ef65af0089c122d8655b8f1901e3af8aea3cf64670c29375881c3c231f8a8a1034fe742190d28d48fe64405ff34da88ad179d14a1795fcb7fc85767f24613184a5ad865d3660e153470d293454c8c8c24c84d6b2308d6977dddf60289fe5648e00e648a01d751ce6642a999b1f588a9661c07e919595b405a1a9614d61a454509b2739d95044c12678081120ea83529aa4c231e38302230a195184d986184a6e25179462423909a56d8c225ea844a989a559308cc22423945e5188c2a9bd9969308d09a56d8f0e656908e51794623708c9295e934e089a4aa6508e8a36d98526448c227518b89614c9ee94b8762666509b3c3995a4238dc23248c3642697aa95e934e0899c4e70b997695b9911426d08e27b945e518a0be3a2967205fa0ee8eca6a628c996a4d881c21c8919a70f4c2327b967205f922248797a9184d4625179982776a67a6589986660a7565ea89ea64a99425c18dca517946282f967234ca46223096fa35a935665690de917985218483da426844a25295b68819342383996a30888e665b675766099429d58d465179462423896e431907295867579d58f0e656675766196725c18dca660a4aa4768b9678f89ea64a62df37283c2935a2dd9d3c8ca0d2a73f4b9a7234d9991933ec05e33e67131cd818668e66ff41e832d0ddc036012837659266fb3cca5619bde0ee3a266e735090c58c3c0ee2a481ce30082668c38bb989ce27264760ef4238d5674990c5835e0ee15ba0d59b8e67a65866df92d9e11838c87213a88be1e3a6c683866d3102934e333ccce383656342388269588e8994bd08e94b66cf8369f1e1ada1159b2c0c610e66c7380850297c98a9834e38a3cf60cb832a0da241a0d129fc09a29f618f0c0a18d475c0ea4755d4b0f08d2a752532327690860d290d21e39321918cd324e85c770d29c756fbd38a01fa46149bc34a4d1926e95352ab6fb926e4aa66bb2e8a4a99a9c43610c8d1a36d8e898bbd0868bb66a3010804a0f99c6d26ac0f60bf89a9412cdce412636303aa361649c2fa64947271c9841198cc46298c669f112921d74ecdd274e5b933759b91649c2fe649527726492759a3cb5e3318ff22eb63fb03ba3f9771c78e77153230f2932199ed12a66165ef0f0a5ed99ccfba9795ba73329ba598dcdc6383662b3ee9d8d4c8d3226e949233d48921984cb7662164873afa485983c6f621d660b0aa8b7606d6607351937d980d00e80f589b16898993b7c0823b7431304893c5081c44e387411f0809371043c3560479daa0ed83ae31a810e0c48205968c44e451627389c8a1993ccd4a311a5a293c4d7f4ee91da277a54e95a8fb23378d7e4406457355a45594acd56425a529979e5e651465ff4878db61304e1f07d8e1d97ec47611c835690f5e7b26988ca98d519337482fe26689564d7441730ca572071918a46482264839e7a10562674258d5e8d6938e42f42cf2a48b220b3a2655edc34e42189da5ed65f72a48c022ee65f336a9111460d0d268350670bfa34d075d06646081d5979d31a4c19bad977c4628aa65db1dba661975cdd270565d30caa591901cd7a97552870be92860fc5cdf9019cdd740c2fe34a9d01515d07a51565cb00a81b1970cdd20bf83f596acd4e1148e2940dd08e40d659f8b683f1964d8860b4597b375818665e658f35781e5961c45a8bf55e30ea95e22c0a775937c2d28c28f16937656b071a55d32ed07a32e655f2778411955c2f278c65533aea5e23cf5b930f081862fd9b9194fdc3646f652f357a3d5949d06a41c92d15dfc9ae5df651b07da65967ccd56423a2f2431907641b9d2667c651335590c5943cb2a8968a962e4826e2c34b1b3558b19755cb769a757932f28fe15e0d78227189ca5e457835e089de631416b0d5816963bced663b4e97125848e2284d0744798f533ece967554ae73418cee3458cfa97885b62b98f3d762e12a83f86b67cb4bb32c89d8a2ec64fb3ad8f8993dc2124428dae36d8be234584398a0d096357a35a42f8eba7345dab04ba2811cac72a76a64ef1cb8fb61b864e30d4831249564df5789c220bc80d626a599b05f8a315f5c2320e157bb31b8cb231c415f05781b1322cc8a1f557b773e84194e9d99a4e997d626597b54e9c99226897b9063d2ce0634b6b3808b690d6c35a4e9599b2669999936cd1e8a29211933cd368ae64c742589e18feca9237b8d3631e82fe3749ce20e1905246a91b64cb92ea))) (q (q (ReplayFast.packedGroup 6 0x365919d78cc94e5435d23074a55d73dcf1a8c45bcf0bfa2b968ec3460f0a58967ac3da8fc592737283c230281ca70c9d229b44b5326f834e2d455872e5950d54cc4625c2550f3729e6d535ce0a65d52470d59245534c45628c544310f835678053f350d95194f7d3de4fc523b23d923a40754330f29bcd500c4c20dba2c94f7c0ee03a94414f4c70a08751f741e8cb146ee0368bda015051c1ca4348c0e0514fa747d8cde4404e1f1128e1d217ca4639f8e5a2179da53d3c7f23d3a08e92b4f4f1fc880e92b45e7935a509037d97603794f61798f4e8648dde5464f4f179a192365929637e8d9a5498dee2c88f4e9aa9e3250b83c656991da527a4aa5264f4f46e952d179dcd654b85e6009804a0108036561952603794f63d3942e353923e78c99822c88dee0f195a64ee954e5268fae27090864404f4f03794f63d388fa01080365468dde8aa84520868fa53d3cd4e118977654645e7037952617994f650593d22c88dfa3d383460f284063538dfa42394020dd8d926028e1a3e88be66fa93ed3d3c042012840623e83e60f28c8678c8f4e36f8cd64fb53d37358406118a5de9888d925009e3250593d24f754033538dfa423a3de0dd53df50c9532244950d4f4cb220f28dee59b91da47895a64c4a2625404cd70d199e9179c3ca10180de23e95260108036335822e072821a5468fa65008346303a48e4789312465a2461794fa73778d4e37e8e7639f8c86012804239a8e5a89183e67358f4e4238376653980a431907e9a48f3e1d6937a14186161c34cd75468d4e3778cd67a493dd335cdde8aa84624fb4a3b53584624f945e75348a9203b8bba4028265051d1ea4f291e24c48fae2738cd62ee40df0519416037997637e8d9a52640df549814673d949e65d9416649834e3538dfa0f2899a23e8a3a4f4942e546895688aa752377a24689b91da47893ee9a8950a2f9998e46581ca1d190ce924891e2469a3a0998fb63e9879a054818203785e5649de96875a5863179bf650b8d92542a22a44491e23e899257a5c34e50b9d764fb5e933168e1978cd0d25535cf70519cf6505592b10f992973dce826fdd122553549f00d8042009804a5614e830d59125051ce7e3a08e5a39d8e6a05189f20de9cd6527952e353998273d549f38283420d29bf6423912252741470de943e0519cd650b919254b414705182264d3899a0d195265508d322fb951a50b89564648dca881952e76582f251594892fbcbee98d549f551949e0db9c6d77bdcee1ef5cf7526942e232a73d73bd05212a5cd7291802601288f69bf901d71ec3c24dbd36e8b95c6f4259bf532fd07a32f5c3f38183da71b4cbf3518cbd6fdcdfa35396496c2c36e8fb59d716ca0a1662c0f677859834258e060db964965dce7e3a08e5a39d8e6a27c596f0f0a49e9424d9f36a8d9e34752c334b92c165ae6d670f59536c28fb6675594325f85dd319cdca319593f9a5a099620c3469d5571f1bca2e15c5e3364e657133b59cd559fd052937565b5c49716295971d468d3022d54ce3338965a03b9881338c0ea03c967d0b3cdee2fa8a9231e8dce29591a24cb8ce24bf92de4c482cd64ac3560c459274c49bad4ead3aa4eb8131644ca9273b57ab150a1515e2c78a0ee5707429a6f50c6c31a99f524f0d2878e4934cbf0c98cbd5bbc97271e56730c994552ecc1ca1d19d763368bb1473d1ce80555b74be8b5d517c34675d461306d9eb50b3dbf603582cd177c61217750f742189d673d461366286129e44ed30db9ded184c612517946205a86121148d4e3888d9648799425c29982377996e96a8be65c196723b499763138c4698595b665a99121cd9b893b4d6721848d4e3888dde65b8f965c29706662a7122e98fae43d8c5e56d81b60619eba7af9eae4068fe2233a5367aa45df17797a9326c1ca5ed45df177996e66285de44899625c183c232686123538dde891929a386a5de65a8be656d8ed265d939f2a48fae072a5a69234ed30d1967135cc0ee072a47a4e78f16431908273e92f235ca48d326d98a184996e4488dde8649961177c6121778ed2658970637595b697784625bb8dda8faa62231386128fa8be6662998265a99762958d26937a2624148c995bbd706184a5de1188dda8faa62231390f759c998265a891265d4ed344899892a0c8d60c0a2e5177d7069e0837a08b86121778be68f1a78e8fa45df662a7820d18cd206183c22ce90f647691ae59ba21a102a56a942991266289b665883460de822e1848a820bc985e3b4a78e0cd8a2a25c885665385dd3b4c6128f1996a31199752a0c22e06d837a1848d4e5bb9e927a88e129e388f64698ed22a09db203a823e61b875a7a556ef1848d4e0be96ee469907a64a56ef0bf837a184a78e649995264f9e1638850f70618b3a2e5943678ca5c225382f20be8612660992a376907a5e24cd337583c237c8b222fd96ee9239bea33491da43d92f59e0c22e662a7829e5912265896721848c462f9845e57882f25c1997694fc3c2) (ReplayFast.packedGroup 6 0x737840625489ee260836210988ba8669f2285c9f9e26887920cb8052022807e7b79e36053823202981d5737d0de25489ee2608db64879cde69188ba8075cdf44a9cdd755c3420d59696235882d737d0de4358db648787ce25489ee2608d92804878e8aa9a8548ad0de25489ee26090d65d0922a1f392765ce5b979ae928d48ad42a50b90de25489ee2608d926e5972248a9cf2353a2aa3869cfe119828e3139cde5d95cff43590da36a8e020d78d5e8d6a0ee210a5e2899522b43797426e59722254899627b89824368db60db843a48790a6602922a73cd12a5db522b111922a59183365da83027ea5cdf43797422658db67c981d25b9836e10e5c6f1b486ba7c9a0c28485b9742990de4359b966045c5b78985628595c571be980970fc57a81b5c170db81f610e5b97437974225489ee2608db614196f223485065bc851e866899a5b9836e10e971e07da14a1ce9571254c9526e54c8b3238c896fdcc3e2caa4528e55bdb3579871159dc921599d356f1cda63208d8a6418e922ba8b99502c5be502986d6eec5961274d0333f8d0222a5ba712d85dd339cc823238d02339a3c96a6c672177597719b85dd659cf523f7467f19f85dd321c07a3218c8e0569bc5655d39263b937d643d9f63d3983d622ce4e3948fd95edd04222b421700d8042085533f3499965492d24a70b4f4f309a67920ac82a5ed933e7db88167ef47f33d3a4ae1fc4f4f92c8f4d4e5cfda17b93955edc82a4cf88062039f795eacc3e11c572f11e9446877568f377a74551dc59e51d55a70b88331551c7461cc95c9549dbba0719c554f4c15a09e8bca03093d1077c6c607754d7374a4c13acca92535407701d8eb1142c056142493f34d893d3f9c9c23f9551f0d79ba1419cd2a419551b34ea341497d0a649755133a8a301418d08e922463718d9061542cf524e6550309e9d5553fc26e65554fb34aa5d53d1cdca8424f433d080dd38fcf460374b371928e3d1a6c6661a6417305c8b3529ccde229c502b40a80dd004ca3e004533337b9331535cd2673f54b394c980952bcdda6a644b326d84b151aca8a50d5467423a48a3df8d5e20994663f480de521a3d5519d46a519a56152ad0923bea775529ce4e39990923c9949f9b9907d179cdca179549314788b1438d68e0bf972d413d0e241354831a085dd3acceb2948847951dc0ba98354631c2a785511cea688054273789c593fdcc6a3fd8c71502d4265029d9e153855e8215427509a0d61598576837542781aa066160a071502c53e15297a9501de423fc9e454fecea69d953f71c1a7b54f9c36e64353df12d8f3d4f5c1fa99651731d39bd93facfd293d4d673f482127374cd33f48356084a4f610e8d1290040e306280e245c4b57357844292e4a3b256878e26f83ca0d388c2765a5ee3599ba50c1d1be8ba895a3c39ad1060cdd206083060fd493f300a48114cd37e2168cb50fae5fa99641336eb930a4bf8dd62c88dee295a5e656983ea2d540df0378fea52740df04c80de3c3954d04cc0de4fe9976549802639d804239a803643b8cd23648d9637793f628e81324f981b2501845e38493de3f5940a24f942614c8fae009803604d9e7e86fa11215693d5509ce5a39d8f8a622946124fce7e01287d224f540b25d94614f7cdda39f8e5a6539e1641f53d74f793d5501d9763348dde4f9813231aa3e94f9d9764fd8cd237790ee5498e7639a8e5a1188fd63e28fae81894621db901a802413365d93f604c93e3118a62104cd9763348e5a39d8dde3e290ee39a8fd64fd8fea5498026010803608681b204c8fae2919f0e818a05a7af81ca2d393e504ccd4e291802629280361178e1204c4a3b3538a460098a4a00d8be68fa84621178a3a04ccb0a04c8b0d28ed3e228e8c0253f53e32fd8bea4f853f74fe94f5334d3fa53d99763539526977a1923869cd62f993f6509962e50283c20d18cd2891939e5404cd35098cd254453f750b997697793ee0f0802665da1920129cd60cc8d4e3868be600d8fea010a5de08695264fd951a70d818646fa5c250553f754981ca0f090ee65d8e7639aa2463f59446501939e34997b60d09c6e4fd544707282fe3eb9f01037c0de532541b34a8dd2476a27e73b9c15503c3c21044277276908609da2193facfea4fec0de6fd8f0e5324feb3fa997653d80de5328452010803667a821e76494613fad4d6037952639d8e6a00d93fa50694ba53a83da45d8f0e112921e98f940e551949251d8fea14d8fba2759d5a511877286e8a222308972520541b037941a52a94fa3c394a552ad23e553541b353844e5dd80de5498e7639a90ee3f5951a113941a94694c9506cbf23eb947e5328d4e660941a317a5aa53d541b5268a46275950a73c90ce70f8dda54b8a5687e53fb4fe90ee6fd53fb53593fa52a9546506951d52ad4d60378f0e52e94ae506cdde113a2a94fed4d603795266fd8e823c394ba4fe844e735a62250694b224494a9709c2fa7098a2504ccf3a04c4b173558b15467cd92)) (q (ReplayFast.packedGroup 6 0x28c876e2624a0b1039a1a00e9a125ca90de6838d925758a0a8649a2a48a8c2e4d3822692a9c2e6829996429a56e7139a212e0c01e04e4a0b5a295d61039a1a101803a684972a4379a0e2e09a2a11a8dca30b922217799961d48a3117dd08e95b45d32718f4d103d0de683972a0f1803a68490ce364840e8918d4a889a1926878e1a575968a3758cd63119a21103d0de6839486522840e26f9706682440f5ca9a2a3729486522803a68490de68390d610385d257585f62098fa26499a229478c3641892225a245f700e9a1268a840e17485de10199961d48a2e5198469174e6be177440f5ca8dca4379a0e0f1803a68490d64338d92253898a10395d61dba17a5a285f674e935e4769a260bc8b966638d3e23983fe24793b205e85d242388262828a6e0eba74619d440f4379a0e0f18daa52f85f692a940e103968a68281ca0d08d5a429a38a68854bf47682262e5934e50d8c7e68782f22399a2649dcc3695e45e730a85e548acdca4d0521383b8c7100ec03a44a9a2a2e0d48652286fd2dacd923538e1a8aa908e4368daa38088267c984262f292123474953209a0ee03148ff4238d4e12a88b73ae90c5221e562431485f70fa0fd20bcf022ab473b41c91a5041d0de43590a61ce835e56f8daa3808d5e36686fe6048b8a0ec84722128106048849d1cec35e18ed8b622a449743590de32a98b62e2404b84da181009c04a0098a460cb8e3110bc356111842d014e226119403b125803a437895227b898201489ee80da19a11b88d6145d41650486fd014c49600e90de25489ee260805226694ca53096a21bf88d611ba01d125c73a00e89ee4378106145805226689a62e29a45041cd5e42390d64378dae36a8e0212587ce62d8d9a0d786fe32a83b211c82b209fa4360414517437895227b898280d90de48a803a1458d5e423873a25489ee26090c6357908e4358d9218e848a3b0882e64f907e8c2482f43590da437959621094ca49d949918ecd5e0de908e43590da3648e0218e959653183c220b83a20e6964a210848e52585ba1c891e520bc7f21ff885e22e9496210463b1fc8eba3578daa380944e51295aa73fa5e262b839a22e87fd145d0de25489ee26085150ebe3463b59da5014c03a437980625489ee26090d601487ce49d97e5014d08e1ce803a43590de0149cda5e3405300e83ae59488d648a873a42390de25489ee26090d6364873e18ea2aa3538466386a2260ae82b2014982918ed6520be9806260846e6119f5620b98b60d0888622d43af00e873a50f943a437895227b89824358daa35795960d78b6a2e286fe5e398b6234873e0eba4ca18ea149221e01280086e623f473b1ce803a437895227b898222197ca670899a2e0a19a80d8a1622e978a8564b835f290de670899a86688ba60299a5221d0de00e94be27b8982254888628588ba1ce90d6436a15a2e0a0365e2d10643590da437978a1688f323c998123f79496526a51d5e2d0c69dd8d4e11b54c750e943e59488429dd54bf26b89966014b83856a1ce71ba0f2164a0aa20487e67ea98b685f488722189ae86648874379806265a1991cec03a48a90de25489ee260873a60197ca5e38996145473b0f0873a26688861459891221c7321ce899a479888623488d6513944a62b9cfe5974887266a1991ced0de67098c226b8517234a199134c6b61b1a105014c0f6789403b43789ee26090d64368db67378052429836e10e803a38288868308b8211d81fa09c828a037997614584d200787d622d9462602451742990d643690de56f88b222a851662d8e861ce924f19e85dd2e0d0de436805236d836e10e888683090a656f89ee26090d62e088b222a851689098b60128e861ce896a6ee859e6a64b834298daa38088b2030852e3578849221d0de014836e36d90d610e90a622198111cecece3b1882900ecdb643789ee260895248a9cde014803a1ce836e10e90a622188b1281dbe63e5473b0db90d643799fe111968223582fa1ce8b8100ec03a014836e4299cde48a90de25489ee26090d62659ad211196a223582fa22a873b62d9f9d00ec05236d836e10e90a656f9cde48a90de25489ee26090d64368d921ce8a06493a24262d804a7ea82fa0c296ce5b2844e34ea2ae32d93b200e8aa2997524f91c8051281c36e111954242995be73f473b0148db60db843a4299cde48a90de25489ee26090ce7058a0611195966b4963263d88d21ce8a1a85692b21bc92825e288b5281cdb60149c160db843a48a90de25489ee26090d628198b67ea82fa5578746715a159281d0a622d88871c298091e4c8d686643634e88cca493405343790d61f39cde48a895227b89820148362437895249d9696235949a5258db6866899666987921bf9a851e4c9ee3829d56882436343790d61f3927611181d744a9a85014d0de7378052111912a6b440534379a4622e90d61f3895227b898236d805210ea19a85c89a222199c283986f2281a149014d22a43796a20be9a4653194be43587ce) (ReplayFast.packedGroup 6 0x9953a550843210390d643785e667f83066da9dda1f39a86230878e26ea1750c1d53a55083c6256910643590de36d8d2a8ba83061ef91c608990525be97ce4e898466a1836e10e82d260487a23cc9461179d53a55083c625691063e890d6433a56e4b49b5e00f9b4e29c9b6a34aa2ea1ef91c6414920e5be93a26a1970661c9b3a33d82d26ea8f168c598f500fc3c6375933246f9e3d009c5e68f1840e256837a4358d9200984aa41c86d648f8a0a00f8961282cc469478c3e96b403f2e9803d258c2fa60d952228e9dda69d403f179970a0de840e25686d6118923e36484aa41c80260be90d62588a0a4b48032123803e1249c1250e93ea08681ca1c38a1e7bf4a0b0be947a5f29dda28e99a5258d0da1a18fde39b86fd1b5cd9234e84aa41c80265c2910600e90d64378db6380898253ca5262f3a51e6748f026c18d9e0d086d658384660738b6a0db89ba69646d7889844e6bb943260845e700e85e625884621b54963364a2a9179cd928aa8d921038432905803a17986d753c94f61bf45e738583c62569106179952e54a86fd179d23e0de8e0234aa2ea1ef91c6414920e5be994e8d793a20dd94963c59d2669997c261845074cc91bd10cc40e0e2803a3648be614185e69058ba603782fa6c6953a2ff8c0e6ce84326118a3a5c19a85179c5062f9838a00e90de3648e266c68c0e3359631141c38a103803a43585066c6954254e9b5e9478fd267f86d628296322ed89621794bb710c89626114a0b3648c3229b9b39258d53a55082fa28e9dda6a146d754e954200e9b1a0f1840e256837a0cd9b6a34a86d68ba830647182265be97ce4e898466a184325c18c326ce46d710382fa4379f5640b90162629f4a1959f5d179d84607ea6a5141cbe6364a41510cd23e11296310e2c40e00e84321798d320be910643590da43789621b59ac2301a3ba4d596fa918838a69188da60498c23c185063f749634378db60d0834610e98061b5cd6631945e74378db617983420d2834610e98063568c65179cfd23728db636b85e678f8d6a31991be2f982262f68d162a5843a35697ce30a99d9179c5e63f48d320be910643590de36d8dae53294c26a899c294786d610e980607195fa51c9ab230aa3ba4d493562e596fa70983861dc80f663045e734c8dca44190d64378db636b85e653294c294786d610e98060f0840a47782265be934e9188e0e6918c2a28246d734c82fa33d8d162f68be68ee93565be838a236977a63045e736d8dae35a8c663368be6906843910cd0de07085e61b584325308d6a2ed46d70d090de5328d6a3198cda0db949910cc1c210c8bca3f4834233d8d3237282fa43590da437a51e46ea3ba31986d64d5936267089625be919a45498c20e19ab23ca80d645051bb0d08cf607090de46e94c635a8cda0db94bd531cc3657e54bf30d95e546ec1c24378d9207e8c2a30791ba35a8cd946edab26ad8a6a9434cdb3729e3e0f191be089840a35644333e88d6610c4bb73a5949510cc0de437a3ba319934e4d594c26b093065be8bba9188a9210c4a0b5c19ab1179c1c23e890de36d85e62828d668ee8c664d393566a89ac257e82264c196fa2ee8bb69188cda35e9a46102a69e6014d6703790de3018c2a6b09b2e5488d6a5c19a75282c5e644190de2f48d9e1b58a0a35a8d660d191ba07e8d5946ecc2a355961d359cdca78f91be0898d6a0f190de1b581c21028d5a07e93ea57993ee30a97065874d5b50e943e5f98c2a5c19829282cc2a3559ab11b5c1c28ee8c664d395fa08981fa9049805179c1c243590de36485e63f48bca30da3ba319936253294c2670919a947873609885de05e81862829ab5179cfa230d80de437a3ba319934e4d594c26b093065bea5f691884336ac9706691440f5ca803a684840e5f485e610c948a5218db64a5968a48f9a2a575836e10e86d635697066864d5b3e881c2521948a36480ee48a8c2e4d393624c1919a177a5f69a0825a6889a1e05e94b22f28a0b3e1a3951b5d80a10cc82668295d636d92965a2923e68a8dca4379a0e0f1948652290d636b90ce3648fa210c89ba6658d664b49a22302a3ba4d3935217793322e587526878a263e1894e0fe83fe54382f205e9a2699f8b9910cd10636d843210e8cf6521948a1b5a20d10cd23e68a8db64a5968a521948a07084321c8895283b9a19254d96a48a443328990de48f9a2a36d92965a28432109910668383c6521948a253a0ee2549a1a367922a35093525619a2510ccdb668290de43587ce10ca016100a6ad179c03a6848db610397d24379a0e43590da98f844a9a7999610c9a0a1f3a0c226e91ba7fe898a1dba0061a5868a81484027fb440f00e9a125ca90de683840e6868a0a356968a0d18d3652f9a0a26f94c61799a29531c46233554bf4338d926028fa252f9a2a54c846298ca61a3899a266889a1e2f9813152fcc2a37290de68383c6521948a488a3ba66593521d88b967769a2678c8a25356ca0a00e9a1211590de335ca2a)))) (q (q (q (ReplayFast.packedGroup 6 0x3744c706a84c5534c7625345c2b69f89d267d5c273c39be519ecf8217e8679704ce4e8ff82d16f9d11e6dc41a30d189ae942419706581a14f5c44a4f54b0f4479b723c39acd044c1122c35b233c194624af944960ec1ca71c9b211f0c7c20ce561b30c81c67128cc3586a41114cc53233046831a0866e3b2983914cd39214c53e745193e56eecd3603d9cf56eacfee6d98fb66814fef3ec8fed655c17236e4cc39a599565fc8cc16e5c0ee235a2c609a5a7b530942a25594f1683c8f62dda3c52c7cb1e684563f023a0992c7d72a2559a0d00ecb1e00e963d121d8d612198f966dc45693441bb005802a06e42970a58a351abe1321ab9f192f5ca4a2938bd6037533f33ba295373cdce4cf404700880460cc9785666c3c20d1a72297057eb66697ea5f189ca612567737b99b51a7c69e8334a3b0be8a39519d46659d599b5fa9801664c2028a44b5b3058a562d6598b233a71965ac9ce74e5927425a20e22c59233d4a331631d0d20f289ce8e1966d62cd05261c58a30d7a3ed258d8a22589f99628c7e61fa9f71304ca563049241625c97617757c317c85dd5e6c752177578b25d8a29561d5865475783423a5115ded77a7f29fe55ded77a80a85427f7577b152855e7f457079de98a95aac0ea2339df5592c5d26384647191958725f8a29473d0ae2b8481b8e89b861eb8f06206421f02c822208783d64a5918531fcfe26229a79207c34e66a44df47384de31f936a20744df13791cf561964a80491ce201880e7f398ee806564b1f987ee1f887ea8129fd663b9f55561e01e80399221fd87fa7d498ee80c51cf803a0122029f4d44dcfb23f94e6763b99d60b44e573999135207c81e8079fd62049f55207ce567f4881e7d44e57201880a7d14c7f5e68c7e208880e7f44c7f80c88067f8481b14a852e4299d3d137c4de2068ee20079409137c09662d8e561374817866a0aa31f8816204a1d24da9fa931fe19a82a87e685f464728a864625d87521d98c7e8089fda627881620491ce815936a7d64c7f547989256190964f9978231f8e894f9e6560db84364f99d468b855974479895561d58627289ba62c558762889d6631551f42380263a254c730da2dd51ad46a88654bf1108356829a3ad528c97e9c3547b022a70a12e8949411c7ce7da90468c251b30bf91b2646412b04aa2b5333c96a0ea835611c440b4629196089935a333840951ccd4e4a6494b4378949513d05e22b48630cd95a62184803200944e85187e6822544f20587ee81e4803855a07e200a13d33fccfe8a29665512c8420b44ceb1118ce9504e276514540b21197f14cccea201a8a59492c16e08751bb947a0be08851532f28c69450ce9a15ea201449ca8266451073508d1d3cacec29284e0f3558b0d359d9fe356d12a6744cdb0378fde9998fd5335de4a786890e78b411b43590da4b4811919dc6765024c7f43590de42998126028f0614b802e0dc9999302c9ba5f14bb70be88da8d84b6b49292290ebd8ee0eb485f2179e112c7c30a0be96a929bc01a90e4a0b350849641c90b510cd4a21bf440f10c980900ec3025d3402729b90a60098a0a591942a50b803a5d5840e43590de2099dda5c186fe60483365da975e5db8f060c0997e2c7a3ee890802e0078b6a41482d23cc96f204f88da6624b6b3708302437974236d9d1689f93522da96e69a7934255c4b6b0c09d164c6822670a97ce23697226ea96f122dc8b661c4b1f33d88b68834a6f0098a0a59190de5d0840e43587ce5ce88c21e38b1e209908e50a942e3808a6d2c7c3362c79769282c02650b942a21cd0d62098f7e41887a1125cebe3ae937d0e2cd6a5f940270098825041c9be6e59909009c496009840e43781060e296ce21ca6525a590d61f3941250596a24418e0229b83365b28a0a0c2965226f9f9929bcdb63648d4225b90c63bb8bcd282c496009840e43781060e296ce21ca6525a590d61f3941250596a24418db60cd96ca0c29f927e689ba22096827dfa3d61c2a42521cd0de5a883c625694125058db677697065b296ba0c28872594a69e557a2ea89a922921ccd223728c7e2e5935230a8e0d125c1060e2840e43590de36d8d92380929627d8f7e4188eee41f84961b58bce530953a50e848a21c9d32525487325688721f3878e26f834e85da206258c81282546d72919126179c39a38c44973df8eee4188d5e10390d643690de1258a3228a87ce26287521d987123cf85e61b59d26532a0e251346d743794c28389449179d4965269d2510cd51e7508b8a28c82e20c1d4760ea41070e28026103803a36d9b1a5ac810660883568eb843a10f960e53d94f244190d64368daa3648e023578d1e3c080c62f48e867498a6e6c190b66c48c0a414a465041c40e00e90de6a8895a00996b226090d6101830604184950e2c026103803a43590de364838a2609aa25ac895a6529e0a60881060c1daa21f39a5a1e383050e2c026364a192145430726fa17d009c026437838a6b494c253286fd009c38a) (ReplayFast.packedGroup 6 0x3c39a35206cd4e0af923e139881a506964d206cd4e0af96c24649d9a26b99b1042c10a12fd12a611410b04283e344a96cd042d12a04242bf316a26d042c9ee11b82be0429e7a6a142bf0f082fe34a8dd232483360f883fa46f91c608996fa74e82be06891250f8c95e68a42bf0d183c20bf89ee37483fa7d591c626396fa1d5991a27f9f49042c2fe374810a1a189ae48087324d7a0062539c0a206410b4649ad24239b8645587ae8e88e9633d83660dc8f06437947e206904e3948fbe3da9292252894e25e83e212ea626042822a12f905221a90c251e82be4169899413d2be413a7323a150df8e890de4239bb66b195fe5a79ffe237986d3e7cf9e44a85165b34f9f463912a6118f9e506d8064f0c3c62559ded48fd08e4458fd20378e961bf4f9f463912a61184e60bf8dd25f9834a2329cee3e7518f3c3912a463520306891925069ad1463c3c23748d2a0bf91923fb83fa1ef91c641496fa400a2e651488de12a98be40d9aad3fbc9ee69e94ca1bf9ad134bd94a365842d333c0ee3008265330e6c28b6943528bc1ce97d481f2559acd014c05291d47f72fca645148d9ae9169a39102e5fe0db90a63148e16130980a36da6ca36741135da840a3829472044440f276908665b91de1fd880a5c0440b148811245d840e6d18f0e28b840a60f9b6a9739a7e0f0834e330881e58b4cc38fa8be63c39b72148917660fa62231394d26cc8fee6d5a3e267d4a2f148a3e6044481f6439d92177440b11794710c1cd9a52f41271159011044c522044952e54a94bd044dace60f840e6d18112049962e44798f214897966da845e17787528f68a3628b9a7d049dace60f81124348522115840e6d189ce049a6228faa3da3139b566cc9a7e3eba26242193c1049d11e6da411333098f21039b463758522044962e06181265ff99ba3098f4e071987a274918e1029a3e2e59aca9559201049d7966d141136b385221158cc263c840e6d1811261099fa2719be66dba6226cd8c168bfa3da3139a823339b5a0d3a3e1044c52211598f21039b46044a2fe0c18c4e60f99f670a9a7e2079b55044c52211598f21039b460c19b6a60f8456307952e54a99f670a9a7e357a2de0d38d2e66a9b326d581262a58c4a07b8111330c52254b952a94b9b71148c5225da4a2f253946917dc01697245231039b46689962e0618cc217d8522114985a33d99ea48f85de75589763888e2a28ba6865e499321899eba3fc9ebd755c4527645a2717d852233099e7114985a33d99ea38a8292625a66156dc9de3d3519f0618dd62c89c3656d4ccf98b8fae3ec99e5330d6ca1039b46689962e0618c26330840e6d19a2658b8cce17d852260f9b320d18d4a75d9b563118f7238a919e9e25d473118e29330d83e67d81c6330987973fc9d23d34ccf689962e33385f673dc5de71bc9769c34ccf333983d689c52211896ab28c957b1db85dd432c45208495793fec95a42645f714885f65b29ace48f9cf66dc84521039b468aa8d964879a7e4999a26432962e1778ffa19187521d996aa13a99f5432c4524879a7e48f9b7236ca62298f9b566cc90f667d45f714898f25b29ace60f83461039b46432962e75d85d26d599f617d9b7259b91da2e594362539c279c385dd432d83e0d18462988a3ea6cc8c4e6d5943243299f56c8e42224558f30f083c65ff579760f85d267d433f236833d148c52251cdc266da47b75e58c6d022c5f245c84b63e28ec619b886e02295a5148d76a6b396ca6da85221ed947271b9a7d1eddbe61ed85de1039b46375897e01198f269f47b76f9836e8fb87b642595be6028e8a36d90da54b9b21148c5226da547320e9be5148c5226f94d7371da5964d1483b009a3dd103cb3a20e8d729dc9b690c1c3061034d7373fa49a35c9cfe8919b3135ccd7251c9cfd35cdcfe114983e73f8dde9058be6353846258b9b5635c96c9284c1462844d730d18d3637d8a9235c5d4330c8d3603b81ca6208ffe71c5cff2ce883a6da5c7330c8a9297d930e4c5920e4668ad240982656c8c36e22c9b2210e5c5741da56146ec2fa6174ccf58699f5008cd4e1bf908e23f803239b848e008848a4318f3e04d85b92e2c7ea866483b5da883a7314b0f3819d32366a58d04bc12e333483b71c8b0e46e9b450c1c35e42988b22e2980a28a8a3220e830546edbe642389f63df96564188d0e715906e73f82264d39d3e58b922a1779b325288f222098e8a4368fde8969d1a08591b974fc45640485dd715d51e6f94d0f3579d323439c55745d2826425cff69fa4aa60f5c737319c726f9951e737d4a21775c737319cde71c5cf74349b71737dbe64298e8a36d951e6029cde0db843a22c94624de85dd737ce0a148c5de547897e148958571ccb0e7319a7e67d85de6f996ca35a9a26372897e01189ba0d28d3254b98f260f92227218c2a6d599f26cc58f354b897e4238e8a28a937a83b844a58b9b3263c8c2e4ed5c6f35a9a256f2c1d26f25c57357a5665475c4b8a088a970fcbe2)) (q (ReplayFast.packedGroup 6 0x3538c925b49a8e58e949a0d288ca9b894c21d191aa46d8f9a41493064ba919629485de06a894e2579a2e0229a060669b525258186309a22e09a81ce0359b4a6d9419b6818b3a4a6a2466d99baa195a57e6cf408b0f6954e55296d217ca68619d893636b90e61ee808a1cc819a63e8b922f98c3e314820b6d99bba6cf408b5b49b52022818630997a263e41ab52691ae2e5834a0bf8d4e0fc81866d4929a8919b66195a3fa6cf419b06681aa8f48209022c97a1d380891ccc4b61d3886e131886119dc3da97143b70c290e1081c10a32483b6081947a9d4845a19d835e5668caa8ea899e78082f20358a821cc895643047336ad98c242e9ab119dc45a19d912224c8dd26139ada6a389562c482f293498fa231a02119dd12219d835664a8db2101845a9d49b526d998fa1cc9a2e2fc81f610a8d968ac9b3e3c69911267c45a37e899d19dc45a9d48e3e963848e19d9d61267cdb20d58d5e4258b0e32a833a5108c8e0b8944d081d12251e8d4e0ed810a3749ada5b491924b98d2a61391c63278db211396fa6d997765269b526a38a562fc82066cf8fe26ea947d251d0be4e390c51ccda8e6139b526818db2758992a1cc89a26d99baa07098fa26784ea4c592361b8467764a8d5e963944292e8e5e39b848a1248e7a0a095ba3e28f3e19d43b7042947a3538a7e251835e9d4845a56683b632a9e0203582f24489b5263e90ba6cf4a8360b978e42e9829251c10a51e8a7e9689122068d6d26138a8268b87ae5329a0690a81a217788de47698fa89f93c225154cb6ed85dd2a0c3c234a895e2a04e3b38e94511f0c35e42591561f04a7f51e8d4e04282be54194ca116a75a98891223249b526d99b3e3ac8a560bca4d263e88c629fa025541d1226a354cb532a28644894976d496d25259b3d532d122530d6d279e984d526cd2a6f354970d288ca73a547f317a05d51ec10a4815473425835e712545b061a59e88b50bb3c690b921fcd262a49cfa576887e35d8919506cf1a2b554077fa86b67fd43df34983dd4fccf869f64a832a093668ba4bff2ff9bc94f0d05253e4bef4d48bed4e9c47697f4f9b374991a3e690654d7e2361f4521b1d585dd2a1d0a62a14d1b346a6560379991346cfea0848d1a10d519f7c7945a845504b9178d1a90f4e432fd919d0d4c02e0d4a5052ecd3522e58c95283d016858458f2b8905d042c10a1638e411f6e7366a6458f163951d1c4c30a3ac458f357908e38088fe431858e74c8d9a95846572f98c0e89b9b41163d29212a906e3c3935e19587da4238d5e43188263bb874623f93a63a290da1638fde1c4929a3d395151f6d2924238d5e43188fe50e943e958465712a906e42388fe4a4923e1958bb2445458f3578d923868be64368daa42390c63c584aa41b905223f8e02163949a56a884283ba5e262b9a660d080f2349a47a4129a764a69a6d163c3c237d8d5e88a834e47691de0898b9666392b216380de532929a25593f1163d21a364a2aa43690ce36a908e35790c63c584aa41b88fe38095aa210a0ee97883520e693c2253895628387da6309ab212680f216353c331e943628688c663898c2637929a2468d2663a887e9a24bb30f08fa23f492d25309496548899a0d38c0e2eca492545a246541465748f87464238d5e43188fe380943a60197e650f92d225591123648daa43695aa83ba2aa210a5e260a978e0e788c603c9e225019e3619585dd4b4cfd203792d14d7d35e4238d5e43188fe4fb93ea958535f116909d4a4cd5e4238e020d5a47e913994a3628d1e480cae273347ab56a91110fbc2f20fb87aa25a518f1d385dd44cc7461cf959d390d12a390512727b895e2c750df83f900e8404e43390951d430dbda4148515390c10a357908e42f90c641d953a550a561145c3c237483fa44c8e4112fc9566b443e34368841042c10a0f8851627b84be38ac46642744bf27f84be3c3831e38a89562839a4673ba32d38ace2a6918fef0f19ded38ac2fe34a834a232a2ba9cf96fa67092ba88549ff353898f423836e66095be1bf44bf3c3908e48f8fea4458fce3f080de27b898e12f9a7a1bf498f52586fd12fcd4e4238e8a3648e1a36b80de44582fe34a834a232a2ba8cfa73e46b90525308b968d78cda0fc8ebe7498eb605e8b9e31a43e312f83e1252e2ea8c79d2912fc10a44a84be25289fe13998464649d9a26b99bd12fd12a3c3894a0bf908e374911638a8fd2263919212f4e2b2558fed263d80257d9abe0f083462b6a48d252c9ee11d908e917a5fe44a8949042cdd2042898e3c38d4e1138db28a182be38aa2aa2f98d924448fa243096c65ae96c26eb8a923498a564c3915e483900e2b250c38aa8d924448fa20bf93c2413dac26aca5e66ad498f042912a2634f9f35590b5263d6ce44a908e26389fe0db980a1308db6436843a22c81fa72b49ff423a45e252498f423a45e3a2894a36d9c15252dad29d39a8521ac1fa6f5481b2ff9bb9042cf9e0428d4e0af881a60b8d4e0af96c24649e7a) (ReplayFast.packedGroup 6 0x125cd4e37e929a2c4442f333811e12e436393183610cad09635389ee469901e026970a8f190b61198c5a621431f0be97b1066ca6a02280c60ca8496066842e541419b06689a60f08dda32e831e12f895e47991221d1963912fd12268b431f376a1d5066e22a47893120f08dda32e908e009a2aa1b584aa4428a0a875831e0668f0e449419b26991e6066431f1d1831e4faa525066cfa241a908e52195d6947a526549819a688a5f69039a19125c42e448984d10bcdda32e951d0caca6a02280c610b832a376951e54189ee88a91de5be91220149a2e5b482fa5b4a4ce6cf442f0ca80c60d8d122547984d0cac08a29a80c641e91a60ca901e35389ee5c2a3c611982be964408b29a808a54a952e1bf84950c9cd4242d410b41e8109066da22682999662781d22318725047c322509410b883811d031c0c6022810a111970a4a48495042c08a2a680c60668326267810a0d8912227b899e10b9ada68196d2265a4c6260879268b431b4a0a351082c31a8e6410b2679cd635384be1c38ed20429122082481f32093a9082d1266b696d263e9a2e0f180ea2378bb60be838237591b66d4a3c64ba929a8918be6082470f267836312f912210b9ada5b49a8e0f18746232834a2648a1a4ac92b64ae92622e596fa0d894366479a2e6d491f66cf44bf2678849042d0960db95be41e810a0ca91a50c9c08a2a680c6066962e5b2832669f89fe125d1226dc43271d19ace0f1881e3539122232834a2649b72286908e4ad92ba3a28b965be8d9250d991e3869b463149b310c6c4960b4419b4488f0e06684465c29b71066cf0e5b4831a0c99cd68f18be63c387460669b52375818612f9a2e25782fa51683f26e581c246f91c64729b3e798a25e4c196fa4c09a8e6d9a2ba2c8a68d12fe3c641e91a6974901d066c7463c3954a8f18be63768c820f68d4e3818a728918c9e4a69b3e6d980ee34d8a922789a2e0be88d60e091aa46d85de4c192ea465819a6ee8ad209985f263e8f16070a2561d390b61c38f062f343273c396390c6cf0e6dc411f41e8969031cb9a268920644a8a9a031811e42383560c9802613081d504bc2ea8a2411f27b93a66a140c738e84be4238d423208a9a38189ee0c6835634783262608a820479ad267f9a2a264878e22e9d2a4ac92b649892822e5888a642884e13aa28e1ae86b663d82f204ba1ae0319f212a0d08e0d583263a084be27b8cd26b4953a6d789923038a810c9cd4241e83263898cbd2a0d08e2608026870910a94997b90c6ce3a12f8a9a0c695466b496ce0f18992232834a28692b24ad92ba4988b965be94362a0991e6d39a2a47d9b390c6ca9a27b847638e84be4238fea0379ad254e9b5e2648d1a303a036005801a813831a2604e3b2a69631389d6729ca49a302289a125ad6720c98cbe25aa7260b44ccf3208a723788cc38a6a379327d092599a29a9074b9b3c392052a6d1222a64b133508c824258d1e94aa3062ab4a9b29a844e5c28a992c3cc823b2a3392a6c08a29a9b72113909d29aca6a4814a83264836129ac08a29a4a7f6779a6e13a98e129ac99e26849fb44a9b4d268c9ee7319b69267c9ea547410b0db8109255cc562a6410b4258109252c95e68b49378cd8f8d21fcdd238e47b30619ce5195cc1a6e245173eba5e5048c12292e442f2559ad906ac18606a442b08c9edd081c4ea83a41ab50483f105ae1e282b854a83e411f551992a5c9410b22a88b21ec851a047408b022947a081810a05a81aa4488936255831e3538dd258e842a10b984d10ada0670b85d2080d1e26d4931206641ab042899e44889560f18d4e5b4963a06a87be62c9a8d05ac08a51e820604289a221289fa44889560f18746353954a55382026a3835e05a984e2669bda41485160bc83b2035842a3098cc110adb524a69b661959839080d54e55289560f1874635389922529a2e080984e88a834e88791da47882266d4998e4c492b24a6a2462869b66195887e6cf420335383561118cea652a4ba938807e365820210a49fb042808a24d49a3042884a267912225596d206a91926a3984e3b498fa23791d5267c10a24dd1226b6442f1118356758842e0708d960ef8e262f993c649580d60bc82668b683f9045d3f20c38b9a29aa449022c08a51e820604291220454863425958d131cdde6fd42ef3098d2603c8f1a295a6c28c68ad5045cc920459a2e297984e27e94726a341172128a5e1ee984e3539a8e88a89a647691e22e592fe4c485de0bb98fa0459a063d3819a6d442ef88a91e2465834e1d182ee3099d7688ba6c26d981c289780f26cf42ef6d4929a8919b661959b3e0729d1d045c5f225e83c20bb954e5528dd245c874e12d8f7a19b817a0fd82f293988626d484c604548633908b5a6d996f66cf484b44896391eec35e455473334781a3212a365022c10a02291225b4408b042820651e808a44882fe353963a0688746798916e0709a2e25788d65169b52891929a6cf9b6603ba2c6333408b51e82060429122))) (q (ReplayFast.packedGroup 4 0x42588b5213c29299344a748184a5205cbf670d47a701691411e4cb4e4cc472737490651c3c05e54446d7044974d047cd460474123024a611043c122043451f26f9dc5146cc0e4e745138469ca112eceb6754443f10f913904ccbea04c4497300988110be2126ec43e78f09239065c1960b14363476930a714432b00a83e5080cfba28b419b1da85dd046ca4a2939c3d031c11a64d408b29a80c6022819a0ca842e44884ba0d88dda35382028759639080da0626b83c23d382025df442f4488a6a022819a0ca851212e906a414a72e03183620f08dda27b894a68b842e2609ada26684960eb8815125c0c629a808a06683620ca851212e83c2414906a10b835e4258d4e719936a8db9c626df8496546442f9cb9a2e25290960d7a2ae37e8d9a74c8dda353958e22c88aa63e851e146878a234842e6d48dd61e982f223d9e1e0ec845a4eb8ade04e442f3538dfa10b45130669bda0cac0c629a808a066832a44885120d889ee5c2a3c61198c5a31386d668196d26d485226d946d741e951d144d12248f907a0d883c237689ee68b894a5b482fa235970a8f180521198c5a6cf9b5234d8dd64db432b0228a6a031832a06644bf0dc851222b44bb37e8d9a74c86fd) (ReplayFast.packedGroup 0 0x234d98654648c734e8dda99d81b229b94ad22dcbf694f488b))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,58550957),(2,5279627789579062276),(4,472901975265379155712518),(8,4601601873617694864),(9,66975412),(14,7472301440264725),(15,577144725770896227449369),(17,14593809532568),(18,4185967371063687227),(20,7931629033045144),(25,4204719950711295108),(27,20493045880330),(29,5232362016805),(34,33309),(49,17554119155362),(52,6977933679333511),(55,105667),(56,94260258145586149784180756996),(62,31317904009),(65,4296555239849501),(66,55929497),(67,523244813737508395261443737),(68,55673428),(69,586208273880610171956577420),(70,62490254),(71,28642194053),(72,31327619725),(73,13287197848209),(74,16794581553809),(75,2208627126535142860979),(76,2201632750865519133),(81,10106652781723153),(87,14039614823044),(90,2143575933531698788393),(92,27702433451),(93,8425107223826569),(96,9998206727889413),(99,11440147370611716),(100,16041623494281),(101,503883018599093222262771846),(102,46486161),(103,8385998717784711),(104,2051487104676520873622),(106,1533938094539286545),(110,27425577607),(111,16448426692230),(117,30112514614),(119,3910831196610054),(121,3897948306243662481),(122,16036109831814),(123,27835835019),(127,14252096446097),(128,11760318273576465),(129,5844873904938537),(130,4403268670222078133),(133,13423693340815),(135,3717768656541785737),(157,4476813809827357),(165,6803526735174281),(175,30255717009),(176,6768202503454263),(178,6203464102776913),(179,426298806659355057314894358),(182,14816060118673427),(183,12803069782666),(187,1533938092931824145),(193,7824218067123865),(196,11635106589841),(198,14539880979524125),(199,1663347034270429622805),(201,33081643221),(202,12803069781127),(206,7471686748287634),(207,9855271826630673),(212,1163827537165161588667027),(214,4439367835569164935),(216,14644268689538577),(221,4439367833563511960),(226,1681503402617730513433),(229,31855302285),(235,8636830850306213),(237,4582000870678608405),(247,1533938090377750545),(248,4602519558749246114),(249,15490517915813),(250,7894518627901582),(251,1285897564240906806372881),(258,8987504870256287),(259,694523872302585524885138449),(261,1876070171072537096),(266,3391636862564310537),(267,1182643180091755008696461),(268,4601601461034975290),(271,3898476965178192529),(286,39209685029),(289,17484862279720),(293,3664613341934097),(296,1533409089457764889),(297,66699456),(298,66971873),(300,6768205724679711),(302,8531073871233186),(303,16929599869575),(305,4259435575464794824),(308,4294052922707957263),(311,6627467978686517),(312,8035323900938889),(317,29979929265),(318,13693736313703942),(321,2630862663735647705626),(322,9291426235685385),(324,4367730937608620168),(325,4474267034227220),(326,2290613196788608017),(327,577218151754089788358166),(328,2784863111100953),(332,3970782161138700453),(345,7436843799831081),(355,1163855207281272557227670),(368,4295778346932706445),(372,2713257416342033),(375,172),(377,7755225457046167),(378,2346201817042747686455),(381,27418237575),(386,16448427742887),(387,17273598859435),(388,3681845274126354444),(392,16036111405223),(397,62215845),(398,4440069457809845397),(400,15691170269837),(401,13286660980776),(405,1533938092928676369),(408,16034767653517),(413,8809037428513439),(414,4240609388936387212),(415,16243074091148),(416,1040916718848719933753484),(422,31853726349),(423,1737062235410834150415),(424,5922471102452356),(426,4295746193206367394),(427,2198555242800705986090),(437,28476211228),(439,1015689508846934176782),(447,34284602530),(451,22279761463817),(452,2996110820141597),(457,23376048437785),(458,2787442124183145030158),(460,2272956331814239162006),(462,30794951316),(466,8210145443139237),(484,22279759104525),(487,14179607584389),(488,4530145099213014178),(489,39219120649),(490,8988401048061090),(492,1533938093599765521),(493,4295322534408691854),(494,25146780313),(495,4087236378506265),(496,14593675837593),(502,4259644135578885284),(508,16792832002101),(509,22967089928718),(511,6626916070092853),(512,8597242521872944),(517,14536584854256145),(518,22550610727449),(519,595841901650059670799327369),(521,130798),(522,16792828323893),(523,16451656322694),(525,34140111418),(526,66940596),(528,8530729726726818),(530,34129084944),(531,8424486197093007),(535,2143214871364120891942),(536,24607806105),(538,14252498304657),(540,17557206156441),(543,1533938094539289620),(545,8988950532293794),(546,60141751),(547,32935873173),(549,2127673134846066202),(551,1102436881185352412123286),(557,2784860963088401),(561,2079102966554844799117),(564,2079102966554844799113),(573,30254925972),(575,66964193),(576,8316455009966139),(580,2996110820129305),(581,17556546373836),(584,32946117292),(586,3284824958128168584),(588,8949636802314815),(589,4277449768890357914),(590,4582214040905596432),(591,2784586084132881),(593,16935918080168),(596,1749968417015996942),(597,8142460926920849),(600,6274108106502709),(601,8386134664576053),(611,17553722273439),(615,130773),(618,960764735757178124825),(636,8530729333014690),(637,66971801),(638,30118287425),(641,4277660736071227532),(642,33077704917),(643,7331292307028016),(644,8737992228369),(654,2079664646142489),(656,13940306100655626),(668,60140237),(671,7190142248851495),(673,34273578143),(681,16383072345223),(697,16042291978889),(699,16723441441960),(707,4277238524682803354),(709,15969948371080),(710,15970888682632),(711,13219151247924),(713,13834752984389130),(716,1071499418283345197590),(717,31319214733),(719,3848347209169083053069),(724,1750392832538721818),(725,25945780872),(726,11688644665709068),(728,7931148401453188),(730,1749969175347739153),(736,7048439057683078),(738,6618930627241493),(748,12426413471971860),(749,849632958894326690321),(757,62496963),(763,28600344550989),(767,22962927590943),(770,2069175407332450659870),(772,6677217972756),(776,880042067751541908728345),(793,3418389583510041),(799,2347050116869593862830),(801,14521590422153),(802,28368791731),(805,9998691797842452),(806,1172956300338697876497),(814,29583829657),(816,300138674135202012910626620570),(819,1144938071127784680146074),(821,3392981438594840072),(822,8425176216738978),(824,3609013347925107209),(825,14524008960132),(826,30240748180),(830,22279223282185),(831,2282486371669034747034),(832,55406258),(833,30108876328),(834,4087236386372121),(835,66940569),(843,59063961),(854,25815466542),(857,30115191854),(858,3416945937627673),(860,2290928621338243601),(863,28604360310289),(871,17281662946454),(876,30253334161),(883,23380213668425),(899,14320680929416),(903,13287466811025),(906,8987502576218256),(908,29583837332),(912,3805351367162385),(913,2180937797416389270180),(917,34155126446),(921,12392097720969),(928,34276720281),(933,93859),(939,14594482455185),(940,5851778945556),(948,24607806111),(951,15691842407049),(970,16042560676517),(976,34142510222),(977,30118296093),(988,30256766665),(989,1172812184944463590414),(991,66965657),(998,2995352075776534),(999,33081643209),(1001,14539889449663511),(1017,4475982331013661),(1019,4601593952861960729),(1021,7614214443188368),(1022,2291069634507192857),(1028,13287197851793),(1031,32808217284),(1034,31734471363),(1037,34289586857),(1038,4258307123239483448),(1041,12806297577113),(1042,34274623118),(1043,1903696626559044842516),(1047,2272956331818542517910),(1048,66964121),(1062,1173027688467325008409),(1063,66962080),(1074,15489716018847),(1079,8319480008046630),(1085,2292126543291641391),(1089,8670639901215894),(1100,7892863572542001),(1101,4472477100301853),(1106,5388629661773728772),(1107,14675322630318099),(1108,8423454732787855),(1109,25146780310),(1111,1016519721563463126084),(1117,25953123993),(1120,12806015219252),(1121,11565311006345),(1123,46489257),(1127,2198555455842092605487),(1128,7659361836674353164),(1129,32808217236),(1132,785375704139084082193),(1134,5046603687848586257),(1139,4421740877484233366),(1152,4439367423130701462),(1156,2356489379113266136208),(1158,46489233),(1162,24202294082065),(1163,66965729),(1164,2649091543630323400209),(1168,6677218756628),(1169,13286388871825),(1170,7259960828305030),(1171,16243075667084),(1172,27425327757),(1175,17548074113195),(1179,2289766986495570449),(1180,16447756654218),(1181,47270111761),(1185,1082837881437034504),(1189,25945781401),(1190,30255718093),(1192,16448427479207),(1193,1996074744839839223940),(1194,2127673134846066193),(1200,11547633910583816),(1204,8988677133917858),(1224,2290928897293041177),(1231,64082119),(1233,10915890115400217),(1239,8527149196459662),(1245,7984500744212),(1246,25951558313),(1250,5922058382938758),(1253,2347050043953120626828),(1256,9857678894709273),(1261,1750639125022396953),(1268,16452050296461),(1269,14250884808337),(1271,4205462953221511845),(1272,30251778705),(1273,6451132996075679),(1276,4367838968524921506),(1277,32126883471),(1278,20080727443977),(1280,34273574542),(1281,3392699691961441807),(1282,16860340898436),(1283,19662099986958),(1286,5911824443227787784),(1292,2784589848002070),(1293,9997661133616145),(1296,27019522705),(1297,20080727443972),(1298,8601648360936098),(1300,23376050819604),(1301,28642208404),(1303,2784860963090961),(1304,32122162831),(1305,8984407756004376),(1306,1172757472211851555857),(1308,28502223001),(1309,32124522121),(1312,16243075664012),(1316,16936043634326),(1319,8672224347277492),(1320,25951559341),(1321,32943990953),(1322,60640921),(1324,8987710757367458),(1327,13357525057177),(1329,1750496666051164689),(1332,25949975185),(1333,2994939356789273),(1342,23380213643801),(1343,11978432912009),(1344,28103220877),(1346,32140284588),(1347,5119507910001701913),(1351,130740),(1356,30254924433),(1374,50684561),(1377,34276203168),(1381,8948810273545256),(1382,15486488490641),(1385,14592593963652),(1389,4473712971364881),(1390,13766481484425),(1400,14389390422676),(1408,7050087910122048),(1414,2571693146255889),(1423,16035841395341),(1426,1884596393581112736273),(1429,34276195993),(1430,3826243863183645724),(1436,28642208409),(1437,14680278366460442),(1438,3464897048527253521),(1439,2887695022055004745),(1443,16455824425693),(1450,50675857),(1467,13288005790383),(1469,15489718112921),(1473,1206513591393204647317671),(1476,32939009701),(1477,4277625690750802074),(1479,15829280312975),(1483,2697482941874086889988),(1502,15965241819177),(1504,66965705),(1505,25280464532),(1506,25953131168),(1508,17486880005263),(1510,50684591),(1511,5160506106352254490),(1514,3772306566808943760),(1515,2143431396337335214212),(1517,8672224468618390),(1520,49110699),(1523,19661701529113),(1525,2584130318511991168525),(1527,4273499685822697996),(1530,4583551325974347839),(1532,16860475116164),(1533,6450858252915342),(1534,31863169677),(1538,66968759),(1540,8672010659784870),(1542,31863169701),(1545,5921439236297348),(1548,56979122),(1556,1317235756244677137),(1559,9856644067895313),(1560,1551520861901215186039304),(1565,4187445390393037476),(1570,34154072750),(1573,50690747),(1576,48063641),(1578,4006810749039628455),(1581,16655125145237),(1585,4472546355854873),(1586,6132957785692806),(1587,1903479537740120342031),(1590,4404040798633028260),(1593,8597930390147732),(1595,32927468181),(1600,600830597680124061323798),(1601,28507736741),(1605,6132957785691273),(1608,17486887375534),(1609,64056998),(1615,4205110286611468453),(1616,50690741),(1617,2346778138157082770975),(1620,4582918419585228352),(1621,2309849960703451027098),(1622,16243050707000),(1623,1921853942472090087977),(1625,16455824940206),(1626,2290823413427354137),(1628,16860475116173),(1629,12942928595084),(1630,11686650724760081),(1631,8987851014893218),(1634,5849340534608409),(1638,2994524086612492),(1645,13285581990033),(1649,11581709092399112),(1653,31320001161),(1656,5912387944550011462),(1657,15487835389585),(1660,8986266843048610),(1667,15490524457101),(1676,13217940406318),(1682,6450858252650632),(1692,14958862142807048),(1694,25818646077),(1702,16243075667108),(1705,30254860821),(1719,7191381596742208),(1720,7261750340919872),(1730,48063647),(1733,1984404021099373068),(1736,17556546367692),(1737,4902630614198654984),(1746,15489718126728),(1752,16455422024878),(1758,1921998830070982023740),(1760,7893269436191271),(1763,171805),(1764,2784864855931409),(1768,34273578134),(1769,47534757),(1770,34145393775),(1775,10103418794548232),(1776,24467488279),(1777,8319551822711436),(1780,5987717959399545356),(1782,64056985),(1784,4258025171679781516),(1786,1016014860589587770385),(1787,3248513790493663369),(1788,15829951401615),(1790,181065),(1791,49378979),(1792,1587452355316300313),(1793,3970782161138690180),(1795,14592735267477),(1796,8178677027008179),(1799,7261191864614940),(1800,33193800328),(1801,50690223),(1803,19661701529105),(1804,10105486972067342),(1806,5173551314386062350),(1807,16382399448718),(1808,31998188233),(1809,3027142627265470812689),(1811,7448935515048132113),(1813,8988882478131874),(1814,2143215221273492738599),(1818,2180758780640098328716),(1819,25953132205),(1820,1984685499427855368),(1821,9857678891561489),(1822,850137609374258180628),(1823,3419213677212177),(1824,3736205401867753608),(1825,1750498317336067606),(1826,34145354318),(1827,14252499100335),(1829,34131198488),(1830,34138538548),(1831,33078227145),(1833,60935896),(1834,8951495312604232),(1836,13218582129177),(1837,34143781448),(1838,4088064381053465),(1839,27699233358),(1841,28504539732),(1842,17480554693136),(1843,118983),(1844,16866929109171),(1846,4440069457809858217),(1847,50686639),(1848,2092913033848825864),(1849,1533938093599765516),(1851,66962037),(1852,58753564),(1853,50689711),(1855,2712982538435089),(1856,2092666194026312209),(1861,7444243346351745565),(1862,11979107934351),(1864,10071468406488602),(1865,8989294796833954),(1867,34279878319),(1868,48055961),(1870,2994940296313369),(1871,25951548049),(1872,5438644695569),(1873,15490927661728),(1874,2994939759442457),(1875,4087445900257821),(1880,30240748174),(1886,5156593958729039374),(1887,8988394725660298),(1888,32943220404),(1889,12390349482628),(1890,2143215012239865051183),(1891,1984368699292531217),(1892,13288003689120),(1893,1659510224232135193),(1896,9434636551461380),(1898,13835339641494),(1910,17552105893538),(1930,7984500713489),(1946,17273598334602),(1981,8390123623315468),(2008,13217241003549),(2025,28367202948),(2044,4440175010922441877),(2086,16035841395332),(2096,16105367754383),(2098,1737206710017479958566),(2100,1163855351819085549490326),(2107,17557208007842),(2126,25949454481),(2142,25949450897),(2145,29180139664),(2147,1533938094008709640),(2149,10033596720490504),(2156,7259957204163209),(2165,30256738961),(2177,1749582213826227220),(2185,30256763537),(2201,15832371253401),(2204,345333391439504313953297),(2208,14593138189977),(2209,30251761297),(2228,1996002546301737705101),(2229,13766481745545),(2231,1750498385116020253),(2234,9998210895723034),(2235,2289802721431404061),(2243,1984368424414622225),(2249,64084709),(2258,3970782161138690185),(2291,1021878866519700667436164),(2294,15487835139737),(2299,48063638),(2301,20080727443981),(2305,548792224456107522533388),(2307,33070338713),(2323,30253596313),(2325,31191304328),(2337,16039071025805),(2341,17552509595286),(2345,16035843758245),(2349,3392558803611570697),(2351,3392345773233689127),(2353,55930549),(2358,595922200399177536163624086),(2359,4401153261357275721),(2363,5443132182185135118),(2364,32002907849),(2366,31871062732),(2374,12874072276625),(2377,4602308243673931426),(2378,52784809),(2379,17549550765209),(2388,2263931329684378308758),(2390,8601029356923560),(2392,17554799166626),(2394,10071464107324433),(2401,30253593233),(2404,16795657407108),(2410,30253613727),(2413,9998210889430041),(2416,9998206727893516),(2422,13288137375377),(2425,3876132708717076),(2427,1587452352362983956),(2428,66968787),(2431,34273575071),(2432,15968193534524),(2433,16797136160921),(2434,14388858017933),(2441,4087236379032089),(2442,2290613473953724945),(2460,2290824721524350484),(2481,8986882762952871),(2483,1737170469836129591343),(2487,1736990112672211292710),(2493,17556536919202),(2494,17554790240930),(2518,30253331089),(2523,960818743487814443528),(2524,30252827289),(2527,4313688567654732455)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85a92e601a807240a80924a48ec29588a1602490b63b0806a01ca2463e4a14a38f9e263bb8dde3538e224a682be89b9d0685a9d0a1318fd68a7868639c8f6a3d98f620efa116493808e048a21206ba15e12d805e052907e42f90965d795725d9973a5ca97722b080ee22e8c9a4cd9645052cea23778b3a3249a0e2989d864b1994a0b7993a23e933901cca1685a92e6285a16a01a80924a490b6052807280082a6283414b0248a1685a9ed2464976101ccec23bb9d06742808e49481b2845802a010814a05681661208f4a7c7815e56aa21237699068578a3e13c85f23ce84aa475971263b8fc28509f8614b80720b5a0da02b914a11f44f3641a15e3b08fd2894965a4ba8f91057c08e06c815a494a1163d28166010815e3bb9d0674284f28a78a0e384a00117ccc6a585a16113cdf1e8458d4e3b08eee8948e3e3e49e2614e859a029a14a836a6ce11f97224898fc68ca8e8659984f232d90be21e9712850409301a8a1685a929242d9a9a024902a4b98f6a3bb8d4e4a686fe3f54093285a16a4b985f2520806a353908e024909e3a282a63648e19024d0b63bb85f2285a16a8208ea65209a9a0588f6a06c801601e80922269e26857a0da151a76647fa2ce1c3a1621f68c6a3f78f2e49547db42d8fd21f645f3285a16a4b98a1685a806a17790b66a68f6a5208eee17b8fd6492870217ca486856a15e4988c4e36ca1628f1a3ea3008b421188999498d4828369a9a058a08206c807a789854616e96f1185d1225ac406b285a16a4b990b64cc8a1685a929201a8fd2037901685892623f49a9a185925618ccf2e31c406b4ad936e42d8eee3b08f3e35593324238a16741a16a7429292405a1622b8806a493963e8bc906e27c8f62945406b3bb8ec23cf8aea8578ea22aca2a218c8e2630e9ed27c7919205380694e7d12a5d552b7285936e1668f323ce97224cca16a4a490b6405a1624e7924e9b392b6960539f3bba2a24e3d30239fa5614dbd0b64cc87db3c387d94ccca2612953033ef89f127ec9fa6bd46931a4a52a2b652eb166a6cd4b9d00e85948472119ed14aee166157a1494adc63209ea6cd4acc2427c743a70e9839e347529312284926a652633b080c5185cfc23f48f0e6a6948249581623cb86160698c61497c2a640452573f480de124a561492cf6a1c1a25e3f5523f406a1a91f6da9a3da87d948eceee17b52372d39ec532dd06a25b4a17289901a86a8a165d542df3208d4632da2120b7456f15b853e155a0b115be06e15ba0fd30fceee3bf90c5131e2463f8988a30fa3c61314b07020848a2c182d24af97f12c1c082122a09a38f8b064afa2f1366cd9a356912a1cb8736564520713993f547dd01a40ba1e5479d01a409a1ed450d4a60b4503b4509039475c48a4af997118cc6329c2469f8f484391a4c5ce8d68ad9182d25e182468b1a49f1a1a29f151a4c6921a742570959e520919dd52b6c5be3c198751abc6ae7c145cf2b685cd1a8c0821a851932d38b4a8578a5a858517307296e5147c34e1474f133c4a549450d1420df8249450dfba7a68b4e7eb424b76f9e5a2d39e4d08fc23e76f8236775423f08f824a7a2513b0b4911242390d65275133749835b04e81423578359161c586154a0fd449c54e78d457f15fa0e51abc23e77e45831609e5615fa1a5160c5861609e351a5c6ae1a586927cd50e3153a09d15ac56a781858682c456b15b856a7954a4b2929c3d430cac601d4257095823e7ca50b742da16a42ecff285b50b7406900a87d421f0ad86fa2f2821e1e050ab1bb8e265e48efe91750672bd830d3fac6b23eec88213c4f4f1bb8f6a18f46eb1ba82921de463f189a59905bc5b60a080b21ba816e645924a710863e0508e361e04e7b02c8e79391cb0238f489b3c18f6a226870239185361398fd93b2c8825774a5b2ba93910a7cb0238e406701e829e019418f3b3864e3b7406b01a818e2964e7b0a1813938fceee16ca37138ec2b631d42cf34982cd389cbca93a4d9b36687461d098d1366d1325824d4b01e9825346dc1e5d64cd33529d4532fcf6e8304c9f6b59a8a26e9a01316d5c603d9589238cc5a23881c60749605316d57e60581ce5ef4c53314956e0749561314c1c60729719300d6de5b68a565b84bf735598710bac2ea36e4beb55a81ca5d249b7423a1866c8499b26d9afa2669ab92e6cb9a6d449b726d89ce6a54b9b6ad89ce60b4b133db90e92b7c08a3759af5269d01e2998a526bb8c3203b8d3648396fa2694adb01e97ad17fc5fe1cc4ad352aa2652a6c44a4514a836e49afd29bcada9044a6b8989b8e0fe442f320842d28bcefa2514a1b58381aa6bb49ff24988a91fdcfae1fd49af3ec8fae67248d78a688d5269e43261749a30bf81a9265c976289491358e8db28a19b662449b3d25accc6257d6fa4e8494b30981867ba43073a58e060c141f342a9491065cb2a31081f206542df0b78db9211de2608c9f1d19cc84619c49433748dd66d1487f0bf887d237dbd223d48d796f8941) (ReplayFast.packedGroup 6 0x9821e1d4861a209923601092be83b8fca3bb8c72217421f3c3a6b2209416f4238f0e1d8876e9ac84d1052c30e341814a01c89ee13c82b605b8082152875218786ea0b48ea233c90de63b97f2502907a087855e7ed87de86081127629f2e87ba12a21e9722055806e0bf922649e88e91bac0823918b0231c813a39e8aa5152cede03e8ed60b4416f052806601c8d060c384f20ad867e0778ef62c091d63578c722ca8e8e15287522218b2a05b8be1152d2721ba8be113cc8ba2858ff22968e3e3d98c3a5e68fe10c3cd060528072019894a0c392da0a78e3a2bf82d215290c63b590963b7875233c90de15784f229f430f0528d062528072019830e28585de1db87521878ff2296884e158972267781865734a5b841a1ae1569e5d285e102796855a86a494b22e829e077439f7faa4be807430f7b19ede1569dbd06bcbe231c414b01c806634185de28588122178f66138814a0c38af606b855a656a1a106bc00e4059e59052c4e2177806601c876e1d48a16187885e341814a8d199069c9810a93181ae0e78ea5138e102405a0f90e7ca7e0e784e225295cd138c24a1ac855a866439f55c972203a8249052c5de01980721db875228588122178eee9c58e763f88f662a58a629fc988a122814a383808213880b2609810a3798a2a0e7a6ea33fa28a22c8a7e7304a171d4885e20488873bb93950eadfd67fa8542807407328584a601c8eda1228a4642388863508d563a4407301c84a60198e9e059cd9291b4073129908e4458a16019914a31b82b60ae82922968ac227e808a05985de3b0861e1d58d6601c8f92355a2f263b83aa40e96b1296ca5a641939234f90c531bc78295b8c6d452d116285806645289fa052a2fa8d199061d5a4c635981d613a9e8283e514b129908e122878221788123b092d244cd0d63a24e5380f900e810403b00e96852eae03a405a041285ca161e091164528ba92b0dcf25d54a17129806619f86ee209468712082ae1a146430ad848118fc28222e41af833a11e1569e1905ddec6784824e83e40670198162189817606b8ac20a8829a1d8863e39486422858d052b0c066189816206b8d06019a2a601e8162189a53a22e417701986263d387860aa8811019c06655e80660a682a2177864a2859115019c5de19291321d492b601e806656ea69a86c982653f8c3a1108baa19140674ad807a17791321d4864a0198e0215898924238e8a36a81de2ea8b020d640671d4864a15880660778ac1019c1762048b02492806505dd88a05d8a614adc5de44c875219292b64b18e0222e86464238f0e209951e3a28daa3d890d648d8bd2431885e355a5812f4ceee3f78bd23ae90b227c8d1e1099d194b1c8ba34152b71d4856222e98914a8c5622b051331e091321be926320984a544cc5de192926201e9116077899a1298e021e0908e1c78e8a3f48daa0379131498c8ba4454da7032889d1edd24a2ba8ae23628da62e787b5492cc722a98c7548dd92663651d72c0a2d5341cd0663e41d70759a59464d0da43589f1452c2ba0ad8a15445d8d644a98f540acf064a8902a14b510b1e0910712986f620950674318d56050502b00a84e688f4fc38bc82d23558f673b08f913bdc1de22e81422c0906539cce7243741af3d381ad3a9dc965b34ea33388a4d3a6dd6a3fc9d713a3cd123bd8945293e1ee3fca1f106be24e06b4a4b3cca6fa39f8a4e4b48a4939cdd8a403a12e1ad9f3138fd0de33c855e384c55a7954cf386a900e8694ce33ff900e87d4c9b6029705316ca62300cf06518850214b90a60338e8a36b8f629c14bab2d2901682da102150a1a92d2d95e8684ac3565988d298ceee3f88fda6228f6690b8f9128fc37e8684a177fa9dfa1519fd5266d4f244a953922ec8ba9b7a0e522ec8ba151a4b682748bb781854278d485f217a1e6403a1e1217d016408a1ed204c81287a8ff28794813401901687d47eb20984851f9cb2a9d8424b78686b279241df077824a869854282c47db7949dbe08e9dd51b3e1f684086ce872460f3388c5a55445631838561152e1da83d855e867415f05787da08e9f2e1529f111f6dec21529eed1c3ce8e3a6a0b51b0d4067c146877f59fea152a03d183c60e7c586b27c6460f1b286be83345f315da0921fa9f6d15dc7e62049f95158df2683c86b6848424b09281dd0b7c2de82c9e06162a09d0b7c2de15c857679542df869857a78d424b157854a82741670b7824a48da101052c14a87981667bc424b0b7824a15884f387b8b4e7bb4483120885d134d10a446860d120c482152856278144c77869e5e1b19dd5120e0b2795854683f447f32091050b7e1da793856283d41b30b781b284186b284c42df848a1ce1aea0f10b5e5f2380980a4458cf262a41df83fa06e15da0e506cc6ce1b0a0cd06bde6a44441672d1a1dd057dec608e9f15052db7a2d28b427b940938d58efa1279f3279680a62ea8242077407301ca10683386c67c5407301c84d21ae9f3501ce1321b49f1901aca16)) (q (ReplayFast.packedGroup 6 0x1db852e13881b9078c00a0dc86f651d8f0607883ea1778766518850214b85f61388b76403a12a7959f2e8d6a45687186be18344e33c1852e30087e63f843eb078800a0dc84e20fa93d221744e30aa885d0fac00a0dc86f651d81e21e0853a164900e82ca12a7959f2e4fe8f4a47b993a178a1c50dcc1e23a8427b8d694aa14d41e300281e208fcb36168a3563be848e1bd8502001837200580360338c5a0aa85f608f90a665f8e8a9258eba0098afa60c886e9318ad2569423f6228fe28968f91078c1e200285a28d585de1db875200186220328ff23a688124259d6e2b89249078c00a16881e21bd87820aa82a22ea41e320482aa00285a2442406708f8845002c0660028a25023c37e7ee4067023800a493929201990b60528f6a3bb8f32078408f0029292019808e42d814a16c8f263cc9a9a3da81e327c8e7e95884a5023c00a02384ca09e81e20fa847b06985dd0fac066002814a3ce90b61328c62494821e1298fd2359408f002806a022806642d814a1328f3a31c8dfe2f08bca16e808e583807611d847235783560ec81568c28d1e2168ce5093d2b285841e3019800a16e40771aba001002c00a01d90dd055d08e1294077002807621782ba3944077019806e01d800a2178ea205590aa4fd41573a886ee35981567cc86ca87241574039f2e1b2a1c501dc00a01d885e3a88bca1be8c725e08fe102ac0aa1ac9ece093a12502ae1c20939ee101dc06601b806601d867e16a800a39c81567bc9f3202a9e59055c67e16a900e02b9f2e7bb80ab08c85de1d384f101dc0aa05681e2002806614e815682d885e3a895022f2884e01da1dd055c06600280aa403815a05581e3192a539055c53a82c885e3a895022138bca01da1d902ac00a01980aa7cc853a84ba1ee3b9a1b648292ca05585aa1929e5a06d8b3a33ea1de982885d055c53a84ba1ee3b9a1b648592ae48291f282d870e21781562ac8f1d055cc762dd847a87740ab019806e02a40af4039e5502ac00a019900e76285de1d38d65002c066066806602a815600285de02b855213840af02a80ae8404157019806f1d985dd002c06616d80aa7849f16029a10216b806e177874e189800902bcff2841406f16d9e127c585ae81b805a840853a833944605591ee64e856201b40ab01985b616b80ae796a1aa0fa867e7bc85de1d387661da80aa13e8eee17b93f607884e6879824e8728a023b244fb01980ae177874e1d986ce35940ab12480aa14e9f3208c84fa3bba2a22e9a042010c232053847611c837a101804214244fb7cc811a87d86d213e8f263cc87a913ed5ca44795d10fac06616d80ae79680aa16ba0b6016a1aa14e85de1d387661da862684b83ea7cc853e8798122154972e87d91ee3ba86ba13e453f8728a021ac95c230d99cd0fac6b635940d30a8a04102bc06616d85ae14e85de1d387661da90163fc853e19f80ae02a800a03481e282e85de1d381e286b876a1d9853a4fe91fa49fa04611da1ce0de8a0222088f1078ceee2f2a2a1034c53a16b85de1d387661da901619f88127baa1a282b8eee17b93f68fd8baa43b88fa47b84724a79e86870840622089e5002c67e3fc806614e81e2152847611c837a101800a82e9f127b08eee8a8814e08c850a2e98043076917e456400b0d5837a1248ff2019853a01693fa00291fe45881022ac8c721538bc20fa80d288f801a0109371153def608c9f35152c4d27f580ff4fe91fe458917a01680fe7c18ab231d8b3a7689eb1078d01614e824282b800a2ea837a11d40af7819dbe7949e5e8fd8eee8a891ee3898ba645f9dd602b814e77e847210181e21b29e4914fcff24058066177876a1d9874e16d85ae14e862614f854a02a854e154a0ba86b93fa47b892e06c8fba87345531da8bca3ce8c71153c0aa40585ae14ea126868a0ae4fe91ee24b8fea870454b7819e5279781222138bca79380772ce8c722ac807514fc562359400b016800a4fe44f3570808a55844d37ac82327c142430909eea08c9f29090c24e0909e89132d1f6132421f1a2a6cd052d1e64b9a169019c14a0198a26445414b019814a836901a840414b019814a4ae8556153a1a5052c14a153923d052c066087814a85a84ca39190b9132ca0e85a435b42b90b20d6407301ca0810d6e3820d6421f019821e0ad430f71685561549e550ade0da15f9e11062d2ce062421f019816f05b8552449416f789855a852414b0198072438a08101cc54214fa149019c14a01c80660ad908e05b867e122854a1db830e3b088263a28eee464416f4238f0e124816e08787522098e8a88f804221c91850c3d08e3df90650adc14a01c830e0ad876205b9892158828a28a42b70c382b6122814a380807242384d21de861e19188265478e8a6248fc2132906e36a90da15889f22f48e6a3f2921221744d31228e9e43588263f08ed64b4430f0ad848a0528a1638f8ff23b08a5a3f08eee423951e3a2906e43689f10adc07255e806619f849205280723c38e9e3db90d6) (ReplayFast.packedGroup 6 0x245a71e1ba8b91005c06a002800e063801a01a800a003818e020813e16c8a3600580b209f813a2c081ad006c2ae0ad400f209800e006829e1728d05006c13e006875a06c401b0038d062968ffe09540170878716018400f04f8a2604f800a01a800e1d881b1003d81a3b3864e3e38e623ca9c4292985ae341815a29684da025801a00584f68be877a0038b7a5c5818a0e7846a108871d062cb56086871d05bd63a4479631003ce0e93290063a9800e28f9fb104fc00a01a8ece122833205b808206784a60628e0297c908e44489163648dae36d8936199816216c99d60c382862f58b92749a74232e813d058d08e058810302081010c3d112020848a16c813a1ba8bd683b416f002806a3b384a64448d9297c8e0236d89363d5833205b829e44584b6009416f12990d6122816e3c989f105bc16e445429f0c3829e836433301a800a129864e3b38e0297c91123648db624d42b785b8ffe85942af402902687c429f0c38586784416f05b82b50a5c64e17742578698e1283f415b7309b9a1569d3503fc47a65d406b01a825603f9976056a7be28d425705680fe65d806a067826e16e415b2098159076d92e3c4415b06c80fe65d806a002871605685ba9928b7e06bc1ae401902e85b41af858900a87a40ff01a800a07680fe1d9825503fc1ae03f425744480763d58f8d076c1ae06cc1b201841af209806a064c75a12940d32df89b501dcec68c9406b01a8826341406b01a80d2402807101ac06a22e82ae0ea406b077800a22e81ae03483aa01a90062d2406b3ad8ae601d8b02064806a4b58ef20e941af7309c921509d35067c21e1c58d65062c0b2067821e359407301ca0d9052c56e836a6ee85940ff06c8d6501dceb62b98075034e10682e854286b40770a78b022d981ad01acb028e340430628621002c00a010806a03f807642d814a132859a3b08f9231280d22bc924d058c4b644e414f0a5823103fc06a010800a12390b605284ca01d859a3b08f6631284a6037a56101dc00a01090b65209a9a05882561c08f0e88f406b010800a01a924e520807642d814a166870240a4077010806a493800a09590b501ac042002814e0cc8372076804201a808a0029a9a1c0889a0588af288f80fe02e80ce17d8b2a4128bda28997aa01d960d0dcc00a076814e01082566a683331668149095cf061c085ed055c696467414f053800a0769462010815614084a65008472366a001055c1da010800a1c09a9a123814a1328ec258f8f660558afa12990be41b92d1093c582859a14a1629e2508fc0a208cc56a8209e2615ea165076c04242d414f0108a25034c662497963d016c5fe1599d05015c2560939e25010c00a01586e6392805a168859e08f8f4e2bc8f062e985ee182876a1d980fe010a0b687b9e5a0349ef27cc87a60298406053823247b917e07640ff4818401010c05a00280561b9823e3c185ee18287661da8af22e98f4e16785a214e8e4a403885e7bb9e567cba0b2029823201080fd090c4761349df908fc00a0dc805906ec2421f6418b3be80060338da5034c472810405b00280561b9805a3c1809340a85ed016cea2016800a01586e6001862200a9d7e024876e129409300280561b9862200180ca8d5805a1898e9a20490961ed408f3fc9e5d016c00a01586e61dd877a28a82ba2044057002805a19f859201580d206e80921bd9462140808e1db84a68d6940211ba041023c056002809251d9e5a0169ef219f85925189f3208c86f63c1852e03280ce00b801614080d275aa35a425847e0cc955e023a1a9034c0567599d6a002805a19f85923be8f2a35585de03486f614080af00190960328731015c00a016867e16480923c186f6518850214b80ce03281ba02ba7f2015818a1db84a68d6940211ba601062c05a19f800a16480923c194621bd850214b80ce03280ae9fc805600b80164039eee7cb8232425a35a11f8332557a1a60df9fb5015cf2a08f8ab26f19c1a6f79d5e1e4814e08c80562d3818902bc00a016867e16480921bd8f0614b80ca033850251d9b9e6e680ae08fcec222741bb002805a19f859202486f63c1852e00584da1de8776622a7023004093002805a19f80923a8848e3bea3563b080d204687aa1d2876212941039da90c5024c0923a840fb10a9f21024c05a19f800a02480d31238efa3b086aa8d5811a16487aa1298752001862200580ce032a09a13d889d024c05a19f8ec20028efa16484d603e84da005809607a87863ca8a2a355a4c68db98725c49b0a11a405b06e80d206e800a177864a82d809214e85a2167876687b9e5a1e9805a47f91623a8885e4f49f320408ab22b18c762dda1dd040c0a6040837a11da041024c1ba177864a82d800a0248f0651d86f614b9e5a17d823e2ce84e287b8b7615e90c287740933a881ba87da12e1779d6675a800a3bea3560fa8752001809218880ce03285f62a9a1e618c889d0fad10a00243731688ea1078c35a6f641bb00283ea0dc8f061bd81e21dc82aa))) (q (q (ReplayFast.packedGroup 6 0x3b3808605b4083003800a143848e289808204680aa129408301d809101cc05a00284a60918056034806501ac06a003805a01c910a5e68073002800e3be8eb61238a26025811a1ea84a501ac072053811a00385a6168800a3ad8efa016848e3ce87aa020806a019414f01c800e00280973ad80933d4816901cc00e1688a2501ac0562df8c75016c00a0038096024805a0aa829a01a8072196869a1dd815e06280cb0b78d0501ccefa3ad80063cf80ce3838b865fe406b024805a00386f60aa82a280e9006811405b0028096024869a003806a0e580720328156624980a016823d032c06a0028096003848e3d48f063f7849e14b802e00d819606c4073024800a01a8396025869a0038f4201c81563599892053805b3be8eb600186223cf80ca4258d56016406b002809201a816289385c1058c00e0028f5201d808501ac00a02580921a6800e05884a63418f962df8b6e01a814e4e68f5e1c6406b3d48f063f58f8e01a8bd9058e70e12940930248826058418b97c8e021db87626028c9a14a8d9236d8e4e24d416305884a505de0ba7c486c681d416355e814a024c00e3c1800a02580921bd996614b815e0588c421f94163002800e1bd877619394763d4911693e82dd057cf063d486f63f699661db8c023108f95024c00e02580920028f5265d8ece289815e058816b02184a5058cf063f7849e720415f024821a65d40933c1870202440970668096052c8264cc40ab01d87a9025d332003800a3c18f5201da7463e381a60218fde3108b2a0b18bda1699ccd021cf06123819101cc48e3d48f066228e563a1406b33b8d12908400f021800e0028176025899a44580aa091806a05287821e1865a1938fd23f38e9e1be815e03790d605a93f226d406b02a81762668096021800a0038f523ad8eee01a81921e0406b003800a3d48eee3ad80aa0258176445899a021806a1a680720648d9901ac00e00280964c78f523bb8eb605d80aa091899a021806a077823901ac06a2c0806502ac09605d911600280aa05281621a6829a120416302a814a02581764458086003800a05887761938685058cf523f48fce3a787563648dae0638642281414b02181764238096445800a0038f52052829e18d810200d80b20878d663f38b0502ac1760259116002800e3d48eee93e931e54280aa1938756659863e89640ab003800a025931e3d4a4fa3158176266818a3bb8eb6021823a3bb8eb63d48fd2077925603782c62c19975025c00a0038f5202a81621968095064cfd2336418b3d4a4fa069950902ac08605d908e002800e058818a9d786fa3598192066824602a85b69dd847606741931be8f520a48bca3f78c723bb9781062c1620218176423800a003819208d824606e85b60b4a776248862a1d3818a35942373d4875e1da8f963e38e4e908996633ba321064c00e0218176058800a08d899a0648d661df862a1584247583912a58c419308d8fd21d38a4a31c892206442373d4875e1da823508ed38e3f741df3f48fce1c1818e65d4163058808605d908e266800a003813e44c84b906bc99a0314163002800e3d48096058800a021817626d908e0038f523e181ae44c81da31c8fde3558c3d076c99a3f2930106bc16206b80860038fd207641af002808605d899a0038eb63bb8f3a4e38c71058c1de0ac81ae05841df17281af05d899a002800e3d48eb63bba4fa3108cd9067e03a408a03d062c4761b0417706b800a2898176196916a0038f523e38e5a248819e1de8e5e51241770028a2606781ae08e877a193862a021800e3d48246062824a3df81de5e095a2624814202ac0aa05d424b003800a4c78eee659a25a2ca8a963558f86021908e3a28a2a3648d9e2e484262919d1a95842470028a2606781ae1de864e18a808600389b609181de5e0989231c8bca15842473bb931e30e996508ec06e289419f002800e289876e06742373e58f8e3109b61086cf523b38f89076d78231c41b33d4818906bc00a0038a261d4819f54289220b441934238f9d063cf521228ece33640870219331062c0763e24087021800a0038f52062988a12987663e3418b064808502ac0aa092416380f9026800413f04f902e408a16504fe162409a1e1021c4a6289800a003813e05886fa021828255e84861dd864e1204087003800a3d481621be8fda3bf8fe22a8979204f815a9dd80861208d05021c1426098d560218b09058c00a0038f5204f84a605681de177862a1d492a1056cece1938f8d04fc00a0038f526488eee4c78fd6723800a0038eb69d1406b056806a04f415b0569e8904fdf1e08ea161005c492428400f209800a003863604f801616f801604f814a341415b7b482467ba413f003800a18a8f5e025c0763e34083732960a448963500ac02a3cd40171298016289406b09482367ca40170028eb623b800f002806a1228ece04f800e0058e0297c91123648db63d5808224d816200d80be07640834448dae364908e0638ece16c99d61a689ea28da742) (ReplayFast.packedGroup 6 0x1e4023377a246353929a388813e1148a1e055955e037802259498965b496a228496c5055cdde3538e2204fa2464a680de28780221148e1a2f9816a55c961e06f95820558d3658e95d607695e63eb8a92062415755c8dde3538e22114894e06f958261c90529898112353987241a8dde42590c63c58e2211495820d1a2465878e1a2f9929a58e95d658a8fae0be81e203580f656881ea736815657e41eb35398723778e2252995d658e906a3a58a1e4a680de37e89760f99a4a3338fe257389262778965078cd36671a311077c3e669241bf8918dde3538e2211495725878d363868be64a6894e25c958206e893a74ea61e04491de41e920e0b4901e3c58a522b28a9258a41bb61ca4c6414a62604441b342590c6228a2c228b416b3778d4e388813e891929a0378a1e00884523868be605a81b234d81ba65081be75081db6d99a2269d89da0be88c297b41bf34d97e660d8a9261397d23eb818906ec13e3778d4e388a2464a680de287802205a81b203b8452386894e61c909622290c606e9d8206f9836586814e0448cb617789766048efa2519cda67b41bf03b8d4e61c81ba42590c63c5905234d8be637e819e125a3124b892ee89f862e53e811232d85de25d98121638efa0d089466179cda0c741bb4149096931883e04488aa37482fe0d09ce106ccdde3538e22114929a891982a6cb81ca90485de25d9b3e064c1466ac416b3778d4e388813e891929a0378a1e00884525d797665dc80ee34d8fae45c9c7104fcdde3538e22119816a04f81924ff8d4e068d29a065c0de1bf41933c3894e26089ea064962e55a8fee03241933c3898227a8d4e4a6a246253819206580ee353929a03781a20f181b20d280fe53786fd06ccdde3538e1a102929a037948e1bf419f1cd819d068cf0e10c41970378195067cfb68c3419750786fd064c982353894e5d19a920f1a2f227a90521ef9ae504fc08a591813e022957104fc16a3778d4e3868e22119840a8918f0e2538746064819604f808a5ce41970229741064c08a5d7418f8da94f9062cdee064416b062816a2608dde3538e221198e1a2f9929a891815e022818e0709e620229b066c79aee6969a1237b8fae2a48d36064c34a42193a246a930635b932d063db065839b1e6bb8fae34d80ee71c416b05a818b591808a05dc6165ad416b3778d4e3888466057808a3778d4e3868be64a6a2465839b066c79aee3eb8a9234d80ee05a9b12515907a93182f227882d269689a64208f160d2930e35ba44105ac08a5839aee03b894e0589a5a658834a25e801603f4163022909645b90be6a89052342415f5d5815b4489771055d432573414f0f0834603f414b560996a57e413f232834a264a27104dcd6232840b734e93ae02d813502fdac26b38fae41340b702d80be8ab411b0619a95040cd2a0bf838503fcd2a96d82fe86540fb3038ca5034cdda32e40cb57b808a55940bb6c79b126bb9b061459af5025da1272c96b1024c57263340870f097ed020c9ae654407b01685ea697407360889da696405b12c805901bd6a22739651019c9ce2769731016c2c25f640570bfa6b664640372f1847d006db428df9b2d005c3c66a8400f34581a1002c00e006801600282821bc859e01a400b00d92620028036003801601d801a129908e1bc848e3d48f063f791324c0403700d800e00680161bca356015946226c980a032405701b801500dc00e006801600285925c78e620564017003801a002805601680368b884ae3938e6a289807251884a63e38066005866d01ce2e23c280c20018101019c26e352848e321807a62e80660d781e28d6406709b8d4a52a9bf1016c00e0068a260159462016980a129405b006800e289805651880c207a824e1fa405700d800e00680c2002805a169859609e806628984a6015908e5e0911244685ce32f9975019c00e01685a6006828604f405b00d800e00680c200280760198a26016892a12984e68af997699b98ca60284c243581d9019c00a01d8036006805a24a90964cc84e68af80fe245405b00d800e00680c2002859a0b4933242390c63509712016983214d405b01d8e6245084b63e34037003801a1c28149006c036003801a019859e016406700380360068066016c05a01ac49e3c280ba001827a4194067002800e016801a00d805616980ba09e8a261298d6642391125e081564468f5600a8619015c5961698f523c18ada3f684e62b6a35a94a869200a861a65d40370158036019801a016800e002877a196862a19382d6341806205b84c605d857203e403700680660038f0614b8036140800a3d4848e6598fda01d94b1019c066209805601b84a5019c01a0028f520038f060158fda168805a01d908e3e3a7761d9865a0908245015ca2601c401b015800e4418019015d79a006c00e016806a020801a4cc882602e870206fa35a8e486a265d401b015806a0064057002808201a80661a68232016800a34195a20348055019c00e1c0800a3d4805a0199976)) (q (ReplayFast.packedGroup 6 0x46d32635e91a103ec036114a2aa365921e5c2811203e811a06d80d2087824257995d6587955e0c2945245d931a0c695f9087c03611480d203e81b68aa8d9648795e608795d5090c02258981b703e802200d8d4e114970a8aa8d96487811a034a5aa3fd90ca090824a0618d2e06d426f6869a6644d9ab106dc1120cd96825a5968a2758fb20c28fe65a8897606d9e9d092d9de69b9a1e5b08fb245d8fe66ad424303e894e034811a00d84528aa8d96487970a04480220de8336177897609082fe0de824a03b9dde050876628c424b6859a624999aa9090c1860bf8d2a06a83f26869a6625791c5046c03611480d234b811a03ea2aa365921e57995d6557821f499818f62595f9046c036114970a034a5aa3118d2e0cd80fa8aa8d964878112008811a05896965b1968a3eb8fe662596a1058c2fe98e81b619a86527d7901a7d2411b0089a6e5b09a1e49998966ad40fb00d85de25d80d2114970a34ba2aa365921e04496465d0973a3089729034d94200d40bb2a2a21900fd0d200f4073798935d00dc15e02280366c7405b317a58500ed07a09b820900dc0220578ade022894e01680366bd9a1200e807208fa1d6961a75a3768c5e0a440730228d4e18582fa01c9b128f18c5e313808a05a9aee6c183c229a4073090905261c807100ec08a6bd821e00e80ba320a3c6034808a05a811a56d821a67440d337e8276425a35a0d78ae102ed47209d403b0229af618584668fa970a6c4803a3119b065178169025ca8258b4037057805a0228022684803636ca286113970a6c4830a02e4037057805a260821e29780220229af6061898237e894e18580d200e9b128f18c6a00d808a6bb80ee02540374259e620db803500ec03a08e40d318580220229af6061894e03481626c4a3c62f98c46061808a6969b0668480fa3eb82fa4c183f28ef896a471416300e824a0fc9052471900253e40d318580220229af637e894e425836e0349b12320a3c6480a2ad034c186353803a0fc91c6400818d025c08a68480964a1405b008815e022816201680d234b8282116a75a9889af60a4d8226c4808a31e8df26bb9a5a6c18d26421834e640428305781620168d2e008894e0938277056811b0f0808a583946a696405b185815e046808a01682766c4820b41e820909dc08a8898dda6c4405b057816209d808a253805a25e9961016c08a0169d3a6084073022816a01c9d3909ec9da74e427705780220468db28a1844e5c286160229b1202282fe02e424f0229af5046c616008815e0228276093811a6c4820b35380223768209046c0220578276093894e0bf823a0464277022905241e80ca6c4424f057808a0939b1209be3c640782572ba82d1093c162057894e046824e092c08a09282d23ce825363588ce696424f061821d092c08a015834a696411b057808a0089af5032d4fa4ca91d20bf808a25387be0fc83c6658897a04680c908ec08a286416308e861605781624258d4e42f9052931808a2539b12090c08a9899821058cd4e057894e185a4c602281626c4423f8758d8a116a6223538dfa8d69bda0d7959a954423729ea2320b4421f212960d068d0d25d0403b324808a0bf8039065e412070a25d064c0225d841570e8a34903ec18646f92fa0fc9aa665e407b0f09469009c0ee6c940233778022875a77200980fa00cc08a583402703e808a008a772354929a009807a5368195009c19201e80fa0228022354929a0378dde782a772891908e08781ca65881a23a2802612a885208d8032055946e1bf40334238e8a43690d636a80de3548dfa1bf803239b8aae25183a61d3851108dc08a10c42330d7858e22b41a303e808a89180229dc8d5201e94ce06841933c3807b03e808a0088d524a68dde652a772875823201e958258196120328fae4348276577823a260407b03e808a0088d524a6a7726c1a246008a772377994a3548e1a2f980fa08c821e07283c2022898208e807a10482360649af108edbda425835e20f88a908cc0fa0228dde008a772875960e0088d524a6a77206f80fa08783c20228dde0088d523868be69dca246072996225e82326bb82372a49b1e3dd9a5908cc022354929a0378dde8918dfa8d69bda425835e74c89fe3ae9d82978905e5ed8cc1080c2029169d21056c08a60840fb0088d524a680de377a772875a246087815a03e956a50797465d2908e3a290d64368026343922e32e97363c588421b5834e5ba8d2603ca76d03ec022377a1d655c8022354929a5d98dde0088d523868be6056821e1d1a7724a680de08c908e03ea246260922e12a906e50a975e03c96f20f88e8908ccf0e056c21e37780223548e1a2f9929a9dca1d6891815a5d1974a2fa975a3468a922ee931647a9d7a27689de5cd821a5c3421f3778022652a77205a421b425835e2188ad222c41eb0f2973d03edc4e46280f9078c08a5ac40230088d4e0af41bf5d9808a6c1416b608808a5b941572ffa45a95041374b792e24c1a27e04d8bad04fc932) (ReplayFast.packedGroup 6 0x57381de568416300d8462052c066015958103ec0361188066006961d02ec3c221f403b019803e00d8d4e008894e05281920f0803a589846254c811202e9532118a3ea3138be65b09b4251c8a9269b8f7653481d267740bb09ea626053905203d8a3261c8772629403b00f8192052806601580363538022253897200e811231e8d2602ea3ea03e96c28f68df25898b9a69b9ab631390860d390d24ef9b4103ec1ba65a827a68d40bb117846206a9559019c03e00d894e05880660618c1a02e83c250d91c640080fa05f970a04489a2373967e068417f00f894e03e80ba0f0806650d91be089a56a51a8162061801a00d8022117817e068811200d8d4e00896965a085de61c81b225d936a3b8801e2d841a3739968905fc3c250d91c65be920e51a8c1a0618dd608b89ee35380ee34d8346268839296c81120bc82fa37688d22318b6223da6962949db64e08ad503ec03e0198162061822e006803627b897e00e811229580fa117817d02ec1620198c1a00f8186015803625380ba5c2811226880d259497d2937947241497e69408ff207240bb019816200f801a0158036008894e1178a1e01b9652061822e03b89a2044a3c623488c631a9dc276e90fe774915276b86a65f290264068fc6772a4fa773406f00d845e27b897e00e817d019c16200f8036008894e01b970a044806606480d20f096c268794728ba80ba69b4193015802260b406f058803e006805600d8022117806e044820a5b0982e0d19a1e0be985e46a822698798962e6416300f801a00d8d4e25381625c2811205281920f0946a699987241491c25ae8caa2159471064c01a0159829058c03e006805600d894e117814a60a83c250d91be08996ba59b803617789766ac414b00680226ca40fb5c28036008897e08d861101bc036117803e00896c2019c056008894e03b814e60b403f006805600d802200f806601b975e5d8970a044a3ea55c96465b98c4e08f97665ce85de421834e1db82cd01bc06e008803600f80665d8970a044a3ea55c8c4e5d98fae177a5e625f83025ca406f006975d019c03e00d846255c403f064806e00d803e5c281128fa8be60068056253975e59196e69379052373931a4a085de25d897e06897428f680665ca83ca246878e5ce406f064803600fa2aa36f970a044801a015894e5d796e603b8346177897625f97425ca98c60c0a18e1fb9ce100fc0360068056353894e5d780fa5b98d36177897625f97425ca89ce0f2932263198525ce878a06c9721006c14a334970a8fa806e006803e00d93e2353955e58a8fae05895d651c95e63f9818d052c01a00f80364f8845e557406f00680364f89571006c14a00f805600d8022253806e5c28cd200682420f09b9251a96c669d87c28f64243015806e334814a00d803e5c2a3ea353965260d8fae05897d251c97e6072cfe66259805006d70a250a3ea2f98cd22ac982e5b0801a0f095e23eb82f256c836101bc14a00f80364f880563538022253845e5b0965217781863099b9225d96c601ba25e2a58c468b49ef9058d5e221582d242f8b02708414b00f8df20158036008976203ea3ea5c2a2aa3348be60448dbe5b9976631e8b220728fae9919312177897606897420f28d8103ec036117964500fc0fa00f8cd205240fb00d824200f970a04480fa0de93e200880d20cd816100fc0fa0908dd600d93e2015894e00f824a3dca25e37681c204482fe0879581092c03e052c03609080fa4f88dd6015894e58a95822fc8fae0f0814a5759d960be90fa14183f9052c05600d894e25c803a052811102ccbe68f1811100fc03609080fa4f88d4e008894e061803e3dca25e93c8a963118dda070824a8b481120bf83f247191ca40091961c98a526d28b0a03580b23ce825a4e28b427a9403f03e8c2600d8242375805625385de25d897e00f9b926b0909a688403f60d8fae601803e5f4424b01d968d090c03603e837a4f880565b995720d18c2609097663dc8c46376811203483365ca83027e888c2236973a94a96f1090cc262c88fae6fa83ca625974103ec1920158036008894e03e8f728978dbe37681c204482fe60b821f0f08a6d06ad96a57c40fb00d81924f8805600896266d0982e072a412177814625d9ab5015c05603e8d2e5b4405703e8036253821e114a2aa365921e36f970a04497726a389120d282fe34a818606a83f20159b3e47188ce40098fa3288f3a8dd421f03e81b70089b5103ec036114a2aa365970a044a5aa35380fa4f88db298f80d208781b609282425a296ba5b196820c2a671090c0de090424b96a8b560a19d61090d64650a843d06dc0d200d84525c281128aa8d9648780fa4f88db298f81b608782420bf837a0cd898a1db8fe2008824a29582367e2900a7f0424b09b99d9090c1a25d7973a5d990f65c8421f03480fa36c80de00d84528aa8d9698f921e353a5aa008821e092942210f9641087c0d200d84528aa8d96487802206d976269b9a1e4999ab506dc0fa6798035)))) (q (q (q (ReplayFast.packedGroup 6 0x9ec08a696427700881c9078c022078426f0059be1034c2f603441cb022865d03ec08a008996103dda8e23398f901dc78a0724023177807630d8022005908e2098f0e27a8e8a4de8fa25288a26011811236d90d61c88d2295e93524d593624d6a27e483919a4e180f653e90528bc82d28838d563bb8f6610ea2e222c824d03dd65e505a0ee5ae81aa3c680f25b090322b5826a3de8a5205e816501dc02238285de4de826e34c8016372908e27a82763a2a5da01181120f18d924fb95a20bfa0ee5878f1a30a80f626a80fa4ed924237a962658a95e6294817a52c807671a42770058f0e57e844a28a426f0058a2a112955d008ce0a00841573518155096cd26678424f00598d9034c3ce034424b2018575090c016639423f3558955011c016011423b0068a2908dc01659a420b4228cb5077c0161a341cb005886506ec01626241b7005898106cc0165e141ab1d082ed068cc8e0d44197424a30504bcc8a04b40cb1f784dd025d0e6181402337285de0658ea605b911e30da3b24d4935689f920e5be80966a3834a71f98fa12d802200582d221b8f3a0bc985e6cf4097447a4c64de811234194fa025905203241971129011064c9b2149836a90f418f0058a2505fd11e6a341630058a29052db1e022977104cc9c227397e1008d05241e802103ecbfa4b09bfa8ec40d31e682d9005c016006994212940cb61c8d566cf40bf41da575005c01602289ee0068ac1005d942006899a53d908e005a7764238016715a309015ce8242381ae41da30900fd73a5bc9c7e55c4017650801a6c6801600f84e66a8403f23e89860058056006894e02f846e63596b25d5816a372a4c66c482fe00f9d3a053821e2e589c603580ea0709352674960e8ee87560b240bf005805602ec03a2a1409703d8c2a3c6986101bcc82350873100ed80a5189401005c01a6c696b24238056253825269697560d289ea6c4803a9178015019d07a0c94057650801a6c68056019806e00680962669cc6139a52a0b49aa241d80b9025c06601585c691c406f41e8d426154067015801a13980be53994ea5ab9a9e3c98f3a3cc87aa56a9aea025806e01999ce60793020d194326c040bf01584e60068f263ce8f32931899a6a89cc601b80bb0258d5a5ac801a2538ac200f91be2e582264d497ce8ee8c2a60340970319d2e037406f2669192130406741ba445015d9420068056019908e0b4905227a9b0e917801a6a796ae2538d0a5d44067015801a53a94e69be40576508056423a45e6a8405701596b227a801a25380664149cc63428ac1019c9ea006894e40d9a5a7318ac20d2803e0f180fe46f91c62e58226400935292a872695e8abe60340575ac89ea00680564148ac225383c61ef9cc5015c9ea006894e8bc90367318ac233b803e2e5935295e96026b8886a6b7403f0f1950d00dc0366c6403b64693665434037022976d008d4fa044401b006802254740273a5a565008d942006951e0068036008845a875805a364922e44484aa23f8f92215a4d1008c0363548026022801a0088dfa253803a10183c2423922e27a84aa23f906e0938056019962e00f94e2537943694791be97c91121ea822636b979e8c1406712a90520f0808a583808a50d91c64008dce6bb405712a84063c8805693ca25e3ef8fd20859d1a4af4057423808a03780564f6a6f5015db9206f403b00d8026022801a12a885633a982100dc0560098036022801a25396b273ba62500dc036009808a608844e00e403700680361018e2900dc036015c026022801a27a9b1100dc056009808a006894e05a96b2583922e3c380360bf9aa2696823a0f1834a3ce825246c4057009808a00680225a989ea6d19cee032403f60f808a025403b427801900dcd4e2638019009c01a50a942e1bf401b0088036006803a009a3ea5c2811200f80d26d480563139a2e1c49b65015c03a0088036006802600f80d26d4970a04480560f0963a1ec9a2d015c056006984d00fc036006803e008803a009801a015894e6d4984e58e9b926d98cd26cf403f4f89b3d009c03a006805600d8022253846200f806e58e845e1189b5261396d20618dd60f083fe472919647196fa2ac834626880ee009985e044901a40282f223488c67739dd21cea74500fc036118845e00e801a015894e00f984e58e83c26e4943646f82265b49b3e0659b6500fc01a06d403b5dc801b253803e00e803603e970a044814a00680ba8fa80d201980be31385de25d813268896c66b0830a51c90d2273945269d9d164c641333eb8eb204c830a46040bf55795d651c830a57994524c692828d4818d006c0fa8fa894e006803e019803a03480365c28112052961e3138dd60089b2e6868fae0c285de25d80be4268fe65ae9472699414b00d80fa5c281128fa803e034803a006805660a814a31397d21c4983503ec03e05883c203e8036287846211780d200e8dd6019894e55795d634d83464269d9602e82fa71ea5b257e89da277811223680d625d95e6) (ReplayFast.packedGroup 6 0x7269c963fe80f9045c8e64da98a103cc002004951e06b400301785de9318001036c0da03c8e0a04540db036a17a17740ff00481ae1158e0a05f878e0d3a00e88188be0bc99b634140f30179672036ce0a03680f203f8117547816d03fc0fe447951e6b640ff5478dca3829c9a725895a3199d963018c2a2719c8a72d97a601840db0178e0a03689ea05b40db03685dd000c0023208d4229c907a32c82d2082a20e97893de09340f3017801260180f2053943e50e9dda06b40f3017801227a81ad02bca6632c823e315906a04540a700b8b81017c0fe0448d22029805e03c87de3c380ae725947273d80f502bcd2202b40ff044805e02980fe41480f20c287de547812a6f6817e0d3911e6b6895a049412b02987de547805e04a9c95076ca2a28c875206e40ff0c29e2903cc112029830a017801237281ae30d8f0e95e8bb260140a702980f1032c2f645340a70328f0e0329cf6017811234880a603dc01238281ae01894c605f40a702987ba032c0ca03cc0125f4948a52180a60de805e0448d22726a52e343946630da2de68240cb73780f6032805e0448d2203c99c25319a4503cc0f603283c2017811203c99a630d8b5103dc0a6343801670980ca0178112382806220d80f370b82264d39275032c0a600481ae004943a50f89f67158f7d029c0a6017811234880ca02bc0ae30da3b9032c0f25a240af4d596fa4d48b964d382260f082fe0d1a4125f5a5c1029c01203c97d1017c05e3c380a6382816d029c05e3c38112078830a02b8d220048e0a06b80a603294d2018911e6a3834e2748b3288187fa203882207740cb00481ae3489c966f0911e6a380f6230999a99a8f9a2d18c0630a9b5207697a66cf40a704481e202b80ca725911e03f894e02940ff00481ae0d183c2382830a3488dca8ba80fe71ea6264718b962369052400935234187268ee905a2af9b3d078c0ae0178f0e72641df115a00e7f49c0e7d441d727484a102bc05e3c38e0a05b9d3e02b41cb6d981ee6cf40af0178016619811207280ae44781d63c380ae03dc34e4478d227259a06274a2de7529c8630a80f66d9a39e6cf41d73c39a8d072c05e3c380d106bd11e61340af1eba5468e8909607796ee340823602b90c5049c9be881405f049951e017414f00497d20e29651049c016017811234885de03c81269c3801234393ea56093ee57395e68b78c0630a962a67c961d03cc0160048e0a28a846a029ceae28a405f20d811203c80d24478d22372805e726830a7538c9641491be2e59bda88382264d4a4aa95e95ea30a84567809a69017c0d24478d2237283b6726895a7538c96414905646f91c62e58226400935292aa34e95e8c2a06b9c7a053821e236805e029916688841af5a68bf65af40d344780d103cc5de382816e036c0169af40d3004984d032c4560d7833a32a82e28fb40571d0873661f40130048f0e032401300480220229aa100ec0f2506401300488fa0088e0a00e801669e8009004ce0a00888fa00e80560428011032c0220724057382802223e803a032802238280160029f62004808a0348d5e53d822e0058e0a197908e83ba2f2015978290384c24448e2e41b92be35687829b1911607584ba3da873613a867283240d302280226c480aa48a93624668c2e0048d5e382801600280220d5808a197a2f2015905235693761cd83ed032c02238280160028012022960e23e808a69e895a3579a1253d81e5008c0125958021028c9ba08140230048b560358e360bc80221108356372929610d83be0708a2a28c894e1c883fa472919630d8265008c01238d8b5601f8d5e008917611083563818e0a05b92460c494420188d060289d3e1f29fa67268e6606580ca5de894606e90ae1db872e20040bf424a3a5008c306004c0be022865e004951e00840c323680ea7784007030a2e20019c11008c0da0348022382816e06b911e34c9a8e30d96fe4e841af0088e0a05b80d203682fa06b8012381836e798909607088b273d8062078a52a44787362549b3d078c16e341806e01a88da03a833677841af03480220368e0a05b812b44780fb6b68c3631940db0049c99034dc9602fc01254740230088f0e02f844a5aa40bf0048e0a00ec08a06d800a2c7895a6a84023022865e11280120088a9a4f5a51a7258fe21129c9a4479baa6a388c280b40230089c960049c9a4479a8e35a9ad9008c012112a13a1128e1e45181ba28887724f94013382802200e8476072910e97f908e382808a37296b26a8827a0918d320f1834a53b8c368ee93524d589e22e5a27e5be9cc61c982fe328a5c2034985e0e18eaa036801102ac08a6bb403b09d81e203e8022423803a2789cc500ec08a00e9a5a0d282fe02a9af63078c12490937699a9aee294905204a825102ac08a02a8c2a3019aee63f9cbd02ac1a60bf808a382803a696834a00594f6266937699a905209482d28bc84b61da80be09b8f2633b997606b80aa21aa2a100ec4c260294022a190da07d81fa9df8039)) (q (ReplayFast.packedGroup 6 0x3318cca34d91025878d763dc8bae58a402755796525b4968235383c256d96c2891929a03e402311480ce33d90a600990c5007c0fe001801a00f8046008a70e114801d008c01a9c3845e1148021011c0fe00184521178dfa353908e12a8046431401f007845e11480223538dfa23381260448c8207e98aa01780625f2a71a613406303a88ce0f081da98791de5be9c760e08cca0be8105017d58258ea2ee57340235a5965255796d203d9681007d7e657999a603a80b1001c00603f801e11a805e425836e22c80ba00f80223a9816e03a9ad26dd874201d8016931a70e044806201a82fe3ec89ca77a9e669bc887501dc46a0089a2a07982fa2368a1e7e09bee788400703f801e11a805e71b8005017c0fe00f801e11a805e00896ce6a196326b480ea233874201d9b7627088ce8539e3a1d4806a028806101dd54254e951e3a7a0ee52881420779e39017c0223c39c6e0648ea60189a866629b75007c11603f844200f8d5e017835e6f6a35a03480ca9c398a200580768a0904262d8ee232283b20078af60d68d8638c40cb000835e4258d5e05b844201881d65fa80da00281e69cb811231e8dd26b49b76611953654f83c64348fb235f85d237ca56a05181c61b78b964bd91e247a85da17589060609e764f28a421b8910213b8cde032913d036ca1e04a40d36f689761ee9c6e51c80d2036405f04580fe110803e017875271b80026b49b766a19846434813288691da663990a0639a29017c11605b80fe110803e01781ae611405f018805e6dd9a8603dcfb208f405f017817e03d810a3329c9a22f92a9045d0ee03f844200f89ee3c380de34389f63df80029c3800a07581e205396326a189ea0448c7a37481160f198468ed8df644b99fe47691e273f93ce13a81c679d872a1b6a4ee3ea890a1758b264bd41173c394b652e9c5500fc1b2353811642590c63c5801a9c380fe114845e00f964655c97725b9972203a834695389de4788416465975e95ca2463099761045c0fe06c8452117803e59182061d495725dc81165ce42070068a2506cc23600fc0fe42380de9c3803e1148d4e4318026423803e35390c612a80fe114845e38080470dd804500fc0fe037803e34380ba11a40df005951d00fd08e037951e2788112591976e370803d028c8ce02840df9c380fe4188f7e27d8d5e423951e3a7882641b8daa4368f923bb8fde8e2839a06c89f1009cd4e222a3de20e980a0098dae3e480de085a25107ed07a27882d2424a55902cc346071a41247791e25be919604080b295c4007381836e01b909622ca3ee0019e6107dcd5602f41ef4248d5672741db27489da681414f053980205399be2749a41058d15696ea3a104ac8b27449d0e1cc41175b9926e5c840cf8f790da36b8daa60290a63809ba251888763c187320338fde3858bd9011d51e71589ea01140ff08180fe04a81625e281ee28a801607693e600680620008ea605b80ea6dd811661141ef0588a2a0068235045c9de0719dfe0459f09058c0fe058883903fc23a08180fe561817e6a140ff07d80fe561812a3a988ce07b87527ff874205b41ef233a02232781ee27099bd07dc0fe561812a7648ea6233a02207d81926e09fe507dc1f627589da5f141f7651984903fd58604a81fa00080fe1d496462339ffe44781f507ed58604a9d9203f805e3208d4272588ce71798aa7f984ea018412b04a864607e9586341412b08e8d5e04a835e32aa3aa4258a2a25d9872076806a7fc4237087976d04ac23628a894e00589760009a8654e954268a9ad222f951e52f9b7604a984508fc9d648ca21908dd76e561821f4479771081c64628c41fb0068a3504ad0d204a414f05397e227199a1053c9be302412b421851d049cd2a0bf812604a814d07dc74255d41f36b49b766a19a2a49996cd07bc9d632740ff5918d3203f41e700281e36b4895a68a41df6b499fe26e9a85075c72e1d095c9053d5825f997ca03a834a4d1a5960e3412b75289de13f41276a39a06075984d045d1866454107225999503fd73a55c97725c88d7259140fb5b4968255796ba08096c5036c0a60d79bfe01b909641c8da222c94aa23540d30858f41029c7c62bb406f425806e22c4003017899e000883501dd36a3b880a60ec4003017800203680d201d810a41183c6726817e25689be92a810603f91da434963a2e594366d4407703480da01d9c9a05f8a3a725407703480da017907a278820a42085de09384b66f08e0a05f9c9634189be92a88ce47795ae49a82f201d8891036c05e931911e68b895a0009b5238285de03480da0d78d4242590c6082888a320a17a58e85d26e480627229cda07ca0d1036c05e9318dca7269c963fe8c663079b51000c00254780da20d40f30d191b9036c00254780f200080da0178dca726895a03e817e26fa4aa0d38106089a206434934e0bc934272a40fb03e805e3509872045909603e835e017820a03c80020368e0a72d8b6a01881f2736a26503ec00203c80da5478dca) (ReplayFast.packedGroup 6 0x41a90728f1970a3208dfa119801600a804a3d4a7463f58f023bf816e107a2ad012d06a23e802a05d960e01890728f1970a3208d4e0068dfa01280e63e280a2891816e6bb80b610780ee9788075012d06a23e802a41e8dda5c28c820068dfa3d6a33601b8f5e107804e0128ffe862a132243a1cd013c176583a3c6320801a37e90ae47380b606d9aed00acf5643a4017022817641e9a1225688fa077960e0f1906a006804e43a8f62005a2462b78bb63388a4e3ce98d5005c04e41a88fa43a8f6236d808a41e9a1205d81de5c28466256960e0188dda353801a6bb80ee023802a4eba46a005408f0239e59013c08a05d907a684895a23e81de583806241a90728f1801a01381426bb8c6a03b8b2e03980a202d9e5a3fc900e7978eee79541430be895a41a907a4148dda353801a37ea2462b7842e05c9e3e19f924e471849a0eb87224968832463a52a23081b9013c8fa077970a119808a41e9a12256806241a90728f18dda320801a37e8dba0f583d210787d601381f602891ce05090264038ffe85a8902069a1f5050ca4e8608f6a84d404f23e81de41ea3c631a804e61a9a0d013c08a23e81de5839aee05d80ee8f18c6a41e9a120be895a0188dda0068dfa2e7888e29d804e05381527ee9de6403814216d9fb5054c08a41e9a1225688fa077801a493810a3da808205482fa05fa16d053c06241a90720538aaa02841df41a907a8f18dda5c28c82353801a37ea1d688982be31382ba0a980f64e4a69638c9d862c3924e2c49955076c1863eb8e424069b1501ec07a886834e10341d71cf874258341c7375818622d88160bc92fa237402f20a8022734a74a239802e0b9a3cd008c0221ff40c741d80c506ec08a5779692695999e0678fb66939d8e8919a5101dc07679740bb01880b906dc0ee33541b3238808a31441af05a9b125d59b0602a96b20bf893d069c6ee17b4193514a40a2d640b737680b500ecc3200e40ab02a975d063c0ae0b441830099a32635417f59e955505bcb7a89e416334896762fb400300081b5054dfc64069f8d053c0e611f41470e6819504ce642177412b09085dd049c676177411719e85dd044d396177410f3e085dd042c5fa177410718085dd03fe3c65c2901e46984660c8a59102fe246353801a37e8c463dc8cd293ca25e2a58d8a08484268b4988a31f80be9d18f3a17b878249340fb37c90860d2966261740f71a085dd03ccaba2ad8269005c0161a740e70059665031c01603140e3005a0ed037c01604340db005a561034c01694940cf0059d25032c0161e840c3005884102ec0161bf40b3005a51d02bc0164af40a70058bcd028c0163a1404f005804d01dcffe795406f32282e901ac96e8c28335000c00206e4063009805f53c808a50a402300885f1011cd922e34017005802700085dd005d4f6022942d000c00208b8026253801a0058976018806e01a9b76611976e54e954268a953654f9ad20f089ce0178ea64349d9601182fa98783463758f4604491da47798c601d8b9666396fa1e59b3a0fc891e34d81520e180e6038406f01b800101dc1a637880ad01bc44a84e406b018802625d801a01a40630378025017e17a000403f89f8b969708b3e1c940279af8001008c7fe092880a1f89f65007e4067404007351a3469a597f29814003001937a00f80060078022009805e000976e68a96326b49b765b390d20be909694a9b3a03b8d3601898460db8ed222a99fe1e289ca0ee928a66396fa4ee83863378fb2440406359ba23a03c400301780220004027008801e001835e0094003000821d017c83a007c0061d9805e0078996018806b0008235018c1f25db401f0078005017d51e008805e0009a2a6a1953a5509ad26dda3524a38ba288694be611405f5478235011d76e53596cd00fc03e00140433c99ca500fc01a9b6402735790966f6a35a62888b24da85a68db40230018766265401f4de951d001c0fe001801e5bc95a2009845e114965e5e3803e008989100fc01a9c3402358698de00f98fa56d802100fc8a6630a2465924027007800600980ba3414027007800603f846a3438d05007c00603f96f256898ae007801a1178452597978e009a70e62440275869cfe637802389198e1007d8f63418f0e0004007001801a007a70e03f84521178dfa00f8022009804656097ca6138d4e653909603a8fb2414804260190d2272805e044a24a931881e5f488da2569e35017cdd20bf94fa7388fa64c6404303a8d4e2229096431994e1d097ca37e80a6058907e76097d2376a3c620780420be88da0cf8be678e9e0e46d86ca69c404703f803e001845e114801a007a70e008802637e8d4e6539096431888a414804647081123208dda931a3c6207820a0108be66049096431a4c664f80ea9c3899601b87220d9805e0719bbe904405f03a9a0666582fa23680c278e832e43fa6762219e45011d94e414834658e95ce3ec89de94291da47891ea89f93124f294fa0448dda931a3c65758be62369c02))) (q (q (ReplayFast.packedGroup 6 0x8a1815a0d19b120bfa6228898d8a3179af637e8fe2020802201080d6012817a0b1819a0038a5264187263e6931a089a41200a84ce63385727dd402b3538c5e012817a0b1819a0af82d26538f2e188802d003ce0e0038029012c3c234a82fe970934a4718a524008e0e53e8d128da40430d183c234a82fe022838646a9b1e06f99d20899d2100bc3460bf808a0b1802a294990697a8f9a7c09f760249df100ac346022802a633804200b8f9a843855a79c40436669eca1569dd100bcb4e2d1a1fe8449e7e0a58546831402b7d09f3e2d19e8d008c3460f08df634a8ab231e81c209f879e90492a647691de4788a8e2a7803e4bc931208a8d7643c8bbe072401b8898d8e988801a93ca25e07f82720a28c7e648923a493401f0228d4e005960e0af9af60019b120069aee3498a56007a75a3138db205d8e1a05682fe1c98d8e0f083464c6932a4d2822618b817a904810207080d62f682c62f78aa2733921a3ca8111007c08a0019b12353801658382be6bd8dd20528a5630581be8988a923eb930e457920e4038259005c08a0019b1231e8d4e00581760bf8d2a052801e6bb8c320089af64a681ae06f819e2a48fae67480fa69690963b490be635905204d8819007c14a017808a0019b12005817634a82fe08b801a8919af6309818600b81be0768fae056802a414801e53e9d0293f901a4c693260ef83c6294a62a4c191966a899d28efa6c20498a8e03580ea025903e2c580c2635402b06f8b220bf8dd2022802a01081020d2994e69640430618c2646b91b64bf91962d7901a9b0402b02280d603a98d63ce933e2c6802a2c5402f33480be1194017052808a0019b12012822e353805e0138016111994a33aa44e758a4ba377807e3fd80de0838139005c08a0139aee30c805e0019b120128d4e006815a0059af6061802e56d81aa0bc99d263580420609ba604a805241497de6a6405304a810a02b40170058159013c08a08b8d4e891804e6bd8d8e3098d2e05681da56d81be67496f68948c462a5a4f2635a2d21be81d67b6404b0229a120129aee8919af60618c260c28dd208b80063539b1e01484460d59d6202f9daa07081be63587f60759316466825e035a4b9014c04e363808a6c7a2466bd8186309822e05683c207683f606f91ca5bda25246598d607081d6098404f0229b1e8919af6309994a3dc815a07681bd012c30a022804a6bd8dde652815a0059b1d012cc3200bc18637583de5148a56046401f0618d2a007402306186564068191001cdda35380064dfa3c65c2801a008a2260af82ba0a9939203d40233538dda00193b24df809a8f180224a6a591008c08a5c28006008815a11181765838dda353937e4ec82f28f1802b2948be635381be00a825602a402b0228d3603b8a922b390be4bb909618b9a5a0d2985d008cdda353937e4eca3c65c28c820068dfa022840611980fe6f6806232e9a120c5839a891929a29c8b722dd806a08281960b487d20398f3e1fc85ae045924e3f8822202081b2041813e7ce40078f18be6376808a41e9a12001994a875960e052816a0059af607195b606f99d23dc821a01e9a59005c3c2353808a891929a6bb81be14682020d399d20869a59001c14a022907a68481760be80066a880628f18dda5c28d4e37e801606f8f72313929a6bb960e1199af623188d203b83da0618b0e76c9dce32b8ff240396227748eee029401741e808a05d80066a89a1241aa3c62f9970a3768d4e0068fae0089aee34d8a920629a5a00582be11382ba0a382a66bd816a03d852214c99d25f097f5005c08a05d8d36583846603b801671c402341e808a0019aa241aa3c62f98dda006a24688980522b79af658381862c880161fd930a4c592fe4668b5e4068261005c1c207399d201c8131001c08a41e9a123768d4e00688fa077960e25680063dc929a6bb801605d88c623480ee76f81866bd4017353929a3768f7223e907a684906a5c2801a65281560058022425863a0ec402323e9a1204f87ce85f878e6964017376801a0d7839a04f87ce23d9c06866809e2584007022907a684895a23e81de018906a41ca3c6376970a3208d4e0068dfa005994a00a804e00880c2028800607ba5e231a835e0e6811e00b402300688fa022907a684895a0058dda652802a01390ae8f1970a3208d4e37e8e62008812e01282320e6813e7ea8b8a85f404f8d6813e871900e872404b0188dda37e80a63208d4e42b91ce11f81a20ca882d008c02a3768016652808a41e9a1225688fa41a90728f18c82353801a37e804a42b8022473847e3cf81a22ab87d612f813e8738ff2872402300688fa022907a684895a376994a012906a8f1970a0d7839a04f87ce23d80227eaa1ce2ba81223ca900a7b5402b3768016652808a41e9a1225688fa077a3c65c28c820068dfa00a8f520438c6a0128aea17991cd012e35a04fa1ce3ffa1c500ac06241a90728f18dda5c28c823538dfa3e280a22dc814638c4017022907a684895a23e81de) (ReplayFast.packedGroup 4 0x36a8d923e8908e38083ca0038a0a35080d202c8d6672fa4da2718c06074834270c8419005ceba032400f009800a73180ba266912a3a7800e0389aed003c002002802602e899a4238c2a9dd8dc24148f0e44a9aa25ac922272e99d20319a11000c2d2009800a02e899a0059cc644a80023a790d62098f623c38f1603280ce0308ebe003801360880125d5400f44a9aee30a80ba4458d226a890ce003a57a27e93564d88166011920e466939e05e847a31c80323f4805600e80f271140173a78d924238a0a0368325003e57a4d3822637180ba0f2a4aa0589a5a6c19bda3f496b24888d65002c02602e8035000ce9e43588263d88f0e547802602e8002002803669e939e0228012003908e05a9aa212e80667318d220638dca3f28fce72f8d6630189c6074a73a70e940d003c00e0f18085003c1ea5b54007129808a35380066c4801658382be6bd801e0168c5e8a181760568df60f08346003801a070802a987802e46b8102035804a05e802100bc08a00f90fa6c7402b47691de2e596fa970810205e80d6008d21a0b1401b001808a005960e35382be007801a8a1815a01681766bda41247893126c787f606f400f001808a005960e35382be007801a0168176)) (q (ReplayFast.packedGroup 1 0x202e802600140030098001001c0060574003129800a44a802600488263a790d602e802626680020058f0e002912a6a88db6) (ReplayFast.packedGroup 0 0x0)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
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
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z387:=zu 7 1 [6,15,23] (by decide)
  have Z388:=zu 7 1 [6,15,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z393:=zu 7 1 [5,15,23] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z396:=zu 7 1 [3,15,23] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z399:=zu 7 1 [15,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z751:=zu 14 1 [15,12,10] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z808:=zu 15 1 [14,11,7] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z820:=zu 15 1 [11,7,31] (by decide)
  have Z821:=zu 15 1 [11,7,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z942:=zu 18 0 [19,22,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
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
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1184:=zu 22 1 [23,6,54] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1200:=zl 22 1 [20,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1228:=zu 23 1 [22,21,19] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1230:=zu 23 1 [22,21,7] (by decide)
  have Z1232:=zu 23 1 [22,19,31] (by decide)
  have Z1233:=zu 23 1 [22,19,7] (by decide)
  have Z1235:=zu 23 1 [22,31,7] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1239:=zu 23 1 [21,19,7] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1249:=zl 23 1 [22,21,19,31,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1257:=zu 24 0 [25,26,8] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1595:=zl 30 0 [31,28,26,14,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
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
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2829:=zu 54 1 [52,38,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  intro h16 h22 h56 h62 h64 h78 h92 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u60 := (R u124 (m.sepC 59 (by decide)) 124)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s37264 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(R u56 (zu 55 0 [54,51,23] (by decide)) 56),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨(R Z697 u16 16),(zp true [11,31] [32] 0 1 (by decide)),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1316,(zp true [14,28,47] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2056,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2056,Z2056⟩⟩,⟨⟨Z165,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),Z165⟩,⟨Z962,(zp true [35,41] [32] 0 1 (by decide)),Z962,Z962⟩,⟨Z1468,(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),Z1468,Z1468⟩,⟨bk107.1.2.2.1.1,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z340,(zb 17 5 (by decide)),Z340,Z340⟩,⟨Z1077,(zp true [7,31,35] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨(R u64 Z1632 64),(zp true [22,47,62] [] 0 0 (by decide)),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z475,(zb 37 3 (by decide)),Z475,Z475⟩,⟨Z1187,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1187,Z1187⟩,⟨Z1882,(zp true [31,38,47] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.1.2.1,(zp false [6,9,54] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,bk113.2.2.2.1.2.1,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.2⟩,⟨Z809,(zp true [19,35] [32] 0 1 (by decide)),Z809,Z809⟩,⟨Z1341,(zp true [14,41,62] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2079,(R (zp false [9,27] [46] 0 1 (by decide)) u92 92),Z2079,Z2079⟩⟩,⟨⟨Z192,(m.conC 2 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),Z192⟩,⟨Z991,(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),Z991,Z991⟩,⟨(R Z1516 u95 95),(R (R (R (zp true [21,26,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u124 bk107.2.1.2.2.1.1 124),(R (zp false [27,33] [46] 0 1 (by decide)) u92 92),(R u124 bk107.2.1.2.2.1.1 124),(R u124 bk107.2.1.2.2.1.1 124)⟩⟩,⟨⟨Z360,(zb 23 2 (by decide)),Z360,Z360⟩,⟨Z1131,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z1131,Z1131⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [26,28,47] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z512,(zb 44 1 (by decide)),Z512,Z512⟩,⟨(R u56 Z1220 56),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z1955,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1955,Z1955⟩,⟨Z2681,(zp false [6,39,54] [] 0 0 (by decide)),Z2681,Z2681⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(m.sepC 58 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [25,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1365,(zp true [19,22,35] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨Z258,(zb 6 1 (by decide)),(zp false [24,29,51] [] 0 0 (by decide)),Z258⟩,⟨Z1007,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1007,Z1007⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (R (zp true [21,41,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u45 Z2312 45),(R (zp false [30,53] [46] 0 1 (by decide)) u95 95),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z385,(zb 28 0 (by decide)),Z385,Z385⟩,⟨Z1147,(R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1147,Z1147⟩,⟨Z1780,(zp true [26,41,62] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk113.1.1.1.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨(R Z586 u16 16),(m.conC 3 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1252 u120 120),(zp true [14,19,28] [] 0 0 (by decide)),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z1986,(R (zp false [3,15] [46] 0 1 (by decide)) u16 16),Z1986,Z1986⟩,⟨Z2770,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2770,Z2770⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R u124 (R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92) 124),(R (zp false [17,30,54] [] 0 0 (by decide)) u95 95),bk65.2.1.1.2.1.2⟩,⟨Z924,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),Z924,Z924⟩,⟨Z1416,(R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1416,Z1416⟩,⟨Z2206,(zp false [18,29] [40] 1 0 (by decide)),Z2206,Z2206⟩⟩,⟨⟨Z300,(zb 13 1 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u95 95),Z300⟩,⟨Z1038,(zp true [7,22,31] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1585,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1585,Z1585⟩,⟨bk45.2.2.1.1.2.1,(R (zp false [3,5,30] [] 0 0 (by decide)) u95 95),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩⟩,⟨⟨Z401,(m.conC 11 (by decide)),Z401,Z401⟩,⟨Z1163,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1163,Z1163⟩,⟨Z1852,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1852,Z1852⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(zb 62 3 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1292,(zp true [14,22,38] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨Z2028,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z2028,Z2028⟩,⟨Z2828,(zp false [9,33,54] [] 0 0 (by decide)),Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u56 (zu 55 0 [53,51,23] (by decide)) 56),(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),(R u1 Z18 1)⟩,⟨(R Z748 u16 16),(R (R (zp true [11,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1321,(zp true [14,31,37] [] 0 0 (by decide)),Z1321,Z1321⟩,⟨Z2060,(zp false [6,23] [46] 0 1 (by decide)),Z2060,Z2060⟩⟩,⟨⟨Z176,(R (R (zl 62 1 [63,60,54,46,30] (by decide)) u95 95) u128 128),(zp false [18,39,54] [] 0 0 (by decide)),Z176⟩,⟨Z970,(zp true [37,41] [32] 0 1 (by decide)),Z970,Z970⟩,⟨Z1487,(R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1487,Z1487⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [23,30] [46] 0 1 (by decide)) u95 95),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z346,(zb 18 3 (by decide)),Z346,Z346⟩,⟨Z1091,(zp true [7,31,62] [] 0 0 (by decide)),Z1091,Z1091⟩,⟨(R u64 Z1640 64),(R (R (zp true [25,31,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨Z2476,(zp false [3,18,29] [] 0 0 (by decide)),Z2476,Z2476⟩⟩,⟨⟨Z488,(zb 38 3 (by decide)),Z488,Z488⟩,⟨(R Z1196 u95 95),(R (zp true [13,22,35] [] 0 0 (by decide)) u78 78),(R Z1196 u95 95),(R Z1196 u95 95)⟩,⟨Z1886,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1886,Z1886⟩,⟨Z2626,(zp false [6,17,29] [] 0 0 (by decide)),Z2626,Z2626⟩⟩⟩,⟨⟨⟨Z35,(m.sepC 57 (by decide)),(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u95 95),Z35⟩,⟨Z813,(zp true [19,62] [32] 0 1 (by decide)),Z813,Z813⟩,⟨Z1351,(R (zp true [19,21,22] [] 0 0 (by decide)) u22 22),Z1351,Z1351⟩,⟨Z2086,(R (zp false [15,18] [46] 0 1 (by decide)) u16 16),Z2086,Z2086⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 5 (by decide)),(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),bk1.2.2.1.1.2.2⟩,⟨Z995,(zp true [7,11,22] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1520,(R (zp true [21,28,41] [] 0 0 (by decide)) u22 22),Z1520,Z1520⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩⟩,⟨⟨Z369,(zb 24 2 (by decide)),Z369,Z369⟩,⟨Z1135,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),Z1135,Z1135⟩,⟨Z1731,(zp true [26,31,37] [] 0 0 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 47 1 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1229,(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),Z1229,Z1229⟩,⟨Z1964,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1964,Z1964⟩,⟨bk113.2.2.1.2.1,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(R u124 bk107.2.2.2.1.2.2 124),(zp false [17,24,29] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [26,47] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1383,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1383,Z1383⟩,⟨Z2155,(zp false [17,29] [40] 1 0 (by decide)),Z2155,Z2155⟩⟩,⟨⟨Z276,(zb 7 2 (by decide)),(R (zp false [24,30,53] [] 0 0 (by decide)) u95 95),Z276⟩,⟨Z1016,(zp true [7,19,31] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1573,(zp true [22,25,47] [] 0 0 (by decide)),Z1573,Z1573⟩,⟨bk109.2.1.1.1.1,(zp false [33,53] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z389,(zb 29 0 (by decide)),Z389,Z389⟩,⟨Z1151,(zp true [11,26,31] [] 0 0 (by decide)),Z1151,Z1151⟩,⟨bk43.1.1.2.1.2.2,(zp true [28,31,35] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨(R Z590 u16 16),(zb 57 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1257,(zp true [14,19,62] [] 0 0 (by decide)),Z1257,Z1257⟩,⟨Z1991,(zp false [3,23] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R Z2783 u120 120),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩⟩,⟨⟨⟨Z139,bk45.2.2.2.2.1.2,(zp false [18,23,24] [] 0 0 (by decide)),Z139⟩,⟨Z930,(zp true [31,35] [32] 0 1 (by decide)),Z930,Z930⟩,⟨Z1424,(zp true [19,31,47] [] 0 0 (by decide)),Z1424,Z1424⟩,⟨bk43.1.2.2.1.2.1,(zp false [18,51] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z320,(zb 13 5 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u95 95),Z320⟩,⟨Z1042,(zp true [7,22,62] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1589,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1589,Z1589⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨Z406,(zb 33 3 (by decide)),Z406,Z406⟩,⟨Z1167,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1167,Z1167⟩,⟨Z1862,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1862,Z1862⟩,⟨bk113.2.1.1.1.1,(zp false [5,23,29] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [61] [16,32] 0 1 (by decide)) u62 62) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1304,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1304,Z1304⟩,⟨Z2041,(zp false [5,23] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨Z2833,(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),Z2833,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R u64 (R u56 (zu 55 0 [51,63,39] (by decide)) 56) 64),(R (R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92) u95 95),bk65.1.1.1.1.1⟩,⟨Z752,(R (zp true [13,37] [16] 1 0 (by decide)) u78 78),Z752,Z752⟩,⟨Z1325,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1325,Z1325⟩,⟨Z2064,(R (zp false [6,30] [46] 0 1 (by decide)) u95 95),Z2064,Z2064⟩⟩,⟨⟨Z184,(R u64 (R u56 (zu 63 0 [62,55,31] (by decide)) 56) 64),(R (zp false [20,29,30] [] 0 0 (by decide)) u95 95),Z184⟩,⟨Z982,(R (R (zp true [38,61] [16] 1 0 (by decide)) u62 62) u126 126),Z982,Z982⟩,⟨Z1497,(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),Z1497,Z1497⟩,⟨bk43.2.1.2.1.2.2,(zp false [23,51] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩⟩,⟨⟨Z350,(zb 20 1 (by decide)),Z350,Z350⟩,⟨Z1123,(zp true [7,37,38] [] 0 0 (by decide)),Z1123,Z1123⟩,⟨(R (R Z1672 u92 92) u95 95),(R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1672 u92 92) u95 95),(R (R Z1672 u92 92) u95 95)⟩,⟨(R Z2484 u128 128),(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩⟩,⟨⟨Z500,(zb 41 2 (by decide)),Z500,Z500⟩,⟨Z1201,(R (R (R (zp true [13,22,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1201,Z1201⟩,⟨bk45.1.1.2.2.1,(zp true [35,37,38] [] 0 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u124 Z2662 124),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zl 57 0 [56,61,49,41,25] (by decide)) u62 62),(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),bk1.1.2.2.1.2.1⟩,⟨Z823,(R (R (R (zp true [21,61] [32] 0 1 (by decide)) u22 22) u62 62) u126 126),Z823,Z823⟩,⟨(R Z1355 u92 92),(R (zp true [19,21,31] [] 0 0 (by decide)) u22 22),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2096 u120 120),(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 3 4 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z999,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨(R Z1540 u22 22),(R (R (R (zp true [21,31,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨bk45.1.2.2.2.1,(zp false [29,51] [46] 0 1 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 26 0 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1139,(R (zp true [11,21,28] [] 0 0 (by decide)) u22 22),Z1139,Z1139⟩,⟨Z1756,(zp true [26,35,37] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,30,39] [] 0 0 (by decide)) u95 95),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 47 5 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1235,(R (R (R (zp true [13,37,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1235,Z1235⟩,⟨Z1969,(zp true [38,47,62] [] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩⟩,⟨⟨⟨Z88,bk107.2.2.2.2.2.2,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z88⟩,⟨(R Z904 u22 22),(zp true [28,31] [16] 1 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1407 u92 92) u95 95),(zp true [19,26,28] [] 0 0 (by decide)),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨Z2178,(zp false [17,39] [46] 0 1 (by decide)),Z2178,Z2178⟩⟩,⟨⟨Z286,(zb 8 2 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z286⟩,⟨Z1022,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1022,Z1022⟩,⟨Z1577,(zp true [22,26,47] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.1.1.2,(zp false [51,54] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z393,(zb 30 1 (by decide)),Z393,Z393⟩,⟨Z1155,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1155,Z1155⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u62 62) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,9,39] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z602,(m.conC 8 (by decide)),Z602,Z602⟩,⟨Z1276,(R (zp true [14,21,28] [] 0 0 (by decide)) u22 22),Z1276,Z1276⟩,⟨Z1995,(R (zp false [3,30] [46] 0 1 (by decide)) u95 95),Z1995,Z1995⟩,⟨Z2787,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z150,bk109.2.2.1.2.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z150⟩,⟨Z934,(zp true [31,41] [32] 0 1 (by decide)),Z934,Z934⟩,⟨Z1434,(R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1434,Z1434⟩,⟨(R u43 Z2225 43),(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z326,(zb 14 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z326⟩,⟨(R Z1064 u22 22),(zp true [7,26,47] [] 0 0 (by decide)),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1594,(zp true [22,37,62] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk109.2.1.2.2.1,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 35 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1173,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1173,Z1173⟩,⟨Z1869,(zp true [31,35,38] [] 0 0 (by decide)),Z1869,Z1869⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,29,30] [] 0 0 (by decide)) u95 95),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [7,35] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1308,(zp true [14,26,47] [] 0 0 (by decide)),Z1308,Z1308⟩,⟨Z2048,(zp false [5,29] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R Z2837 u120 120),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u56 (zl 55 0 [54,53,51,39,23] (by decide)) 56),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.2.2.2⟩,⟨(R Z774 u95 95),(R (zp true [13,62] [32] 0 1 (by decide)) u78 78),(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1333,(zp true [14,38,47] [] 0 0 (by decide)),Z1333,Z1333⟩,⟨(R u56 Z2068 56),(zp false [6,54] [46] 0 1 (by decide)),(R u56 Z2068 56),(R u56 Z2068 56)⟩⟩,⟨⟨Z188,(m.conC 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z188⟩,⟨Z986,(zp true [41,62] [32] 0 1 (by decide)),Z986,Z986⟩,⟨Z1510,(R (zp true [21,26,28] [] 0 0 (by decide)) u22 22),Z1510,Z1510⟩,⟨bk43.2.1.2.2.1.2,(R (zp false [24,30] [46] 0 1 (by decide)) u95 95),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩⟩,⟨⟨Z354,(zb 22 3 (by decide)),Z354,Z354⟩,⟨Z1127,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1127,Z1127⟩,⟨(R (R (R Z1676 u92 92) u95 95) u128 128),(zp true [26,28,31] [] 0 0 (by decide)),(R (R (R Z1676 u92 92) u95 95) u128 128),(R (R (R Z1676 u92 92) u95 95) u128 128)⟩,⟨bk49.1.1.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z507 u78 78),(zb 42 1 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u56 Z1210 56),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u124 Z2669 124),(zp false [6,29,53] [] 0 0 (by decide)),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(R u124 (zu 57 1 [59,49,41] (by decide)) 124),(zp false [17,18,51] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R Z827 u78 78),(zp true [22,31] [32] 0 1 (by decide)),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1360,(zp true [19,22,25] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R Z2100 u120 120),(R (zp false [15,51] [46] 0 1 (by decide)) u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 5 2 (by decide)),(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk65.2.2.1.1.1⟩,⟨Z1003,(R (R (R (zp true [7,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1003,Z1003⟩,⟨Z1546,(R (zp true [21,38,47] [] 0 0 (by decide)) u22 22),Z1546,Z1546⟩,⟨bk45.1.2.1.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z381,(zb 27 0 (by decide)),Z381,Z381⟩,⟨Z1143,(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1143,Z1143⟩,⟨Z1774,(zp true [26,38,47] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.2.1.1.1,(zp false [3,33,54] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 51 5 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1244,(R (R (R (zp true [13,61,62] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1244,Z1244⟩,⟨Z1981,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1981,Z1981⟩,⟨bk113.2.1.2.2.2.1,(R (zp false [9,17,30] [] 0 0 (by decide)) u95 95),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R u124 (zu 59 1 [57,51,43] (by decide)) 124),(zp false [17,29,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨(R Z908 u22 22),(zp true [28,41] [32] 0 1 (by decide)),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R (R Z1411 u92 92) u95 95),(zp true [19,26,62] [] 0 0 (by decide)),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨Z2202,(zp false [17,57] [46] 0 1 (by decide)),Z2202,Z2202⟩⟩,⟨⟨(R Z295 u78 78),(zb 11 2 (by decide)),(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),(R Z295 u78 78)⟩,⟨Z1031,(R (zp true [7,21,28] [] 0 0 (by decide)) u22 22),Z1031,Z1031⟩,⟨Z1581,(zp true [22,28,37] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.1.2.1.1.2,(zp false [3,5,9] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z397,(zb 31 0 (by decide)),Z397,Z397⟩,⟨Z1159,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1159,Z1159⟩,⟨Z1837,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1837,Z1837⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z615 u92 92),(zb 62 0 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1283,(zp true [14,22,25] [] 0 0 (by decide)),Z1283,Z1283⟩,⟨Z2018,(zp false [3,53] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R u56 Z2796 56),(zp false [9,29,39] [] 0 0 (by decide)),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩⟩,⟨⟨⟨Z160,(R u64 (zu 62 0 [63,60,58] (by decide)) 64),(R (zp false [18,29,30] [] 0 0 (by decide)) u95 95),Z160⟩,⟨Z957,(R (R (zp true [31,61] [16] 1 0 (by decide)) u62 62) u126 126),Z957,Z957⟩,⟨(R Z1438 u60 60),(R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨bk107.2.1.1.1.1,(zp false [20,51] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z333,(zb 17 1 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z333⟩,⟨Z1070,(zp true [7,28,37] [] 0 0 (by decide)),Z1070,Z1070⟩,⟨Z1626,(zp true [22,38,62] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,9,54] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨Z459,(zb 36 1 (by decide)),Z459,Z459⟩,⟨Z1180,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1180,Z1180⟩,⟨Z1877,(zp true [31,35,62] [] 0 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.1.2.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨(R Z692 u16 16),(zp true [11,19] [32] 0 1 (by decide)),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1312,(zp true [14,28,35] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨(R u56 Z2052 56),(zp false [5,51] [46] 0 1 (by decide)),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u64 (R u56 Z2842 56) 64),(R (zp false [15,18,51] [] 0 0 (by decide)) u16 16),(R u64 (R u56 Z2842 56) 64),(R u64 (R u56 Z2842 56) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(R u64 (R u56 (zu 55 0 [54,63,39] (by decide)) 56) 64),(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u95 95),bk1.1.1.1.2.2.1⟩,⟨Z724,(zp true [11,35] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1318,(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1318,Z1318⟩,⟨(R u56 Z2057 56),(zp false [6,17] [46] 0 1 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩⟩,⟨⟨Z172,(zu 62 1 [60,58,54] (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),Z172⟩,⟨Z967,(R (R (zp true [35,61] [16] 1 0 (by decide)) u62 62) u126 126),Z967,Z967⟩,⟨Z1471,(R (zp true [21,22,28] [] 0 0 (by decide)) u22 22),Z1471,Z1471⟩,⟨bk107.2.1.1.1.2.2,(zp false [23,29] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z341,(zb 18 0 (by decide)),Z341,Z341⟩,⟨Z1083,(zp true [7,31,38] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R u64 Z1634 64),(R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,17,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z477,(zb 38 0 (by decide)),Z477,Z477⟩,⟨Z1190,(R (R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u22 22) u62 62) u78 78) u126 126),Z1190,Z1190⟩,⟨Z1883,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1883,Z1883⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,bk113.2.2.2.2.1.2,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.2⟩,⟨Z810,(zp true [19,47] [32] 0 1 (by decide)),Z810,Z810⟩,⟨Z1342,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1342,Z1342⟩,⟨Z2080,(R (zp false [9,30] [46] 0 1 (by decide)) u95 95),Z2080,Z2080⟩⟩,⟨⟨Z193,(m.conC 3 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),Z193⟩,⟨Z992,(zp true [47,62] [32] 0 1 (by decide)),Z992,Z992⟩,⟨Z1517,(R (zp true [21,26,62] [] 0 0 (by decide)) u22 22),Z1517,Z1517⟩,⟨bk107.2.1.2.1.1,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z363,(zb 23 4 (by decide)),Z363,Z363⟩,⟨Z1132,(R (R (R (zp true [11,13,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1132,Z1132⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 44 3 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨(R u56 Z1221 56),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z1956,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1956,Z1956⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,bk43.2.2.2.2.2.1,(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1371,(zp true [19,22,37] [] 0 0 (by decide)),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,23] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨Z262,(zb 6 4 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),Z262⟩,⟨Z1008,(zp true [7,14,62] [] 0 0 (by decide)),Z1008,Z1008⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [30,54] [46] 0 1 (by decide)) u95 95),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z386,(zb 28 1 (by decide)),Z386,Z386⟩,⟨Z1148,(zp true [11,25,31] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨Z1781,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2521 113),(zp false [3,51,53] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z587 u16 16),(zb 55 3 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1253 u120 120),(zp true [14,19,31] [] 0 0 (by decide)),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z1988,(zp false [3,17] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨Z2779,(zp false [9,23,29] [] 0 0 (by decide)),Z2779,Z2779⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R u124 (R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92) 124) u128 128),(zp false [17,39,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z926,(R (R (zp true [28,61] [32] 0 0 (by decide)) u62 62) u126 126),Z926,Z926⟩,⟨Z1418,(zp true [19,28,62] [] 0 0 (by decide)),Z1418,Z1418⟩,⟨bk43.1.2.2.2.1.2,(zp false [18,29] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩⟩,⟨⟨Z308,(zb 13 2 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u95 95),Z308⟩,⟨(R Z1039 u92 92),(zp true [7,22,35] [] 0 0 (by decide)),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1586,(zp true [22,28,62] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨bk45.2.2.1.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩⟩,⟨⟨Z402,(zb 33 0 (by decide)),Z402,Z402⟩,⟨Z1164,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1164,Z1164⟩,⟨Z1853,(zp true [28,38,62] [] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zb 62 4 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1293,(zp true [14,22,47] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2029,(zp false [5,17] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨Z2829,(zp false [9,53,54] [] 0 0 (by decide)),Z2829,Z2829⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(R u64 (R u56 (zu 55 0 [53,63,39] (by decide)) 56) 64),(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u95 95),bk65.1.1.1.1.2.1⟩,⟨(R Z749 u16 16),(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1322,(zp true [14,31,38] [] 0 0 (by decide)),Z1322,Z1322⟩,⟨(R u56 Z2061 56),(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),(R u56 Z2061 56),(R u56 Z2061 56)⟩⟩,⟨⟨Z178,(R (R (zl 62 1 [63,58,54,46,30] (by decide)) u95 95) u128 128),(zp false [20,23,29] [] 0 0 (by decide)),Z178⟩,⟨Z971,(R (R (zp true [37,61] [16] 1 0 (by decide)) u62 62) u126 126),Z971,Z971⟩,⟨Z1488,(R (zp true [21,22,62] [] 0 0 (by decide)) u22 22),Z1488,Z1488⟩,⟨bk107.1.2.1.2.2.1,(zp false [23,33] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z347,(zb 18 5 (by decide)),Z347,Z347⟩,⟨Z1093,(zp true [7,35,37] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨(R u64 Z1643 64),(zp true [25,35,37] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2479,(zp false [3,18,39] [] 0 0 (by decide)),Z2479,Z2479⟩⟩,⟨⟨Z489,(zb 38 5 (by decide)),Z489,Z489⟩,⟨Z1197,(R (zp true [13,22,37] [] 0 0 (by decide)) u78 78),Z1197,Z1197⟩,⟨Z1887,(zp true [31,41,62] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2628,(zp false [6,18,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zu 57 0 [49,41,25] (by decide)),(R (R (zp false [15,30,57] [] 0 0 (by decide)) u16 16) u95 95),bk1.1.2.1.2.1.2⟩,⟨Z820,(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),Z820,Z820⟩,⟨Z1352,(R (zp true [19,21,25] [] 0 0 (by decide)) u22 22),Z1352,Z1352⟩,⟨Z2088,(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),Z2088,Z2088⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 11 (by decide)),(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),bk1.2.2.1.2.2.2⟩,⟨Z996,(zp true [7,11,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1522,(R (zp true [21,28,47] [] 0 0 (by decide)) u22 22),Z1522,Z1522⟩,⟨(R u124 bk107.2.1.1.2.2.2 124),(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),(R u124 bk107.2.1.1.2.2.2 124),(R u124 bk107.2.1.1.2.2.2 124)⟩⟩,⟨⟨Z372,(zb 24 3 (by decide)),Z372,Z372⟩,⟨Z1136,(R (zp true [11,19,21] [] 0 0 (by decide)) u22 22),Z1136,Z1136⟩,⟨Z1742,(zp true [26,31,38] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 47 2 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1230,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1230,Z1230⟩,⟨Z1965,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1965,Z1965⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(R u124 bk107.2.2.2.1.2.1 124),(R (zp false [17,24,30] [] 0 0 (by decide)) u95 95),bk65.1.2.2.1.2.2⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1385,(zp true [19,22,62] [] 0 0 (by decide)),Z1385,Z1385⟩,⟨Z2175,(zp false [17,29] [46] 0 1 (by decide)),Z2175,Z2175⟩⟩,⟨⟨Z277,(zb 7 3 (by decide)),(R (zp false [24,30,54] [] 0 0 (by decide)) u95 95),Z277⟩,⟨Z1018,(zp true [7,19,37] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1574,(R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1574,Z1574⟩,⟨bk109.1.2.2.1.2,(zp false [39,51] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z390,(zb 29 2 (by decide)),Z390,Z390⟩,⟨Z1152,(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1152,Z1152⟩,⟨bk107.1.1.2.1.2.2,(zp true [28,31,37] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,9,23] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R Z591 u16 16),(zb 57 2 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1260,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1260,Z1260⟩,⟨Z1992,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1992,Z1992⟩,⟨(R (R Z2784 u120 120) u126 126),(zp false [9,24,29] [] 0 0 (by decide)),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z141,bk109.2.2.2.2.2.2,(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),Z141⟩,⟨Z931,(zp true [31,37] [32] 0 1 (by decide)),Z931,Z931⟩,⟨Z1425,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1425,Z1425⟩,⟨bk43.1.2.1.2.2.2,(zp false [18,53] [46] 0 1 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩⟩,⟨⟨Z321,(zb 14 0 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),Z321⟩,⟨Z1056,(R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1056,Z1056⟩,⟨Z1590,(zp true [22,31,62] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk45.2.1.2.1.1,(zp false [3,6,29] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 33 4 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1168,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1168,Z1168⟩,⟨Z1863,(zp true [28,47,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u95 95),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,19] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1305,(zp true [14,26,28] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨Z2043,(zp false [5,24] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨(R Z2834 u120 120),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u64 (R u56 (zu 55 0 [51,63,23] (by decide)) 56) 64),(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.1.2.2⟩,⟨Z755,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z755,Z755⟩,⟨Z1326,(zp true [14,31,62] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨(R u56 Z2065 56),(zp false [6,39] [46] 0 1 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩⟩,⟨⟨Z185,(R u64 (zu 63 0 [62,47,31] (by decide)) 64),(zp false [20,29,39] [] 0 0 (by decide)),Z185⟩,⟨Z983,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z983,Z983⟩,⟨Z1498,(R (zp true [21,25,41] [] 0 0 (by decide)) u22 22),Z1498,Z1498⟩,⟨bk43.2.1.2.1.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z351,(zb 20 2 (by decide)),Z351,Z351⟩,⟨Z1124,(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1124,Z1124⟩,⟨(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1673 u92 92) u95 95) u128 128),(R (R (R Z1673 u92 92) u95 95) u128 128)⟩,⟨(R Z2485 u128 128),(zp false [3,23,29] [] 0 0 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩⟩,⟨⟨Z501,(zb 41 3 (by decide)),Z501,Z501⟩,⟨Z1206,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1206,Z1206⟩,⟨Z1913,(zp true [35,37,47] [] 0 0 (by decide)),Z1913,Z1913⟩,⟨(R u124 Z2663 124),(R (zp false [6,29,30] [] 0 0 (by decide)) u95 95),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zl 57 0 [59,61,49,41,25] (by decide)) u60 60) u62 62),(zp false [17,18,23] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R Z824 u78 78),(zp true [22,25] [16] 1 0 (by decide)),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R Z1356 u92 92),(R (zp true [19,21,37] [] 0 0 (by decide)) u22 22),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2097,(R (R (zp false [15,30] [46] 0 1 (by decide)) u16 16) u95 95),Z2097,Z2097⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 3 5 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1000,(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),Z1000,Z1000⟩,⟨(R (R Z1541 u22 22) u62 62),(R (zp true [21,31,62] [] 0 0 (by decide)) u22 22),(R (R Z1541 u22 22) u62 62),(R (R Z1541 u22 22) u62 62)⟩,⟨bk45.2.1.1.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩⟩,⟨⟨(R Z378 u16 16),(zb 26 1 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1140,(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),Z1140,Z1140⟩,⟨Z1768,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1768,Z1768⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,30,54] [] 0 0 (by decide)) u95 95),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 48 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1238,(R (R (R (zp true [13,38,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1238,Z1238⟩,⟨Z1972,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1972,Z1972⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,bk107.2.2.2.2.2.1,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),bk1.2.1.2.1.2.2⟩,⟨(R Z905 u22 22),(zp true [28,31] [32] 0 1 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1408 u92 92) u95 95),(zp true [19,26,37] [] 0 0 (by decide)),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨Z2197,(zp false [17,51] [46] 0 1 (by decide)),Z2197,Z2197⟩⟩,⟨⟨Z289,(zb 9 0 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z289⟩,⟨Z1025,(zp true [7,19,62] [] 0 0 (by decide)),Z1025,Z1025⟩,⟨Z1578,(R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1578,Z1578⟩,⟨bk109.1.2.1.2.2.2,(zp false [53,54] [46] 0 1 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z394,(zb 30 2 (by decide)),Z394,Z394⟩,⟨Z1156,(zp true [11,31,37] [] 0 0 (by decide)),Z1156,Z1156⟩,⟨bk107.1.1.2.2.2.1,(zp true [28,31,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z609,(m.conC 0 (by decide)),Z609,Z609⟩,⟨Z1278,(R (zp true [14,21,31] [] 0 0 (by decide)) u22 22),Z1278,Z1278⟩,⟨Z1996,(zp false [3,39] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨(R u56 Z2790 56),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩⟩,⟨⟨⟨Z156,bk109.2.2.1.2.1,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z156⟩,⟨Z936,(zp true [31,47] [16] 1 0 (by decide)),Z936,Z936⟩,⟨(R Z1435 u60 60),(zp true [19,38,47] [] 0 0 (by decide)),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,29] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨Z328,(zb 14 4 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z328⟩,⟨(R Z1065 u22 22),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1595,(zp true [22,38,41] [] 0 0 (by decide)),Z1595,Z1595⟩,⟨(R (R Z2381 u78 78) u126 126),(zp false [3,9,29] [] 0 0 (by decide)),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 35 2 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1175,(R (R (R (zp true [13,14,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1175,Z1175⟩,⟨Z1873,(zp true [31,35,41] [] 0 0 (by decide)),Z1873,Z1873⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,37] [32] 0 1 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1309,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1309,Z1309⟩,⟨Z2049,(R (zp false [5,30] [40] 1 0 (by decide)) u95 95),Z2049,Z2049⟩,⟨(R Z2838 u120 120),(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.sepC 56 (by decide)),(R (R (zp false [15,29,30] [] 0 0 (by decide)) u16 16) u95 95),bk65.1.1.2.1.1⟩,⟨(R Z775 u95 95),(zp true [14,19] [32] 0 1 (by decide)),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1338,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1338,Z1338⟩,⟨(R u56 Z2069 56),(R (zp false [9,15] [46] 0 1 (by decide)) u16 16),(R u56 Z2069 56),(R u56 Z2069 56)⟩⟩,⟨⟨Z189,(zb 0 1 (by decide)),(R (zp false [20,30,51] [] 0 0 (by decide)) u95 95),Z189⟩,⟨Z988,(R (R (zp true [47,61] [16] 0 0 (by decide)) u62 62) u126 126),Z988,Z988⟩,⟨(R Z1513 u95 95),(R (zp true [21,26,31] [] 0 0 (by decide)) u22 22),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z356,(zb 22 5 (by decide)),Z356,Z356⟩,⟨Z1128,(zp true [7,47,62] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨(R (R Z1677 u92 92) u128 128),(zp true [26,28,37] [] 0 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z508 u78 78),(zb 42 2 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u56 Z1211 56),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1939,(zp true [35,41,62] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2670,(zp false [6,29,54] [] 0 0 (by decide)),Z2670,Z2670⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(R u124 (zu 57 1 [59,49,25] (by decide)) 124),(zp false [17,20,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R Z829 u78 78),(zp true [22,47] [32] 0 1 (by decide)),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1361,(zp true [19,22,26] [] 0 0 (by decide)),Z1361,Z1361⟩,⟨(R Z2101 u120 120),(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩⟩,⟨⟨Z244,(zb 5 3 (by decide)),(R (R (zp false [24,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z244⟩,⟨Z1004,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1004,Z1004⟩,⟨Z1547,(R (R (R (zp true [21,38,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1547,Z1547⟩,⟨bk45.1.2.1.2.2.1,(R (zp false [30,33] [46] 0 1 (by decide)) u95 95),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩⟩,⟨⟨Z382,(zb 27 1 (by decide)),Z382,Z382⟩,⟨Z1144,(zp true [11,22,25] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨Z1775,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1775,Z1775⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z559,(zb 53 0 (by decide)),Z559,Z559⟩,⟨(R Z1249 u120 120),(R (zp true [14,19,21] [] 0 0 (by decide)) u22 22),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z1982,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1982,Z1982⟩,⟨Z2731,(zp false [9,17,54] [] 0 0 (by decide)),Z2731,Z2731⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R u124 (zl 59 1 [58,57,63,51,43] (by decide)) 124) u128 128),(zp false [17,29,53] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z920,(zp true [28,47] [16] 1 0 (by decide)),Z920,Z920⟩,⟨(R Z1412 u95 95),(zp true [19,28,31] [] 0 0 (by decide)),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨Z2203,(zp false [18,20] [46] 0 1 (by decide)),Z2203,Z2203⟩⟩,⟨⟨(R Z297 u78 78),(zb 11 3 (by decide)),(R (R (zp false [27,30,39] [] 0 0 (by decide)) u92 92) u95 95),(R Z297 u78 78)⟩,⟨Z1034,(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1034,Z1034⟩,⟨Z1582,(zp true [22,28,38] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨bk109.2.1.2.1.1,(zp false [3,5,17] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z398,(zb 31 1 (by decide)),Z398,Z398⟩,⟨Z1160,(zp true [11,31,62] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1838,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1838,Z1838⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,15,33] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z616 u92 92),(m.conC 6 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1284,(zp true [14,22,26] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨Z2020,(zp false [3,54] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R u56 Z2797 56),(zp false [9,29,51] [] 0 0 (by decide)),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩⟩,⟨⟨⟨Z161,(R u64 (zu 62 0 [63,60,54] (by decide)) 64),(zp false [18,29,33] [] 0 0 (by decide)),Z161⟩,⟨Z958,(R (R (zp true [31,61] [32] 0 1 (by decide)) u62 62) u126 126),Z958,Z958⟩,⟨(R Z1439 u60 60),(R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨bk107.1.2.2.2.1.1,(zp false [20,53] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z334,(zb 17 2 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z334⟩,⟨Z1071,(zp true [7,28,47] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1627,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1627,Z1627⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z466,(zb 36 2 (by decide)),Z466,Z466⟩,⟨Z1181,(R (zp true [13,19,62] [] 0 0 (by decide)) u78 78),Z1181,Z1181⟩,⟨Z1879,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1879,Z1879⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z693 u16 16),(zp true [11,26] [32] 0 1 (by decide)),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1313,(zp true [14,28,37] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2053,(zp false [5,53] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨(R u56 Z2843 56),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u64 (R u56 (zu 55 0 [54,63,23] (by decide)) 56) 64),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),bk1.1.1.2.1.2.1⟩,⟨(R Z746 u16 16),(zp true [11,41] [32] 0 1 (by decide)),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1319,(zp true [14,28,62] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2058,(zp false [6,18] [46] 0 1 (by decide)),Z2058,Z2058⟩⟩,⟨⟨Z173,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(R (zp false [18,30,54] [] 0 0 (by decide)) u95 95),Z173⟩,⟨Z968,(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),Z968,Z968⟩,⟨Z1475,(R (zp true [21,22,31] [] 0 0 (by decide)) u22 22),Z1475,Z1475⟩,⟨bk107.2.1.1.2.1.1,(zp false [23,29] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z343,(zb 18 1 (by decide)),Z343,Z343⟩,⟨Z1089,(zp true [7,31,47] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1636,(R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u126 126),Z1636,Z1636⟩,⟨Z2435,(zp false [3,17,39] [] 0 0 (by decide)),Z2435,Z2435⟩⟩,⟨⟨Z478,(zb 38 1 (by decide)),Z478,Z478⟩,⟨Z1193,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1193,Z1193⟩,⟨Z1884,(zp true [31,38,62] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨bk113.2.1.1.2.2.2,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,bk113.2.2.2.2.2.2,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),bk65.1.2.1.1.1⟩,⟨Z811,(R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u126 126),Z811,Z811⟩,⟨Z1343,(zp true [14,47,62] [] 0 0 (by decide)),Z1343,Z1343⟩,⟨Z2082,(zp false [9,53] [46] 0 1 (by decide)),Z2082,Z2082⟩⟩,⟨⟨Z194,(zb 0 4 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z194⟩,⟨Z993,(R (R (zp true [61,62] [16] 1 0 (by decide)) u62 62) u126 126),Z993,Z993⟩,⟨(R Z1518 u95 95),(R (zp true [21,28,31] [] 0 0 (by decide)) u22 22),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩⟩,⟨⟨Z365,(zb 24 0 (by decide)),Z365,Z365⟩,⟨Z1133,(zp true [11,14,31] [] 0 0 (by decide)),Z1133,Z1133⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [26,28,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u49 Z2505 49),(R (zp false [3,29,30] [] 0 0 (by decide)) u95 95),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(m.conC 4 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1222 u22 22),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨Z1959,(zp true [37,41,62] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R u124 bk107.2.2.2.2.1.1 124),(zp false [17,23,57] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1381,(zp true [19,22,38] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,24] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨(R Z270 u22 22),(zb 7 0 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),(R Z270 u22 22)⟩,⟨Z1009,(zp true [7,19,22] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (R (zp true [21,61,62] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [30,57] [46] 0 1 (by decide)) u95 95),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z387,(zb 28 2 (by decide)),Z387,Z387⟩,⟨Z1149,(R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1149,Z1149⟩,⟨Z1782,(zp true [26,47,62] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨Z2522,(zp false [5,6,29] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R Z588 u16 16),(m.conC 9 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1254,(zp true [14,19,38] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1989,(zp false [3,18] [46] 0 1 (by decide)),Z1989,Z1989⟩,⟨(R (R Z2781 u120 120) u126 126),(zp false [9,23,33] [] 0 0 (by decide)),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(R (R u124 (R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92) 124) u128 128),(zp false [18,20,23] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z927,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),Z927,Z927⟩,⟨Z1419,(zp true [19,31,35] [] 0 0 (by decide)),Z1419,Z1419⟩,⟨bk43.2.1.1.1.1,(R (zp false [18,30] [46] 0 1 (by decide)) u95 95),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩⟩,⟨⟨Z309,(zb 13 3 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u95 95),Z309⟩,⟨(R Z1040 u92 92),(zp true [7,22,47] [] 0 0 (by decide)),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1587,(zp true [22,31,38] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk45.2.1.2.2.2.2,(zp false [3,5,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩⟩,⟨⟨Z404,(zb 33 1 (by decide)),Z404,Z404⟩,⟨Z1165,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1165,Z1165⟩,⟨Z1858,(zp true [28,41,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk113.1.2.2.2.1,(zp false [5,18,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 62 5 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1301,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u126 126),Z1301,Z1301⟩,⟨Z2032,(zp false [5,18] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2830,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),Z2830,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (R u56 (zu 55 0 [53,63,23] (by decide)) 56) 64),(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),bk65.1.1.1.2.1⟩,⟨Z750,(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),Z750,Z750⟩,⟨Z1323,(zp true [14,31,41] [] 0 0 (by decide)),Z1323,Z1323⟩,⟨Z2062,(zp false [6,29] [40] 1 0 (by decide)),Z2062,Z2062⟩⟩,⟨⟨Z179,(R (zl 62 1 [60,58,54,46,30] (by decide)) u95 95),(zp false [20,24,53] [] 0 0 (by decide)),Z179⟩,⟨Z979,(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),Z979,Z979⟩,⟨Z1489,(R (zp true [21,25,26] [] 0 0 (by decide)) u22 22),Z1489,Z1489⟩,⟨bk107.2.1.1.2.1.2,(zp false [23,33] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z348,(zb 19 2 (by decide)),Z348,Z348⟩,⟨Z1094,(zp true [7,35,38] [] 0 0 (by decide)),Z1094,Z1094⟩,⟨(R Z1646 u16 16),(R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R Z2482 u128 128),(zp false [3,20,29] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨Z495,(zb 41 0 (by decide)),Z495,Z495⟩,⟨(R Z1198 u95 95),(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),(R Z1198 u95 95),(R Z1198 u95 95)⟩,⟨Z1888,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1888,Z1888⟩,⟨(R u56 Z2647 56),(zp false [6,20,29] [] 0 0 (by decide)),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(R (R (zl 57 0 [56,59,61,49,25] (by decide)) u60 60) u62 62),(R (zp false [15,33,54] [] 0 0 (by decide)) u16 16),bk1.1.2.1.1.2.2⟩,⟨Z821,(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),Z821,Z821⟩,⟨Z1353,(R (zp true [19,21,26] [] 0 0 (by decide)) u22 22),Z1353,Z1353⟩,⟨Z2090,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),Z2090,Z2090⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 3 0 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u95 95),bk65.2.2.1.2.1.2⟩,⟨Z997,(zp true [7,11,37] [] 0 0 (by decide)),Z997,Z997⟩,⟨Z1525,(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1525,Z1525⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [29,30] [46] 0 1 (by decide)) u95 95),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨(R Z375 u16 16),(zb 25 2 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1137,(zp true [11,19,22] [] 0 0 (by decide)),Z1137,Z1137⟩,⟨Z1754,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1754,Z1754⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 47 3 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1232,(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),Z1232,Z1232⟩,⟨Z1966,(zp true [38,41,62] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨bk113.2.2.1.1.2.1,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u95 95),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,bk107.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z883,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨Z1400,(zp true [19,25,31] [] 0 0 (by decide)),Z1400,Z1400⟩,⟨Z2176,(R (zp false [17,30] [46] 0 1 (by decide)) u95 95),Z2176,Z2176⟩⟩,⟨⟨Z283,(zb 7 5 (by decide)),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u95 95),Z283⟩,⟨Z1019,(zp true [7,19,38] [] 0 0 (by decide)),Z1019,Z1019⟩,⟨Z1575,(zp true [22,26,28] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.1.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨Z391,(zb 29 3 (by decide)),Z391,Z391⟩,⟨Z1153,(zp true [11,26,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨bk107.1.1.2.2.1.2,(zp true [28,31,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.1.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z592,(zb 57 3 (by decide)),Z592,Z592⟩,⟨Z1266,(R (zp true [14,21,25] [] 0 0 (by decide)) u22 22),Z1266,Z1266⟩,⟨Z1993,(zp false [3,29] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R Z2785 u126 126),(R (zp false [9,24,30] [] 0 0 (by decide)) u95 95),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨Z146,bk109.2.2.2.2.2.1,(zp false [18,23,29] [] 0 0 (by decide)),Z146⟩,⟨Z932,(zp true [31,38] [16] 1 0 (by decide)),Z932,Z932⟩,⟨Z1427,(zp true [19,31,62] [] 0 0 (by decide)),Z1427,Z1427⟩,⟨bk43.1.2.1.2.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨Z322,(zb 14 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z322⟩,⟨Z1057,(zp true [7,26,28] [] 0 0 (by decide)),Z1057,Z1057⟩,⟨Z1591,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1591,Z1591⟩,⟨bk109.2.2.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩⟩,⟨⟨Z429,(zb 33 5 (by decide)),Z429,Z429⟩,⟨Z1169,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1169,Z1169⟩,⟨Z1866,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1866,Z1866⟩,⟨bk113.1.2.1.2.1,(zp false [5,23,39] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,31] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1306,(zp true [14,26,31] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2044,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z2044,Z2044⟩,⟨(R Z2835 u120 120),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u95 95),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(R u56 (zu 55 0 [51,39,23] (by decide)) 56),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.2.1.2.1⟩,⟨Z772,(R (R (R (zp true [13,61] [16] 1 0 (by decide)) u62 62) u78 78) u126 126),Z772,Z772⟩,⟨Z1327,(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1327,Z1327⟩,⟨(R u56 Z2066 56),(zp false [6,51] [46] 0 1 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩⟩,⟨⟨Z186,(R u64 (R u56 (zu 63 0 [55,47,31] (by decide)) 56) 64),(zp false [20,29,51] [] 0 0 (by decide)),Z186⟩,⟨Z984,(R (R (zp true [41,61] [16] 1 0 (by decide)) u62 62) u126 126),Z984,Z984⟩,⟨Z1499,(R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1499,Z1499⟩,⟨bk43.2.1.2.1.1,(zp false [23,54] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z352,(zb 20 3 (by decide)),Z352,Z352⟩,⟨Z1125,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1125,Z1125⟩,⟨(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z1674 u92 92) u95 95) u128 128),(R (R (R Z1674 u92 92) u95 95) u128 128)⟩,⟨(R Z2486 u128 128),(zp false [3,23,39] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩⟩,⟨⟨Z505,(zb 41 5 (by decide)),Z505,Z505⟩,⟨Z1207,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1207,Z1207⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2664,(zp false [6,29,39] [] 0 0 (by decide)),Z2664,Z2664⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R u124 (zu 57 1 [56,59,41] (by decide)) 124),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),bk1.1.2.2.1.1⟩,⟨(R Z825 u78 78),(zp true [22,25] [32] 0 1 (by decide)),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R Z1357 u92 92),(R (zp true [19,21,41] [] 0 0 (by decide)) u22 22),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R Z2098 u120 120),(R (zp false [15,33] [46] 0 1 (by decide)) u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 5 0 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1001,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z1001,Z1001⟩,⟨(R Z1542 u62 62),(R (R (R (zp true [21,35,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R Z1542 u62 62),(R Z1542 u62 62)⟩,⟨bk45.1.2.2.1.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩⟩,⟨⟨(R Z379 u16 16),(zb 26 2 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1141,(R (zp true [11,21,41] [] 0 0 (by decide)) u22 22),Z1141,Z1141⟩,⟨Z1769,(zp true [26,35,62] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 51 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1239,(R (R (R (zp true [13,41,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1239,Z1239⟩,⟨Z1975,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1975,Z1975⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,bk107.2.2.1.2.2.1,(R (zp false [17,29,30] [] 0 0 (by decide)) u95 95),bk1.2.1.2.1.1⟩,⟨(R Z906 u22 22),(zp true [28,35] [32] 0 1 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1409 u92 92) u95 95),(zp true [19,26,38] [] 0 0 (by decide)),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨Z2200,(zp false [17,53] [46] 0 1 (by decide)),Z2200,Z2200⟩⟩,⟨⟨Z292,(zb 11 0 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z292⟩,⟨Z1027,(R (zp true [7,21,22] [] 0 0 (by decide)) u22 22),Z1027,Z1027⟩,⟨Z1579,(zp true [22,26,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk109.1.2.2.1.1,(zp false [53,57] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z395,(zb 30 3 (by decide)),Z395,Z395⟩,⟨Z1157,(zp true [11,31,41] [] 0 0 (by decide)),Z1157,Z1157⟩,⟨bk107.1.2.1.1.1,(zp true [28,35,37] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨(R Z612 u92 92),(m.conC 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1279,(R (R (R (zp true [14,21,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),Z1279,Z1279⟩,⟨Z2006,(zp false [3,39] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨(R u56 Z2791 56),(R (zp false [9,29,30] [] 0 0 (by decide)) u95 95),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩⟩,⟨⟨⟨Z158,(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126),(R (R (zp false [18,27,30] [] 0 0 (by decide)) u92 92) u95 95),Z158⟩,⟨Z941,(zp true [31,47] [32] 0 1 (by decide)),Z941,Z941⟩,⟨(R Z1436 u60 60),(R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [20,30] [46] 0 1 (by decide)) u95 95),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨Z329,(zb 14 5 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z329⟩,⟨(R Z1067 u22 22),(zp true [7,26,62] [] 0 0 (by decide)),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1598,(zp true [22,38,47] [] 0 0 (by decide)),Z1598,Z1598⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [3,9,30] [] 0 0 (by decide)) u95 95),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 35 3 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1177,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1177,Z1177⟩,⟨Z1875,(zp true [31,35,47] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z676,(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),Z676,Z676⟩,⟨Z1310,(zp true [14,26,62] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨Z2050,(R (zp false [5,30] [46] 0 1 (by decide)) u95 95),Z2050,Z2050⟩,⟨Z2839,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2839,Z2839⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,bk49.2.2.2.1.1,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.2.1⟩,⟨(R Z776 u95 95),(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1339,(zp true [14,38,62] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨Z2076,(zp false [9,17] [46] 0 1 (by decide)),Z2076,Z2076⟩⟩,⟨⟨Z190,(m.conC 1 (by decide)),(R (zp false [20,30,53] [] 0 0 (by decide)) u95 95),Z190⟩,⟨Z989,(R (R (zp true [47,61] [16] 1 0 (by decide)) u62 62) u126 126),Z989,Z989⟩,⟨(R Z1514 u95 95),(R (zp true [21,26,37] [] 0 0 (by decide)) u22 22),(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨bk107.2.1.2.1.2.2,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩⟩,⟨⟨Z357,(zb 23 0 (by decide)),Z357,Z357⟩,⟨Z1129,(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1129,Z1129⟩,⟨Z1678,(zp true [26,28,38] [] 0 0 (by decide)),Z1678,Z1678⟩,⟨bk49.1.1.1.1.1,(R (R (zp false [3,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩⟩,⟨⟨(R Z510 u78 78),(zb 42 3 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1218,(R (R (R (zp true [13,26,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1218,Z1218⟩,⟨Z1943,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1943,Z1943⟩,⟨(R u124 Z2674 124),(R (zp false [6,30,54] [] 0 0 (by decide)) u95 95),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(R u124 (zu 57 1 [59,41,25] (by decide)) 124),(zp false [17,23,24] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1362,(zp true [19,22,28] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [15,54] [46] 0 1 (by decide)) u16 16),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨Z247,(zb 5 4 (by decide)),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z247⟩,⟨Z1005,(zp true [7,14,19] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1550,(R (zp true [21,38,62] [] 0 0 (by decide)) u22 22),Z1550,Z1550⟩,⟨bk45.1.2.1.2.1,(R (zp false [30,39] [46] 0 1 (by decide)) u95 95),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩⟩,⟨⟨Z383,(zb 27 2 (by decide)),Z383,Z383⟩,⟨Z1145,(zp true [11,22,31] [] 0 0 (by decide)),Z1145,Z1145⟩,⟨Z1778,(zp true [26,38,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z565,(zb 53 2 (by decide)),Z565,Z565⟩,⟨(R Z1250 u120 120),(zp true [14,19,22] [] 0 0 (by decide)),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z1983,(zp false [3,5] [46] 0 1 (by decide)),Z1983,Z1983⟩,⟨Z2734,(zp false [9,17,57] [] 0 0 (by decide)),Z2734,Z2734⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R u124 (R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92) 124) u128 128),(zp false [17,29,54] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z922,(zp true [28,47] [32] 0 1 (by decide)),Z922,Z922⟩,⟨Z1414,(zp true [19,28,38] [] 0 0 (by decide)),Z1414,Z1414⟩,⟨Z2204,(zp false [18,23] [46] 0 1 (by decide)),Z2204,Z2204⟩⟩,⟨⟨(R Z298 u78 78),(zb 11 5 (by decide)),(R (R (zp false [27,30,54] [] 0 0 (by decide)) u92 92) u95 95),(R Z298 u78 78)⟩,⟨(R Z1036 u92 92),(R (zp true [7,21,62] [] 0 0 (by decide)) u22 22),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1583,(zp true [22,28,41] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R u109 Z2328 109),(zp false [3,5,23] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z399,(zb 31 2 (by decide)),Z399,Z399⟩,⟨Z1161,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1161,Z1161⟩,⟨Z1841,(zp true [28,37,62] [] 0 0 (by decide)),Z1841,Z1841⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z617 u92 92),(zb 62 1 (by decide)),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1286,(zp true [14,22,28] [] 0 0 (by decide)),Z1286,Z1286⟩,⟨Z2021,(zp false [5,6] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2807,(zp false [9,29,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩⟩,⟨⟨⟨Z162,(R u64 (zu 62 0 [63,60,30] (by decide)) 64),(zp false [18,29,39] [] 0 0 (by decide)),Z162⟩,⟨Z959,(zp true [31,62] [32] 0 1 (by decide)),Z959,Z959⟩,⟨Z1466,(R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1466,Z1466⟩,⟨bk107.1.2.2.1.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z335,(zb 17 3 (by decide)),(R (zp false [30,33,54] [] 0 0 (by decide)) u95 95),Z335⟩,⟨Z1072,(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1072,Z1072⟩,⟨(R u64 Z1629 64),(zp true [22,41,62] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩⟩,⟨⟨Z471,(zb 37 0 (by decide)),Z471,Z471⟩,⟨Z1184,(R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78),Z1184,Z1184⟩,⟨Z1880,(zp true [31,37,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,30,39] [] 0 0 (by decide)) u95 95),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z694 u16 16),(zp true [11,28] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1314,(zp true [14,28,38] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨Z2054,(zp false [5,54] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨(R u56 Z2844 56),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u95 95),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(R u64 (R u56 (zu 55 0 [53,51,63] (by decide)) 56) 64),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),bk1.1.1.2.1.2.2⟩,⟨(R Z747 u16 16),(zp true [11,47] [32] 0 1 (by decide)),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1320,(zp true [14,31,35] [] 0 0 (by decide)),Z1320,Z1320⟩,⟨(R u56 Z2059 56),(zp false [6,20] [46] 0 1 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩⟩,⟨⟨Z175,(R (R (zl 62 1 [63,60,58,46,30] (by decide)) u95 95) u128 128),(zp false [18,33,54] [] 0 0 (by decide)),Z175⟩,⟨Z969,(zp true [35,62] [32] 0 1 (by decide)),Z969,Z969⟩,⟨Z1477,(R (zp true [21,22,47] [] 0 0 (by decide)) u22 22),Z1477,Z1477⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [23,30] [40] 1 0 (by decide)) u95 95),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z344,(zb 18 2 (by decide)),Z344,Z344⟩,⟨Z1090,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u62 62) u126 126),Z1090,Z1090⟩,⟨(R u64 Z1638 64),(R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R Z2457 u16 16),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z484,(zb 38 2 (by decide)),Z484,Z484⟩,⟨(R Z1195 u95 95),(R (zp true [13,22,31] [] 0 0 (by decide)) u78 78),(R Z1195 u95 95),(R Z1195 u95 95)⟩,⟨Z1885,(zp true [31,41,47] [] 0 0 (by decide)),Z1885,Z1885⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zl 56 1 [57,58,60,40,24] (by decide)),(R (R (zp false [15,30,39] [] 0 0 (by decide)) u16 16) u95 95),(R u65 Z34 65)⟩,⟨Z812,(R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u126 126),Z812,Z812⟩,⟨Z1350,(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1350,Z1350⟩,⟨Z2084,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2084,Z2084⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 0 5 (by decide)),(R (R (zp false [23,27,30] [] 0 0 (by decide)) u92 92) u95 95),bk1.2.2.1.2.1.2⟩,⟨Z994,(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),Z994,Z994⟩,⟨Z1519,(R (zp true [21,28,38] [] 0 0 (by decide)) u22 22),Z1519,Z1519⟩,⟨(R u124 bk107.2.1.2.2.2.2 124),(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),(R u124 bk107.2.1.2.2.2.2 124),(R u124 bk107.2.1.2.2.2.2 124)⟩⟩,⟨⟨Z366,(zb 24 1 (by decide)),Z366,Z366⟩,⟨Z1134,(zp true [11,14,37] [] 0 0 (by decide)),Z1134,Z1134⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [26,31,35] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 47 0 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1228,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1228,Z1228⟩,⟨Z1962,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1962,Z1962⟩,⟨bk49.2.2.1.2.1,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(R u124 bk107.2.2.2.2.1.2 124),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [26,31] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1382,(zp true [19,22,47] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨(R Z272 u22 22),(zb 7 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R Z272 u22 22)⟩,⟨Z1015,(zp true [7,19,28] [] 0 0 (by decide)),Z1015,Z1015⟩,⟨(R (R Z1571 u78 78) u126 126),(zp true [22,25,31] [] 0 0 (by decide)),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk109.1.2.2.2.1,(zp false [33,39] [46] 0 1 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z388,(zb 28 4 (by decide)),Z388,Z388⟩,⟨Z1150,(zp true [11,25,62] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨Z1784,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1784,Z1784⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,6,54] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z589,(zb 57 0 (by decide)),Z589,Z589⟩,⟨Z1255,(R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1255,Z1255⟩,⟨Z1990,(zp false [3,20] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R (R Z2782 u120 120) u126 126),(zp false [9,23,54] [] 0 0 (by decide)),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.sepC 60 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z929,(zp true [31,35] [16] 1 0 (by decide)),Z929,Z929⟩,⟨Z1421,(zp true [19,31,38] [] 0 0 (by decide)),Z1421,Z1421⟩,⟨bk43.1.2.2.2.1.1,(zp false [18,39] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩⟩,⟨⟨Z310,(zb 13 4 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u95 95),Z310⟩,⟨(R Z1041 u92 92),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1588,(zp true [22,31,47] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk45.2.1.2.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z405,(zb 33 2 (by decide)),Z405,Z405⟩,⟨Z1166,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1166,Z1166⟩,⟨Z1859,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1859,Z1859⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,20,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(zb 63 1 (by decide)),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1302,(zp true [14,22,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2038,(zp false [5,20] [46] 0 1 (by decide)),Z2038,Z2038⟩,⟨Z2831,(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),Z2831,Z2831⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u56 (zu 55 0 [53,39,23] (by decide)) 56),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.1.2.2.1⟩,⟨Z751,(R (zp true [13,31] [16] 1 0 (by decide)) u78 78),Z751,Z751⟩,⟨Z1324,(zp true [14,31,47] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨(R u56 Z2063 56),(zp false [6,29] [46] 0 1 (by decide)),(R u56 Z2063 56),(R u56 Z2063 56)⟩⟩,⟨⟨Z181,(R u64 (R u56 (zu 63 0 [62,55,47] (by decide)) 56) 64),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z181⟩,⟨Z980,(zp true [37,62] [32] 0 1 (by decide)),Z980,Z980⟩,⟨Z1490,(R (zp true [21,25,31] [] 0 0 (by decide)) u22 22),Z1490,Z1490⟩,⟨(R u107 Z2241 107),(zp false [23,39] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z349,(zb 20 0 (by decide)),Z349,Z349⟩,⟨Z1122,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1122,Z1122⟩,⟨Z1665,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1665,Z1665⟩,⟨Z2483,(zp false [3,20,39] [] 0 0 (by decide)),Z2483,Z2483⟩⟩,⟨⟨Z499,(zb 41 1 (by decide)),Z499,Z499⟩,⟨(R Z1200 u95 95),(R (zp true [13,22,41] [] 0 0 (by decide)) u78 78),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z1889,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1889,Z1889⟩,⟨(R Z2652 u60 60),(zp false [6,23,29] [] 0 0 (by decide)),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zl 57 0 [56,59,49,41,25] (by decide)) u60 60),(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),bk1.1.2.1.2.1.1⟩,⟨Z822,(R (R (R (zp true [21,61] [16] 1 0 (by decide)) u22 22) u62 62) u126 126),Z822,Z822⟩,⟨(R Z1354 u92 92),(R (zp true [19,21,28] [] 0 0 (by decide)) u22 22),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2093,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z2093,Z2093⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 3 1 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z998,(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),Z998,Z998⟩,⟨Z1531,(R (zp true [21,28,62] [] 0 0 (by decide)) u22 22),Z1531,Z1531⟩,⟨(R u124 bk107.2.2.1.1.1 124),(zp false [29,33] [40] 1 0 (by decide)),(R u124 bk107.2.2.1.1.1 124),(R u124 bk107.2.2.1.1.1 124)⟩⟩,⟨⟨Z376,(zb 25 4 (by decide)),Z376,Z376⟩,⟨Z1138,(R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u126 126),Z1138,Z1138⟩,⟨Z1755,(zp true [26,31,62] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(m.conC 10 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1233,(R (R (R (zp true [13,35,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1233,Z1233⟩,⟨Z1967,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1967,Z1967⟩,⟨bk113.2.2.1.1.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,bk107.2.2.1.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk65.1.2.1.1.2.1⟩,⟨Z898,(zp true [26,62] [32] 0 1 (by decide)),Z898,Z898⟩,⟨Z1401,(R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u126 126),Z1401,Z1401⟩,⟨Z2177,(zp false [17,33] [46] 0 1 (by decide)),Z2177,Z2177⟩⟩,⟨⟨Z285,(zb 8 1 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z285⟩,⟨Z1021,(zp true [7,19,47] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1576,(zp true [22,26,31] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨bk109.2.1.1.2.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z392,(zb 30 0 (by decide)),Z392,Z392⟩,⟨Z1154,(zp true [11,28,31] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨bk107.1.1.2.2.1.1,(zp true [28,31,47] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,9,30] [] 0 0 (by decide)) u95 95),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z596,(m.conC 2 (by decide)),Z596,Z596⟩,⟨Z1275,(R (zp true [14,21,26] [] 0 0 (by decide)) u22 22),Z1275,Z1275⟩,⟨Z1994,(zp false [3,29] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨(R (R Z2786 u120 120) u126 126),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩⟩⟩,⟨⟨⟨Z148,bk109.2.2.2.2.1,(zp false [18,23,51] [] 0 0 (by decide)),Z148⟩,⟨Z933,(zp true [31,41] [16] 1 0 (by decide)),Z933,Z933⟩,⟨Z1430,(R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1430,Z1430⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,23] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨Z323,(zb 14 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z323⟩,⟨(R Z1063 u22 22),(zp true [7,26,31] [] 0 0 (by decide)),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1592,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1592,Z1592⟩,⟨bk109.2.1.2.2.2.2,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 35 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1172,(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),Z1172,Z1172⟩,⟨Z1867,(zp true [31,35,37] [] 0 0 (by decide)),Z1867,Z1867⟩,⟨Z2575,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),Z2575,Z2575⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,31] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1307,(zp true [14,26,38] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2046,(zp false [5,29] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨(R Z2836 u120 120),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R u64 (R u56 (zu 55 0 [63,39,23] (by decide)) 56) 64),(R (R (zp false [15,27,54] [] 0 0 (by decide)) u16 16) u92 92),bk65.1.1.2.1.2.2⟩,⟨(R Z773 u95 95),(R (R (R (zp true [13,61] [32] 0 1 (by decide)) u62 62) u78 78) u126 126),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1330,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1330,Z1330⟩,⟨Z2067,(zp false [6,53] [46] 0 1 (by decide)),Z2067,Z2067⟩⟩,⟨⟨Z187,(R u64 (R (R (zl 63 0 [62,61,59,47,31] (by decide)) u60 60) u62 62) 64),(zp false [20,29,53] [] 0 0 (by decide)),Z187⟩,⟨Z985,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z985,Z985⟩,⟨Z1509,(R (zp true [21,25,62] [] 0 0 (by decide)) u22 22),Z1509,Z1509⟩,⟨bk43.2.1.2.2.2.1,(zp false [23,57] [46] 0 1 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩⟩,⟨⟨Z353,(zb 20 4 (by decide)),Z353,Z353⟩,⟨Z1126,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1126,Z1126⟩,⟨(R (R Z1675 u95 95) u128 128),(R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1675 u95 95) u128 128),(R (R Z1675 u95 95) u128 128)⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R Z506 u78 78),(zb 42 0 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u56 Z1208 56),(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨(R u124 Z2668 124),(zp false [6,29,51] [] 0 0 (by decide)),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R u124 (zu 57 1 [56,59,25] (by decide)) 124),(zp false [17,18,29] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z826 u78 78),(zp true [22,31] [16] 1 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R Z1359 u92 92),(R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R Z2099 u120 120),(R (zp false [15,39] [46] 0 1 (by decide)) u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 5 1 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1002,(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),Z1002,Z1002⟩,⟨(R (R Z1545 u22 22) u62 62),(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u22 22) u62 62) u126 126),(R (R Z1545 u22 22) u62 62),(R (R Z1545 u22 22) u62 62)⟩,⟨bk45.1.2.2.1.1,(zp false [29,54] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z380,(zb 26 4 (by decide)),Z380,Z380⟩,⟨Z1142,(R (zp true [11,21,47] [] 0 0 (by decide)) u22 22),Z1142,Z1142⟩,⟨Z1771,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1771,Z1771⟩,⟨bk113.1.1.2.1.1,(zp false [3,33,51] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 51 3 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1241,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u62 62) u78 78) u126 126),Z1241,Z1241⟩,⟨Z1979,(zp true [41,47,62] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(R u124 (zu 59 1 [58,57,51] (by decide)) 124),(zp false [17,29,39] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z907,(zp true [28,37] [32] 0 1 (by decide)),Z907,Z907⟩,⟨(R Z1410 u92 92),(R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2201,(zp false [17,54] [46] 0 1 (by decide)),Z2201,Z2201⟩⟩,⟨⟨(R Z294 u78 78),(zb 11 1 (by decide)),(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),(R Z294 u78 78)⟩,⟨Z1028,(R (zp true [7,21,25] [] 0 0 (by decide)) u22 22),Z1028,Z1028⟩,⟨Z1580,(zp true [22,28,31] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk109.1.2.1.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z396,(m.conC 5 (by decide)),Z396,Z396⟩,⟨Z1158,(zp true [11,31,47] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1833,(zp true [28,35,47] [] 0 0 (by decide)),Z1833,Z1833⟩,⟨bk49.1.2.2.2.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z614 u92 92),(m.conC 7 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1281,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1281,Z1281⟩,⟨Z2017,(zp false [3,51] [46] 0 1 (by decide)),Z2017,Z2017⟩,⟨(R u56 Z2795 56),(zp false [9,29,33] [] 0 0 (by decide)),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩⟩,⟨⟨⟨Z159,(m.sepC 62 (by decide)),(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z159⟩,⟨Z942,(R (R (zp true [31,61] [16] 0 0 (by decide)) u62 62) u126 126),Z942,Z942⟩,⟨(R Z1437 u60 60),(zp true [19,38,62] [] 0 0 (by decide)),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨bk107.1.2.2.2.1.2,(zp false [20,39] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨Z330,(zb 17 0 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z330⟩,⟨Z1068,(zp true [7,28,31] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1625,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1625,Z1625⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,9,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z455,(zb 35 5 (by decide)),Z455,Z455⟩,⟨Z1178,(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),Z1178,Z1178⟩,⟨Z1876,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1876,Z1876⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z688,(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),Z688,Z688⟩,⟨Z1311,(zp true [14,28,31] [] 0 0 (by decide)),Z1311,Z1311⟩,⟨Z2051,(zp false [5,33] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R u56 Z2841 56),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u95 95),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,bk113.2.2.2.2.1.1,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),bk65.1.1.2.2.1.1⟩,⟨Z808,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),Z808,Z808⟩,⟨Z1340,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1340,Z1340⟩,⟨Z2077,(zp false [9,23] [46] 0 1 (by decide)),Z2077,Z2077⟩⟩,⟨⟨Z191,(zb 0 2 (by decide)),(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z191⟩,⟨Z990,(R (R (zp true [47,61] [32] 0 0 (by decide)) u62 62) u126 126),Z990,Z990⟩,⟨(R Z1515 u95 95),(R (zp true [21,26,41] [] 0 0 (by decide)) u22 22),(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [27,30] [46] 0 1 (by decide)) u92 92) u95 95),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z359,(zb 23 1 (by decide)),Z359,Z359⟩,⟨Z1130,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [26,28,41] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R Z511 u78 78),(zb 44 0 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u56 Z1219 56),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z1950,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1950,Z1950⟩,⟨(R Z2677 u120 120),(zp false [6,33,54] [] 0 0 (by decide)),(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126),(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk65.1.2.1.2.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1364,(zp true [19,22,31] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [17,18] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩⟩,⟨⟨Z249,(zb 6 0 (by decide)),(R (zp false [24,29,30] [] 0 0 (by decide)) u95 95),Z249⟩,⟨Z1006,(zp true [7,14,31] [] 0 0 (by decide)),Z1006,Z1006⟩,⟨Z1556,(R (zp true [21,41,47] [] 0 0 (by decide)) u22 22),Z1556,Z1556⟩,⟨bk45.2.1.1.2.2.2,(R (zp false [30,51] [46] 0 1 (by decide)) u95 95),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩⟩,⟨⟨Z384,(zb 27 3 (by decide)),Z384,Z384⟩,⟨Z1146,(zp true [11,22,35] [] 0 0 (by decide)),Z1146,Z1146⟩,⟨Z1779,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1779,Z1779⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z579,(zb 53 5 (by decide)),Z579,Z579⟩,⟨(R Z1251 u120 120),(zp true [14,19,26] [] 0 0 (by decide)),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z1985,(zp false [3,6] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨(R (R Z2759 u22 22) u62 62),(zp false [9,18,24] [] 0 0 (by decide)),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R u124 (R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92) 124) u128 128),(zp false [17,29,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z923,(R (R (zp true [28,61] [16] 0 0 (by decide)) u62 62) u126 126),Z923,Z923⟩,⟨Z1415,(zp true [19,28,47] [] 0 0 (by decide)),Z1415,Z1415⟩,⟨Z2205,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2205,Z2205⟩⟩,⟨⟨(R Z299 u78 78),(zb 13 0 (by decide)),(R (zp false [27,39,54] [] 0 0 (by decide)) u92 92),(R Z299 u78 78)⟩,⟨(R Z1037 u92 92),(zp true [7,22,28] [] 0 0 (by decide)),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1584,(zp true [22,28,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨Z2329,(zp false [3,5,29] [] 0 0 (by decide)),Z2329,Z2329⟩⟩,⟨⟨Z400,(zb 31 4 (by decide)),Z400,Z400⟩,⟨Z1162,(zp true [11,35,62] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z1850,(zp true [28,38,47] [] 0 0 (by decide)),Z1850,Z1850⟩,⟨bk113.1.2.1.2.2.2,(R (zp false [5,15,54] [] 0 0 (by decide)) u16 16),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z618,(zb 62 2 (by decide)),Z618,Z618⟩,⟨Z1287,(zp true [14,22,31] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨Z2022,(zp false [5,9] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2827,(zp false [9,29,57] [] 0 0 (by decide)),Z2827,Z2827⟩⟩⟩,⟨⟨⟨Z164,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),(zp false [18,29,51] [] 0 0 (by decide)),Z164⟩,⟨Z960,(zp true [35,37] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1467,(R (zp true [21,22,25] [] 0 0 (by decide)) u22 22),Z1467,Z1467⟩,⟨bk107.1.2.2.1.2.2,(zp false [23,24] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z336,(zb 17 4 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),Z336⟩,⟨Z1076,(zp true [7,28,62] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1630,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1630,Z1630⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (R (zp false [3,15,30] [] 0 0 (by decide)) u16 16) u95 95),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z472,(zb 37 1 (by decide)),Z472,Z472⟩,⟨Z1186,(R (R (zp true [13,21,25] [] 0 0 (by decide)) u22 22) u78 78),Z1186,Z1186⟩,⟨Z1881,(zp true [31,38,41] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,9,29] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z695 u16 16),(zp true [11,31] [16] 1 0 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1315,(zp true [14,28,41] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨(R u56 Z2055 56),(zp false [5,57] [46] 0 1 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u64 (R u56 Z2845 56) 64),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),(R u64 (R u56 Z2845 56) 64),(R u64 (R u56 Z2845 56) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
