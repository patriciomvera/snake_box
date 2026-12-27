import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s24014 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440925) (lf 57349) (lf 57349)) (node (lf 92919941079177) (lf 92369580261406) (lf 92919941079177) (lf 92919941079177)) (node (lf 7969930299079227113608) (lf 134152230699056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15503777959)) (node (node (lf 2885787659) (lf 3440973) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176731369614) (lf 9150539922645040398388) (lf 1071961176731369614) (lf 1071961176731369614)) (lf 44535523155985) (lf 15906676941)) (node (node (lf 88520417992841) (lf 3473789) (lf 88520417992841) (lf 88520417992841)) (node (lf 103916265447573) (lf 14161412144) (lf 103916265447573) (lf 103916265447573)) (lf 729111) (lf 68727597867093)) (node (node (lf 10551960982613777399822) (lf 112162266251316) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325087) (lf 1044931881311469616) (lf 12819325087) (lf 12819325087)) (lf 16980386013) (lf 16980599019))) (node (node (node (lf 2483134469) (lf 3211559) (lf 2483134469) (lf 2483134469)) (node (lf 8560118009301034107016) (lf 138549069316126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1679437) (lf 15973449838) (lf 1679437) (lf 1679437)) (lf 132506789388457)) (node (node (lf 9731940491) (lf 3359067) (lf 9731940491) (lf 9731940491)) (node (lf 1974449) (lf 131954281152576) (lf 1974449) (lf 1974449)) (lf 62128917192721) (lf 132507192058063)) (node (node (lf 1543675923) (lf 112159850332176) (lf 1543675923) (lf 1543675923)) (node (lf 66524279119913) (lf 91268592222216) (lf 66524279119913) (lf 66524279119913)) (lf 1630359) (lf 136905641205973)) (node (node (lf 123156108132496) (lf 2031736) (lf 123156108132496) (lf 123156108132496)) (node (lf 106115557105825) (lf 936856485370658884) (lf 106115557105825) (lf 106115557105825)) (lf 1585320401457348688) (lf 1139548161054572732))) (node (node (node (lf 2617319431) (lf 3424565) (lf 2617319431) (lf 2617319431)) (node (lf 12685025445) (lf 139649252048936) (lf 12685025445) (lf 12685025445)) (lf 130306155323533) (lf 7449960491)) (node (node (lf 9961593097067773902854) (lf 3211625) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132504104607889) (lf 139651802185806) (lf 132504104607889) (lf 132504104607889)) (lf 132505178579089) (lf 62129856913457)) (node (node (lf 98966046916740) (lf 138548129792016) (lf 98966046916740) (lf 98966046916740)) (node (lf 11585104749883086422042) (lf 12617613324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 761931) (lf 8523800679)) (node (node (lf 161630893957126) (lf 138551351017536) (lf 161630893957126) (lf 161630893957126)) (node (lf 125908377247941) (lf 8560081973902582349860) (lf 125908377247941) (lf 125908377247941)) (lf 1990887) (lf 3162371))) (node (node (node (lf 79791760605864921497911300) (lf 3547567) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040468647) (lf 102266661453876) (lf 16040468647) (lf 16040468647)) (lf 100949364644900102929465358) (lf 13429788193594314408036)) (node (node (lf 1187857) (lf 3506545) (lf 1187857) (lf 1187857)) (node (lf 64324987412501) (lf 8855355999663247949896) (lf 64324987412501) (lf 64324987412501)) (lf 1728659) (lf 1085498367919587536)) (node (node (lf 10671579283) (lf 136350046027806) (lf 10671579283) (lf 10671579283)) (node (lf 12953559221) (lf 1098981673104474132) (lf 12953559221) (lf 12953559221)) (lf 1663131) (lf 136905641238713)) (node (node (lf 57727649128487) (lf 138552290541646) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 12617826342) (lf 44535120437257) (lf 44535120437257)) (lf 15906676933) (lf 3244301)))) (node (node (node (node (lf 1106053) (lf 3359007) (lf 1106053) (lf 1106053)) (node (lf 101716168335497) (lf 7379508364282998194206) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560262142083443753096) (lf 1044938479991849016) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 66528037642313)) (node (node (lf 9597722763) (lf 3359055) (lf 9597722763) (lf 9597722763)) (node (lf 62126769446953) (lf 9372062981116543303732) (lf 62126769446953) (lf 62126769446953)) (lf 62128917192783) (lf 69826572574827)) (node (node (lf 88520417976457) (lf 3383707) (lf 88520417976457) (lf 88520417976457)) (node (lf 134702591025301) (lf 1540191) (lf 134702591025301) (lf 134702591025301)) (lf 778263) (lf 68727329300565)) (node (node (lf 105014166282391) (lf 131953475846196) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287689374) (lf 103366039699506) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 794719) (lf 17114816699))) (node (node (node (lf 4630814725) (lf 3162411) (lf 4630814725) (lf 4630814725)) (node (lf 1532075) (lf 9371846796239801221150) (lf 1532075) (lf 1532075)) (node (lf 44535388872717) (lf 127556100358206) (lf 44535388872717) (lf 44535388872717)) (lf 136905372803241)) (node (node (lf 112709673787525) (lf 3375457) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953460881) (lf 139651399532616) (lf 12953460881) (lf 12953460881)) (lf 114912858316945) (lf 16175194319)) (node (node (lf 12013707411) (lf 136349106503696) (lf 12013707411) (lf 12013707411)) (node (lf 106115288703145) (lf 846777894142672904) (lf 106115288703145) (lf 106115288703145)) (lf 6510288981) (lf 139104664461493)) (node (node (lf 1315106070263562277) (lf 109963645616186) (lf 1315106070263562277) (lf 1315106070263562277)) (node (lf 869299194305052832) (lf 1098992669026058320) (lf 869299194305052832) (lf 869299194305052832)) (lf 8302034753247350751392) (lf 2089087))) (node (node (node (lf 10134560903) (lf 3277113) (lf 10134560903) (lf 10134560903)) (node (lf 15906152589) (lf 8855301938875533361192) (lf 15906152589) (lf 15906152589)) (lf 8117504253868195217548) (lf 16846266603)) (node (node (lf 87420906365063) (lf 3178861) (lf 87420906365063) (lf 87420906365063)) (node (lf 133603213615283) (lf 139652204838996) (lf 133603213615283) (lf 133603213615283)) (lf 132506252353681) (lf 62129722499121)) (node (node (lf 116560313360516) (lf 8855446040869469945872) (lf 116560313360516) (lf 116560313360516)) (node (lf 7010609527555859234970) (lf 846773496498749454) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 614427) (lf 17114783987)) (node (node (lf 161635054706694) (lf 123158724870216) (lf 161635054706694) (lf 161635054706694)) (node (lf 1026932878649892996) (lf 8560118002699601379364) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7047258181) (lf 3293443))) (node (node (node (lf 92918464454791) (lf 3260741) (lf 92918464454791) (lf 92918464454791)) (node (lf 11476983951) (lf 123157382692916) (lf 11476983951) (lf 11476983951)) (lf 131405666967695) (lf 16175177963)) (node (node (lf 44531361898505) (lf 3408249) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 8855446071655795523656) (lf 64324987297813) (lf 64324987297813)) (lf 102762089264516544363790356) (lf 1085497268139327664)) (node (node (lf 12550627467) (lf 1376296) (lf 12550627467) (lf 12550627467)) (node (lf 1135012671898730676) (lf 134150351650836) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 6510321749) (lf 1121531563521802424)) (node (node (lf 31339370061861) (lf 136353669906516) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135164195684672269221896) (lf 846777896827027504) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15369543845) (lf 3293455)))) (node (node (node (node (lf 1204359) (lf 3522847) (lf 1204359) (lf 1204359)) (node (lf 101716168319113) (lf 102265185058846) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302214667) (lf 9002947957855609290808) (lf 5302214667) (lf 5302214667)) (lf 108807751488355205487820840)) (node (node (lf 13624270987) (lf 3490127) (lf 13624270987) (lf 13624270987)) (node (lf 1369155863667154984) (lf 112162668904506) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 62127843418185) (lf 69826572574799)) (node (node (lf 114910844559501) (lf 3506559) (lf 114910844559501) (lf 114910844559501)) (node (lf 9002857885867424759972) (lf 846754804398145544) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 103367511432038938879508502) (lf 139104933028083)) (node (node (lf 8191210140627843104910) (lf 1523770) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 175926223028280) (lf 104466222415934) (lf 175926223028280) (lf 175926223028280)) (lf 1843423) (lf 14020088513050675347548))) (node (node (node (lf 13221568645) (lf 3326251) (lf 13221568645) (lf 13221568645)) (node (lf 12550758539) (lf 98967321215016) (lf 12550758539) (lf 12550758539)) (node (lf 100344237589254090412032012) (lf 130857722298476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 9150666052579048063144)) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 136353133035596) (lf 11879653521) (lf 11879653521)) (lf 132506252353743) (lf 17114718439)) (node (node (lf 3556941843) (lf 7527028265980833103888) (lf 3556941843) (lf 3556941843)) (node (lf 105565532881064) (lf 104462731952136) (lf 105565532881064) (lf 105565532881064)) (lf 8120967257) (lf 9298276040563618513076)) (node (node (lf 12148088997) (lf 123157785346106) (lf 12148088997) (lf 12148088997)) (node (lf 46734412161093) (lf 15570567272) (lf 46734412161093) (lf 46734412161093)) (lf 843877) (lf 14093884494345342271550))) (node (node (node (lf 11208351879) (lf 3522875) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877965000844) (lf 8855364989270316662824) (lf 1062952877965000844) (lf 1062952877965000844)) (lf 8707854109071898083468) (lf 16040943819)) (node (node (lf 113810124972175) (lf 3342701) (lf 113810124972175) (lf 113810124972175)) (node (lf 133052988022930) (lf 139654620758136) (lf 133052988022930) (lf 133052988022930)) (lf 8855446076609906966672) (lf 13577312605488242360368)) (node (node (lf 10671546515) (lf 98966650126366) (lf 10671546515) (lf 10671546515)) (node (lf 9224218816401005428890) (lf 10738630676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1810635) (lf 66528306077753)) (node (node (lf 126455112851590) (lf 139651399532616) (lf 126455112851590) (lf 126455112851590)) (node (lf 6912860231) (lf 12617809956) (lf 6912860231) (lf 6912860231)) (lf 7315693605) (lf 3514795))) (node (node (node (lf 110512261177481) (lf 3408201) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040419471) (lf 7527109350565335220276) (lf 16040419471) (lf 16040419471)) (lf 8191291231262545068174) (lf 139104396091621)) (node (node (lf 44533509398541) (lf 3506553) (lf 44533509398541) (lf 44533509398541)) (node (lf 101716973740197) (lf 8855446073854818779212) (lf 101716973740197) (lf 101716973740197)) (lf 9003002018649834406084) (lf 16443662515)) (node (node (lf 156136825372692) (lf 131952670539816) (lf 156136825372692) (lf 156136825372692)) (node (lf 69823350956063) (lf 11007164452) (lf 69823350956063) (lf 69823350956063)) (lf 6241820749) (lf 2056315)) (node (node (lf 57728185999397) (lf 136354475212896) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455598217) (lf 1044938479454978096) (lf 114912455598217) (lf 114912455598217)) (lf 7449927719) (lf 3522833)))) (node (node (node (node (lf 872488965) (lf 3260709) (lf 872488965) (lf 872488965)) (node (lf 6789194545579406164104) (lf 113260301500446) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980235) (lf 1044949475376562256) (lf 13758980235) (lf 13758980235)) (lf 136904835915977)) (node (node (lf 1140957195) (lf 3473749) (lf 1140957195) (lf 1140957195)) (node (lf 11216124835161333628944) (lf 136351925076026) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 62127843418129) (lf 140203907735787)) (node (node (lf 7674638247921714299016) (lf 98965710602256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 9002857885867424645268) (lf 8560027915313891016712) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2023635) (lf 139104664576181)) (node (node (lf 123705863954577) (lf 1687630) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115691421857) (lf 134153036365940) (lf 106115691421857) (lf 106115691421857)) (lf 1843297) (lf 14020088513050675347548))) (node (node (node (lf 11074183301) (lf 3309873) (lf 11074183301) (lf 11074183301)) (node (lf 11476967565) (lf 112161460944936) (lf 11476967565) (lf 11476967565)) (lf 114912724082829) (lf 9150666052578913616040)) (node (node (lf 43432789794827) (lf 3228003) (lf 43432789794827) (lf 43432789794827)) (node (lf 16174686353) (lf 123159127523406) (lf 16174686353) (lf 16174686353)) (lf 132505178579145) (lf 62129856946281)) (node (node (lf 5704687637) (lf 8264952072126085890064) (lf 5704687637) (lf 5704687637)) (node (lf 1531963) (lf 846773496364531724) (lf 1531963) (lf 1531963)) (lf 16711885013) (lf 9298276040562678857908)) (node (node (lf 125906229469349) (lf 139650460008506) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940565911115702276) (lf 6789149506826970382372) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1892581) (lf 1148555360443547838))) (node (node (node (lf 1122313) (lf 3440961) (lf 1122313) (lf 1122313)) (node (lf 12819243179) (lf 9150666016837537234984) (lf 12819243179) (lf 12819243179)) (lf 61028197556295) (lf 1941613)) (node (node (lf 10671480967) (lf 3375473) (lf 10671480967) (lf 10671480967)) (node (lf 31339638579221) (lf 9298077853035035983936) (lf 31339638579221) (lf 31339638579221)) (lf 942163) (lf 132507192074449)) (node (node (lf 253979) (lf 112160789856286) (lf 253979) (lf 253979)) (node (lf 139101174472891) (lf 96766955749396) (lf 139101174472891) (lf 139101174472891)) (lf 2056415) (lf 13872496543862660726840)) (node (node (lf 22542605918217) (lf 139651667968076) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 8560118003799113007142) (lf 15503843527) (lf 15503843527)) (lf 16443580645) (lf 3293449))) (node (node (node (lf 900812293645844612) (lf 3244363) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 16040583311) (lf 9150485879449511854132) (lf 16040583311) (lf 16040583311)) (lf 1712209) (lf 16980517101)) (node (node (lf 10035389090457605734408) (lf 3375485) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 103915996995733) (lf 9298240000213807661152) (lf 103915996995733) (lf 103915996995733)) (lf 9003002017000365523092) (lf 68727597867123)) (node (node (lf 1302559) (lf 1474612) (lf 1302559) (lf 1302559)) (node (lf 140200686117051) (lf 11409817642) (lf 140200686117051) (lf 140200686117051)) (lf 761933) (lf 8523833451)) (node (node (lf 57727649128457) (lf 139654083887216) (lf 57727649128457) (lf 57727649128457)) (node (lf 119311039013001) (lf 8781505959779352690736) (lf 119311039013001) (lf 119311039013001)) (lf 15638257831) (lf 3277077))))) (node (node (node (node (node (lf 90117) (lf 3473693) (lf 90117) (lf 90117)) (node (lf 128104447402149) (lf 9150341752166807830558) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560226109437932765320) (lf 101167015591986) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 9076870068535266164902)) (node (node (lf 5033271307) (lf 3457357) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176731336846) (lf 9371900851529957670964) (lf 1071961176731336846) (lf 1071961176731336846)) (lf 53331750412361) (lf 16980484301)) (node (node (lf 114908697059465) (lf 3506557) (lf 114908697059465) (lf 114908697059465)) (node (lf 134702859493557) (lf 14161477688) (lf 134702859493557) (lf 134702859493557)) (lf 680007) (lf 68727597867061)) (node (node (lf 10551960982613777367054) (lf 113261777895476) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 1062946279820984368) (lf 17114325179) (lf 17114325179)) (lf 14832804045) (lf 16980598971))) (node (node (node (lf 4630618117) (lf 3227943) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 139648580960286) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 16376103028) (lf 59928820162635) (lf 59928820162635)) (lf 136904835899593)) (node (node (lf 112709673787531) (lf 3391835) (lf 112709673787531) (lf 112709673787531)) (node (lf 12953460905) (lf 139650862661696) (lf 12953460905) (lf 12953460905)) (lf 114912858317001) (lf 16175194343)) (node (node (lf 3422724115) (lf 113259361976336) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023593) (lf 846773496096096264) (lf 66524816023593) (lf 66524816023593)) (lf 2023575) (lf 136905641205941)) (node (node (lf 123158188531870) (lf 2064508) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115288670369) (lf 1044942876427747396) (lf 106115288670369) (lf 106115288670369)) (lf 1585320401457315920) (lf 1139548160517701820))) (node (node (node (lf 4764803079) (lf 3522869) (lf 4764803079) (lf 4764803079)) (node (lf 11879620749) (lf 8855274917277769089064) (lf 11879620749) (lf 11879620749)) (lf 130306960629957) (lf 8255266859)) (node (node (lf 87420906365067) (lf 3228009) (lf 87420906365067) (lf 87420906365067)) (node (lf 1466419) (lf 123159530176596) (lf 1466419) (lf 1466419)) (lf 132506252353737) (lf 62129856716849)) (node (node (lf 116558232961156) (lf 139647641436176) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559987) (lf 104463000387596) (lf 105016045559987) (lf 105016045559987)) (lf 1007709) (lf 16712130803)) (node (node (lf 161635054714919) (lf 112163608428616) (lf 161635054714919) (lf 161635054714919)) (node (lf 117111747289221) (lf 96768029491236) (lf 117111747289221) (lf 117111747289221)) (lf 1990891) (lf 3195139))) (node (node (node (lf 9740205152082650513412) (lf 3178821) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819243151) (lf 109963242962996) (lf 12819243151) (lf 12819243151)) (lf 100949364644900102929432590) (lf 13429734148749317144652)) (node (node (lf 9346855575561) (lf 3277173) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638464533) (lf 8265069196502723313736) (lf 31339638464533) (lf 31339638464533)) (lf 1744981) (lf 1085498367919587504)) (node (node (lf 10671579275) (lf 138549069316126) (lf 10671579275) (lf 10671579275)) (node (lf 139101174472885) (lf 12617678868) (lf 139101174472885) (lf 139101174472885)) (lf 2056347) (lf 136904835801273)) (node (node (lf 31338833174537) (lf 139651802185806) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 8560226090190170095654) (lf 57729259970569) (lf 57729259970569)) (lf 15906676901) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3408159) (lf 1138821) (lf 1138821)) (node (lf 128105521160359) (lf 7822230222052832739358) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 1098981675520393272) (lf 1663051) (lf 1663051)) (lf 66528037642281)) (node (node (lf 10403029131) (lf 3408207) (lf 10403029131) (lf 10403029131)) (node (lf 62125695639569) (lf 9372080995515052818484) (lf 62125695639569) (lf 62125695639569)) (lf 53331750412305) (lf 62129856929871)) (node (node (lf 114908697043081) (lf 3408255) (lf 114908697043081) (lf 114908697043081)) (node (lf 103915996881045) (lf 1827004) (lf 103915996881045) (lf 103915996881045)) (lf 974919) (lf 68727329300533)) (node (node (lf 105014166282383) (lf 136351522422836) (lf 105014166282383) (lf 105014166282383)) (node (lf 1581121) (lf 855781796473192498) (lf 1581121) (lf 1581121)) (lf 778319) (lf 16846315707))) (node (node (node (lf 9463472261) (lf 3195179) (lf 9463472261) (lf 9463472261)) (node (lf 1400971) (lf 9150503881753393463326) (lf 1400971) (lf 1400971)) (node (lf 59928820162573) (lf 114362363281476) (lf 59928820162573) (lf 59928820162573)) (lf 132506789159081)) (node (node (lf 13758505101) (lf 3408225) (lf 13758505101) (lf 13758505101)) (node (lf 16174817457) (lf 113263388508236) (lf 16174817457) (lf 16174817457)) (lf 123709085573321) (lf 140203773485263)) (node (node (lf 12013723795) (lf 138548129792016) (lf 12013723795) (lf 12013723795)) (node (lf 136902151184565) (lf 101164197019656) (lf 136902151184565) (lf 136902151184565)) (lf 5973385289) (lf 139104664330421)) (node (node (lf 1315106069458231300) (lf 112162668904506) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 869299194036617376) (lf 13959954512) (lf 869299194036617376) (lf 869299194036617376)) (lf 1013431976714764448) (lf 14093884496544902529118))) (node (node (node (lf 11208302727) (lf 3359035) (lf 11208302727) (lf 11208302727)) (node (lf 846773498378748044) (lf 8265042157312772997160) (lf 846773498378748044) (lf 846773498378748044)) (lf 8707800064226900869260) (lf 15906726091)) (node (node (lf 9731956871) (lf 3195245) (lf 9731956871) (lf 9731956871)) (node (lf 133602810945683) (lf 136354475212896) (lf 133602810945683) (lf 133602810945683)) (lf 8855446076609906966728) (lf 62129454063665)) (node (node (lf 1237015) (lf 9150593946049359642640) (lf 1237015) (lf 1237015)) (node (lf 9224227824150620029098) (lf 101164599672846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1007643) (lf 17114783975)) (node (node (lf 11342766215) (lf 131954818023496) (lf 11342766215) (lf 11342766215)) (node (lf 1026937276696404100) (lf 101166076067876) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7047258149) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 3293509) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040419495) (lf 136351522422836) (lf 16040419495) (lf 16040419495)) (lf 131405532717199) (lf 139104127639757)) (node (node (lf 44533509398543) (lf 3424633) (lf 44533509398543) (lf 44533509398543)) (node (lf 11363716797751741530132) (lf 9372026963314640552008) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 102762974726248130400632852) (lf 7852679219)) (node (node (lf 837756402512576650) (lf 105564391079976) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1564735) (lf 103365100175396) (lf 1564735) (lf 1564735)) (lf 6510321741) (lf 9187586568371679461560)) (node (node (lf 26940786647049) (lf 138552693194836) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 8560118009296671146032) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1892455) (lf 3375377)))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 128105521160357) (lf 105563719991326) (lf 128105521160357) (lf 128105521160357)) (node (lf 12175328513094859710474) (lf 127555697705016) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 108807456308923179341512744)) (node (node (lf 13624500363) (lf 3375445) (lf 13624500363) (lf 13624500363)) (node (lf 1369155862660448272) (lf 113262180548666) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 44535388905489) (lf 69826438324303)) (node (node (lf 114909770817673) (lf 3539327) (lf 114909770817673) (lf 114909770817673)) (node (lf 9002857885867424759956) (lf 10738532360) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1777863) (lf 136905641320661)) (node (node (lf 8191210140627843072142) (lf 1572928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 175926223028272) (lf 114361827065936) (lf 175926223028272) (lf 175926223028272)) (lf 1827023) (lf 1711436586065756268))) (node (node (node (lf 10000375941) (lf 3178801) (lf 10000375941) (lf 10000375941)) (node (lf 15772115115) (lf 102265856147496) (lf 15772115115) (lf 15772115115)) (lf 100344827939109294114947084) (lf 8855486620552901755048)) (node (node (lf 43431850270731) (lf 3514795) (lf 43431850270731) (lf 43431850270731)) (node (lf 16174686377) (lf 138552156323916) (lf 16174686377) (lf 16174686377)) (lf 123709085573265) (lf 17114718415)) (node (node (lf 5704425491) (lf 8264898028930557345808) (lf 5704425491) (lf 5704425491)) (node (lf 136352328261812) (lf 114358336749576) (lf 136352328261812) (lf 136352328261812)) (lf 8120901705) (lf 9298276040563618382004)) (node (node (lf 11342749829) (lf 131953878499386) (lf 11342749829) (lf 11342749829)) (node (lf 55531042086981) (lf 1071986464424575084) (lf 55531042086981) (lf 55531042086981)) (lf 876647) (lf 115457101795695841518534718))) (node (node (node (lf 13355835527) (lf 3350935) (lf 13355835527) (lf 13355835527)) (node (lf 1062952877562298508) (lf 9298086847040151207976) (lf 1062952877562298508) (lf 1062952877562298508)) (lf 1695823) (lf 16040943787)) (node (node (lf 13892722831) (lf 3162479) (lf 13892722831) (lf 13892722831)) (node (lf 133053390676114) (lf 139654889193596) (lf 133053390676114) (lf 133053390676114)) (lf 8855446076609906933904) (lf 13577312604388730732592)) (node (node (lf 10671546503) (lf 1294366) (lf 10671546503) (lf 10671546503)) (node (lf 9224227823600260169882) (lf 846766899831537684) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056413) (lf 13872496543863466164312)) (node (node (lf 1384489) (lf 131955086458956) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 6789194543922755797030) (lf 13893181639) (lf 13893181639)) (lf 7852564549) (lf 3178761))) (node (node (node (lf 756683911430455428) (lf 3424585) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12819161231) (lf 7600896326860307644468) (lf 12819161231) (lf 12819161231)) (lf 8781650092566125297806) (lf 132507057823949)) (node (node (lf 44533509398537) (lf 3539321) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973740181) (lf 9298167931624653324364) (lf 101716973740181) (lf 101716973740181)) (lf 8117540287063797563540) (lf 16846315699)) (node (node (lf 156136825372684) (lf 136350717116456) (lf 156136825372684) (lf 156136825372684)) (node (lf 69823216705567) (lf 103365234393126) (lf 69823216705567) (lf 69823216705567)) (lf 8389369941) (lf 8523849851)) (node (node (lf 57727112224777) (lf 138553498501216) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107668906181) (lf 12617908272) (lf 128107668906181) (lf 128107668906181)) (lf 16040927463) (lf 3178773)))) (node (node (node (node (lf 2483101701) (lf 3309861) (lf 2483101701) (lf 2483101701)) (node (lf 8560118009301034123428) (lf 116558836432926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 15772278987) (lf 13960183888) (lf 15772278987) (lf 15772278987)) (lf 136904835915945)) (node (node (lf 5167489035) (lf 3490133) (lf 5167489035) (lf 5167489035)) (node (lf 1450153) (lf 138550948364346) (lf 1450153) (lf 1450153)) (lf 62128917192777) (lf 132507192090831)) (node (node (lf 7674638256168252850316) (lf 1179664) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515577) (lf 90169080578056) (lf 1515577) (lf 1515577)) (lf 1728663) (lf 139104933028069)) (node (node (lf 123708011454623) (lf 1736788) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 1540256) (lf 106115691389089) (lf 106115691389089)) (lf 12986944728738600517712) (lf 1711436585663037532))) (node (node (node (lf 13221666949) (lf 3162419) (lf 13221666949) (lf 13221666949)) (node (lf 15906201765) (lf 113260972589096) (lf 15906201765) (lf 15906201765)) (lf 130305886871749) (lf 7449976939)) (node (node (lf 43432789794823) (lf 3309923) (lf 43432789794823) (lf 43432789794823)) (node (lf 106114751733905) (lf 131955220676686) (lf 106114751733905) (lf 106114751733905)) (lf 114912724066449) (lf 62129856946257)) (node (node (lf 10182981059645083369476) (lf 9371756716550672252944) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 34638576115755) (lf 9002839847275296391180) (lf 34638576115755) (lf 34638576115755)) (lf 15101272265) (lf 2023543)) (node (node (lf 12148056197) (lf 113262583201856) (lf 12148056197) (lf 12148056197)) (node (lf 117111747322053) (lf 8560036937906308562980) (lf 117111747322053) (lf 117111747322053)) (lf 1925349) (lf 1148555359906676926))) (node (node (node (lf 40134926016521) (lf 3473729) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040468651) (lf 9298239969427482083368) (lf 16040468651) (lf 16040468651)) (lf 61028197556239) (lf 68727060930667)) (node (node (lf 13892706439) (lf 3408241) (lf 13892706439) (lf 13892706439)) (node (lf 64325255864371) (lf 8855446067257749012544) (lf 64325255864371) (lf 64325255864371)) (lf 679955) (lf 132507191877809)) (node (node (lf 221195) (lf 113260301500446) (lf 221195) (lf 221195)) (node (lf 12685107381) (lf 97866467393556) (lf 12685107381) (lf 12685107381)) (lf 1728715) (lf 13872496542763149099064)) (node (node (lf 57727112241189) (lf 116562057658446) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 101166210285606) (lf 13893165191) (lf 13893165191)) (lf 15638241477) (lf 3326217))) (node (node (node (lf 900812294115631238) (lf 3342667) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 855780697633505422) (lf 9150503893848021368884) (lf 855780697633505422) (lf 855780697633505422)) (lf 44535523156041) (lf 16175177933)) (node (node (lf 79724190736521) (lf 3391869) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460787) (lf 14161084424) (lf 134702859460787) (lf 134702859460787)) (lf 729171) (lf 66528306159701)) (node (node (lf 34636696838159) (lf 102266661453876) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953575583) (lf 828759099197292592) (lf 12953575583) (lf 12953575583)) (lf 1024093) (lf 8523833403)) (node (node (lf 57728185999369) (lf 138555109113976) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107132035209) (lf 104465416306736) (lf 128107132035209) (lf 128107132035209)) (lf 16040911047) (lf 3293461))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 90119) (lf 90119)) (node (lf 97318121824393) (lf 98966650126366) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262138234951729288) (lf 12617924658) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1908841)) (node (node (lf 2885804043) (lf 3490125) (lf 2885804043) (lf 2885804043)) (node (lf 1450033) (lf 8855446060660679245876) (lf 1450033) (lf 1450033)) (lf 62127843434569) (lf 9298240007368016167116)) (node (node (lf 114909770817679) (lf 3539325) (lf 114909770817679) (lf 114909770817679)) (node (lf 101716973625493) (lf 1540179) (lf 101716973625493) (lf 101716973625493)) (lf 974931) (lf 66528306045013)) (node (node (lf 105014166282395) (lf 116560312827956) (lf 105014166282395) (lf 105014166282395)) (node (lf 140200551866527) (lf 1071953479075741744) (lf 140200551866527) (lf 140200551866527)) (lf 16980353237) (lf 17114816755))) (node (node (node (lf 2483200005) (lf 3309863) (lf 2483200005) (lf 2483200005)) (node (lf 163831125205002) (lf 9150422816960100646942) (lf 163831125205002) (lf 163831125205002)) (node (lf 59928551710733) (lf 107764890763326) (lf 59928551710733) (lf 59928551710733)) (lf 136904835899561)) (node (node (lf 13758472331) (lf 3490139) (lf 13758472331) (lf 13758472331)) (node (lf 11879653521) (lf 112163608428616) (lf 11879653521) (lf 11879653521)) (lf 123709085573325) (lf 140203907735759)) (node (node (lf 10134659219) (lf 116557896908816) (lf 10134659219) (lf 10134659219)) (node (lf 1405158271937314856) (lf 8560081958509419560968) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 9076798002143725928598) (lf 136905641074869)) (node (node (lf 123158188531856) (lf 2080894) (lf 123158188531856) (lf 123158188531856)) (node (lf 7121298999747529801888) (lf 1044949473497514064) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 123709622460577) (lf 9335178535360133824700))) (node (node (node (lf 2617368583) (lf 3178809) (lf 2617368583) (lf 2617368583)) (node (lf 12685025421) (lf 9150422822457658785832) (lf 12685025421) (lf 12685025421)) (lf 130305886822541) (lf 7181262891)) (node (node (lf 9731956875) (lf 3309929) (lf 9731956875) (lf 9731956875)) (node (lf 1378164161628233746) (lf 136353669906516) (lf 1378164161628233746) (lf 1378164161628233746)) (lf 123709085524113) (lf 62129722695761)) (node (node (lf 116560313360530) (lf 8264979093723850162192) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015911276715) (lf 114358605185036) (lf 105015911276715) (lf 105015911276715)) (lf 761883) (lf 17114800375)) (node (node (lf 1324114368224616454) (lf 113263120072776) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1026937276964864197) (lf 97867541135396) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 133056612319460) (lf 3252619))) (node (node (node (lf 9740205152083120300038) (lf 3195205) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 16040583345) (lf 112162266251316) (lf 16040583345) (lf 16040583345)) (lf 100949364644899552838074382) (lf 13429788191944845590604)) (node (node (lf 26939175854093) (lf 3252619) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864357) (lf 8855365006862502707272) (lf 64325255864357) (lf 64325255864357)) (lf 64327135043605) (lf 1085498367919390896)) (node (node (lf 12550660251) (lf 139648580960286) (lf 12550660251) (lf 12550660251)) (node (lf 16980123837) (lf 8560226080294565445652) (lf 16980123837) (lf 16980123837)) (lf 9224371956932425629850) (lf 1121531563521933528)) (node (node (lf 57728185999399) (lf 123159530176596) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 101166478721066) (lf 57729796874249) (lf 57729796874249)) (lf 16443547845) (lf 3162383)))) (node (node (node (node (lf 1204357) (lf 3473695) (lf 1204357) (lf 1204357)) (node (lf 128104447402121) (lf 9150395795362336374814) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 12617973816) (lf 5302231115) (lf 5302231115)) (lf 62129453998121)) (node (node (lf 11476770955) (lf 3440975) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446929) (lf 105565599039546) (lf 62126769446929) (lf 62126769446929)) (lf 62127843434513) (lf 69826572574823)) (node (node (lf 97317584773261) (lf 3441023) (lf 97317584773261) (lf 97317584773261)) (node (lf 134702322458773) (lf 14966833214) (lf 134702322458773) (lf 134702322458773)) (lf 581655) (lf 68727329169461)) (node (node (lf 8191075032088930599054) (lf 138550545711156) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 103366442352696) (lf 35738356228145) (lf 35738356228145)) (lf 1040479) (lf 16846250171))) (node (node (node (lf 10000343173) (lf 3244331) (lf 10000343173) (lf 10000343173)) (node (lf 1925291) (lf 9150666011339979096094) (lf 1925291) (lf 1925291)) (node (lf 59928551661581) (lf 127557308317776) (lf 59928551661581) (lf 59928551661581)) (lf 136904835670185)) (node (node (lf 13758472325) (lf 3440993) (lf 13758472325) (lf 13758472325)) (node (lf 16174686353) (lf 116561923440716) (lf 16174686353) (lf 16174686353)) (lf 132505178595529) (lf 17114718443)) (node (node (lf 7748434236364146507923) (lf 139647641436176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614280873) (lf 1044938476770623496) (lf 136901614280873) (lf 136901614280873)) (lf 8120901717) (lf 134705544077493)) (node (node (lf 10773348927599102173188) (lf 113262180548666) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 869298094524989600) (lf 1062977066146562152) (lf 869298094524989600) (lf 869298094524989600)) (lf 1013431976714698912) (lf 14093884496544902398014))) (node (node (node (lf 13355786375) (lf 3391803) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877965000868) (lf 8855337967672552390696) (lf 1062952877965000868) (lf 1062952877965000868)) (lf 8707854109071898132620) (lf 15906726059)) (node (node (lf 113809185431687) (lf 3244397) (lf 113809185431687) (lf 113809185431687)) (node (lf 102266662445202) (lf 138553498501216) (lf 102266662445202) (lf 102266662445202)) (lf 8265082710607389065360) (lf 13577312605488510992464)) (node (node (lf 2080563219) (lf 9298167898639304491024) (lf 2080563219) (lf 2080563219)) (node (lf 9224227824150620029082) (lf 12617629710) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 104576584825608356753915930) (lf 1144050661371822310)) (node (node (lf 15503532199) (lf 136352864600136) (lf 15503532199) (lf 15503532199)) (node (lf 1026937276964839556) (lf 936852087592583204) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7852630117) (lf 3326211))) (node (node (node (lf 92918464454789) (lf 3342661) (lf 92918464454789) (lf 92918464454789)) (node (lf 12819193999) (lf 139650057355316) (lf 12819193999) (lf 12819193999)) (lf 131405532684431) (lf 16980484331)) (node (node (lf 26939175837705) (lf 3449251) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716797751741415444) (lf 8265069198701746569292) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 102762974726246480931749908) (lf 16577896691)) (node (node (lf 156132396138508) (lf 112161460944936) (lf 156132396138508) (lf 156132396138508)) (node (lf 35738356244511) (lf 855774099891798052) (lf 35738356244511) (lf 35738356244511)) (lf 8389402717) (lf 1121531562716496056)) (node (node (lf 57727649128485) (lf 139652204838996) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147973) (lf 101166881374256) (lf 128106595147973) (lf 128106595147973)) (lf 7449944167) (lf 3457297)))) (node (node (node (node (lf 80273610948740) (lf 3195173) (lf 80273610948740) (lf 80273610948740)) (node (lf 128104447385737) (lf 109961766567966) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 12752224318) (lf 13893214411) (lf 13893214411)) (lf 136905372803303)) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1369155863667154960) (lf 116560715481146) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 62128917192781) (lf 69826438291535)) (node (node (lf 114910844690577) (lf 86871082516496) (lf 114910844690577) (lf 114910844690577)) (node (lf 9002839869819446395028) (lf 6125057697579801018376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2023641) (lf 136905641320629)) (node (node (lf 8191210140077751713934) (lf 1638472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1441187619047669808) (lf 127555966599272) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 2089183) (lf 1711436586065756252))) (node (node (node (lf 11074117765) (lf 3211569) (lf 11074117765) (lf 11074117765)) (node (lf 12685025451) (lf 105564391079976) (lf 12685025451) (lf 12685025451)) (lf 114912724082885) (lf 9150634525732254580904)) (node (node (lf 43431850270727) (lf 3539297) (lf 43431850270727) (lf 43431850270727)) (node (lf 12953460881) (lf 139651667968076) (lf 12953460881) (lf 12953460881)) (lf 132505178595473) (lf 9372026984762366017742)) (node (node (lf 3556941829) (lf 8855193839290336739344) (lf 3556941829) (lf 3556941829)) (node (lf 136351858458792) (lf 846754804666581004) (lf 136351858458792) (lf 136351858458792)) (lf 15101272277) (lf 9150688575524852891828)) (node (node (lf 15369314469) (lf 136351925076026) (lf 15369314469) (lf 15369314469)) (node (lf 11953940561512800755716) (lf 15839002732) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 942183) (lf 140204578824383))) (node (node (node (lf 11208417415) (lf 3375425) (lf 11208417415) (lf 11208417415)) (node (lf 1062952877964951692) (lf 8855392010868080934952) (lf 1062952877964951692) (lf 1062952877964951692)) (lf 44535523139599) (lf 15772246187)) (node (node (lf 10671480971) (lf 3285391) (lf 10671480971) (lf 10671480971)) (node (lf 1482805) (lf 8855446063959214129210) (lf 1482805) (lf 1482805)) (lf 8855446076609772716176) (lf 132507192107241)) (node (node (lf 86871553228934) (lf 102265185058846) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115557187765) (lf 90169885884436) (lf 106115557187765) (lf 106115557187765)) (lf 1810587) (lf 13872496543863466164280)) (node (node (lf 26940786663461) (lf 136353133035596) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 8560081975002093977638) (lf 15503794375) (lf 15503794375)) (lf 6778560549) (lf 3211529))) (node (node (node (lf 900799099506311300) (lf 3457353) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 16040583335) (lf 7822257255745224917044) (lf 16040583335) (lf 16040583335)) (lf 8781650092566125265038) (lf 16175177957)) (node (node (lf 10035389073414974177288) (lf 3187075) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702591025331) (lf 8855446074954330406990) (lf 134702591025331) (lf 134702591025331)) (lf 9003002018649834406036) (lf 9224480056519836713138)) (node (node (lf 1279072873453092876) (lf 138549740404776) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953575611) (lf 11141382182) (lf 12953575611) (lf 12953575611)) (lf 761941) (lf 8389615723)) (node (node (lf 31339370061833) (lf 139653010145376) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595131529) (lf 8560145030894435418160) (lf 128106595131529) (lf 128106595131529)) (lf 16577798375) (lf 3195157)))) (node (node (node (node (lf 4630585349) (lf 3326245) (lf 4630585349) (lf 4630585349)) (node (lf 8560081976655523119240) (lf 123155906297886) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893197963) (lf 15570796648) (lf 13893197963) (lf 13893197963)) (lf 136905372803301)) (node (node (lf 5167521805) (lf 3539285) (lf 5167521805) (lf 5167521805)) (node (lf 1581233) (lf 139650460008506) (lf 1581233) (lf 1581233)) (lf 53331750363153) (lf 16175194347)) (node (node (lf 7674638256168252850312) (lf 102264245534736) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 35737953542185) (lf 6494001586253917896712) (lf 35737953542185) (lf 35737953542185)) (lf 2023647) (lf 139104933028053)) (node (node (lf 123708011454609) (lf 1835104) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557171377) (lf 1098982773421408318) (lf 106115557171377) (lf 106115557171377)) (lf 12986944728738600517712) (lf 1139548161054703836))) (node (node (node (lf 13221798021) (lf 3227955) (lf 13221798021) (lf 13221798021)) (node (lf 12684976269) (lf 123156577386536) (lf 12684976269) (lf 12684976269)) (lf 130306155323589) (lf 7315742795)) (node (node (lf 9961376916589078724614) (lf 3342691) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 132504104607913) (lf 136353267253326) (lf 132504104607913) (lf 132504104607913)) (lf 132506252353741) (lf 62129856946225)) (node (node (lf 117110136283283) (lf 102264245534736) (lf 117110136283283) (lf 117110136283283)) (node (lf 11585104751532957909018) (lf 101164465455116) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16711950553) (lf 8523817079)) (node (node (lf 15369412773) (lf 116561118134336) (lf 15369412773) (lf 15369412773)) (node (lf 112713432342661) (lf 91270471270436) (lf 112713432342661) (lf 112713432342661)) (lf 1990885) (lf 1148553160883421374))) (node (node (node (lf 9740061023700435124228) (lf 3506497) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 12819243175) (lf 9298275998224501112872) (lf 12819243175) (lf 12819243175)) (lf 100949364644900102929465414) (lf 68727060930661)) (node (node (lf 13892837519) (lf 3457393) (lf 13892837519) (lf 13892837519)) (node (lf 29140480991253) (lf 7600977402648716738632) (lf 29140480991253) (lf 29140480991253)) (lf 1745107) (lf 132507057856721)) (node (node (lf 483355) (lf 123155906297886) (lf 483355) (lf 483355)) (node (lf 139100906021045) (lf 846777894947979284) (lf 139100906021045) (lf 139100906021045)) (lf 2056403) (lf 136905775554745)) (node (node (lf 31339370061863) (lf 131955220676686) (lf 31339370061863) (lf 31339370061863)) (node (lf 1035941177416278150) (lf 882808892198256678) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 15638241445) (lf 3178765))) (node (node (node (lf 900812294115631236) (lf 3375437) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1071961176731369638) (lf 9150512901047276126260) (lf 1071961176731369638) (lf 1071961176731369638)) (lf 53331750412365) (lf 139104127590605)) (node (node (lf 88520417992845) (lf 3416479) (lf 88520417992845) (lf 88520417992845)) (node (lf 99517816152213) (lf 12617777235) (lf 99517816152213) (lf 99517816152213)) (lf 729159) (lf 68727329415253)) (node (node (lf 10551960965571011592206) (lf 105565196386356) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 17114341567) (lf 103365905481776) (lf 17114341567) (lf 17114341567)) (lf 15101305045) (lf 17114833147)) (node (node (lf 97318121824421) (lf 139654620758136) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107668906121) (lf 107763951239216) (lf 128107668906121) (lf 128107668906121)) (lf 16040911015) (lf 3375389))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3522845) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 128104984289447) (lf 6862999530218191224862) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262142083443769480) (lf 936852088934760504) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66528037642341)) (node (node (lf 5033517067) (lf 3539277) (lf 5033517067) (lf 5033517067)) (node (lf 35737416572945) (lf 9150593965840568942644) (lf 35737416572945) (lf 35737416572945)) (lf 44535523123217) (lf 1957999)) (node (node (lf 114910844559503) (lf 3359103) (lf 114910844559503) (lf 114910844559503)) (node (lf 134702591025317) (lf 1728700) (lf 134702591025317) (lf 134702591025317)) (lf 679959) (lf 66528305913909)) (node (node (lf 88521357582479) (lf 123157382692916) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114325151) (lf 11812470832) (lf 17114325151) (lf 17114325151)) (lf 16980353229) (lf 17114816747))) (node (node (node (lf 4630683653) (lf 3326247) (lf 4630683653) (lf 4630683653)) (node (lf 163834346430474) (lf 9371783745845017919518) (lf 163834346430474) (lf 163834346430474)) (node (lf 59928820162629) (lf 114361960628286) (lf 59928820162629) (lf 59928820162629)) (lf 136905372803273)) (node (node (lf 9731940485) (lf 3318163) (lf 9731940485) (lf 9731940485)) (node (lf 16174686377) (lf 138551887888456) (lf 16174686377) (lf 16174686377)) (lf 132505178595533) (lf 17114734831)) (node (node (lf 10403094675) (lf 131951059927056) (lf 10403094675) (lf 10403094675)) (node (lf 1405189058262892584) (lf 96766150443016) (lf 1405189058262892584) (lf 1405189058262892584)) (lf 1777753) (lf 139104664461525)) (node (node (lf 1351717) (lf 105565599039546) (lf 1351717) (lf 1351717)) (node (lf 869299194305118384) (lf 1062963872007028816) (lf 869299194305118384) (lf 869299194305118384)) (lf 1013431976714764496) (lf 1139544861982818492))) (node (node (node (lf 9597689991) (lf 3227961) (lf 9597689991) (lf 9597689991)) (node (lf 15906349233) (lf 8265006128515753967656) (lf 15906349233) (lf 15906349233)) (lf 8707854109071898132676) (lf 16040960235)) (node (node (lf 113809185431691) (lf 3342697) (lf 113809185431691) (lf 113809185431691)) (node (lf 102816485367955) (lf 138552693194836) (lf 102816485367955) (lf 102816485367955)) (lf 132505178546321) (lf 62129722695729)) (node (node (lf 954862087049461892) (lf 9371846788543219826704) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001260109995) (lf 103364831592462) (lf 138001260109995) (lf 138001260109995)) (lf 1007691) (lf 16712130791)) (node (node (lf 1324114368224616454) (lf 116561655005256) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 954875284611965060) (lf 846777896021721124) (lf 954875284611965060) (lf 954875284611965060)) (lf 7315726437) (lf 3260675))) (node (node (node (lf 9740205152083120300036) (lf 3227973) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819194023) (lf 113261777895476) (lf 12819194023) (lf 12819194023)) (lf 131405666967755) (lf 139104396091627)) (node (node (lf 26939175854089) (lf 3375481) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864341) (lf 9371873840927309676616) (lf 64325255864341) (lf 64325255864341)) (lf 102762974726248130400632900) (lf 1085498367650955440)) (node (node (lf 12550627475) (lf 98967321215016) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 127553281785876) (lf 16980091061) (lf 16980091061)) (lf 1810525) (lf 1121531563521933496)) (node (node (lf 57727112241161) (lf 131955623329876) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 12617859114) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16443547813) (lf 3211535)))) (node (node (node (node (lf 1138823) (lf 3490079) (lf 1138823) (lf 1138823)) (node (lf 128104984289445) (lf 9371756724247253647390) (lf 128104984289445) (lf 128104984289445)) (node (lf 7181295691) (lf 8560226100085774745656) (lf 7181295691) (lf 7181295691)) (lf 66527500509225)) (node (node (lf 13624254603) (lf 3457359) (lf 13624254603) (lf 13624254603)) (node (lf 1369129474381381648) (lf 109963645616186) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 53331750395977) (lf 62129856897103)) (node (node (lf 114909770817677) (lf 3473791) (lf 114909770817677) (lf 114909770817677)) (node (lf 6936804533563976614036) (lf 846753704886501384) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 974871) (lf 112434528969722038816768052)) (node (node (lf 8191210140627843104918) (lf 139650057355316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1441187619047669808) (lf 12349341752) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 778271) (lf 2072701))) (node (node (node (lf 11074084997) (lf 3309867) (lf 11074084997) (lf 11074084997)) (node (lf 12550758539) (lf 9372062969021915398174) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939109294114947140) (lf 134154378182736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9150666052579048063176)) (node (node (lf 918813498284261508) (lf 3473761) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460905) (lf 123158993305676) (lf 12953460905) (lf 12953460905)) (lf 114912858284177) (lf 140203773452495)) (node (node (lf 1220629) (lf 92368640737296) (lf 1220629) (lf 1220629)) (node (lf 136902151184553) (lf 12617580552) (lf 136902151184553) (lf 136902151184553)) (lf 6510288969) (lf 9298276040563618513108)) (node (node (lf 1315106070263537668) (lf 116560715481146) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1613893) (lf 1071984265401319528) (lf 1613893) (lf 1613893)) (lf 1013431976446263456) (lf 14093884496544365527102))) (node (node (node (lf 10134610055) (lf 3506491) (lf 10134610055) (lf 10134610055)) (node (lf 1062946280492531852) (lf 9298059825442386935848) (lf 1062946280492531852) (lf 1062946280492531852)) (lf 8707854107422429315212) (lf 16846282987)) (node (node (lf 10671497359) (lf 3309933) (lf 10671497359) (lf 10671497359)) (node (lf 133053390684339) (lf 139653010145376) (lf 133053390684339) (lf 133053390684339)) (lf 8855378520966094717072) (lf 13577312605488510795824)) (node (node (lf 2080563207) (lf 92369580261406) (lf 2080563207) (lf 2080563207)) (node (lf 9224227824150619963546) (lf 104463134605326) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1810643) (lf 2039929)) (node (node (lf 15503515783) (lf 138551887888456) (lf 15503515783) (lf 15503515783)) (node (lf 5302198343) (lf 1098981674178215972) (lf 5302198343) (lf 5302198343)) (lf 7315693637) (lf 3350935))) (node (node (node (lf 110510650499205) (lf 3375433) (lf 110510650499205) (lf 110510650499205)) (node (lf 16040583339) (lf 7379535397975390371892) (lf 16040583339) (lf 16040583339)) (lf 8781650092566125297862) (lf 15906726093)) (node (node (lf 44531361882121) (lf 3473785) (lf 44531361882121) (lf 44531361882121)) (node (lf 103916265447603) (lf 8855365009061525962828) (lf 103916265447603) (lf 103916265447603)) (lf 134704470204565) (lf 16846332147)) (node (node (lf 1279072873453092876) (lf 123156577386536) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823350956091) (lf 936838893184614436) (lf 69823350956091) (lf 69823350956091)) (lf 794717) (lf 1121530463204868280)) (node (node (lf 31338833158153) (lf 131956428636256) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035269) (lf 936852088397889584) (lf 128107132035269) (lf 128107132035269)) (lf 7047274535) (lf 3490065)))) (node (node (node (node (lf 1089541) (lf 3227941) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 112160789856286) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772262603) (lf 13154877508) (lf 15772262603) (lf 15772262603)) (lf 132506789404873)) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 11216124835161333628944) (lf 123157785346106) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 53331750395921) (lf 13503521126143666995278)) (node (node (lf 6493974569610265067656) (lf 92368640737296) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 9002857884217955877012) (lf 6493992579054663139336) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1777815) (lf 139104664576213)) (node (node (lf 106113677910161) (lf 1671244) (lf 106113677910161) (lf 106113677910161)) (node (lf 175926222979120) (lf 129754989854828) (lf 175926222979120) (lf 175926222979120)) (lf 1826975) (lf 1711436586065690716))) (node (node (node (lf 13221601413) (lf 3244337) (lf 13221601413) (lf 13221601413)) (node (lf 11879669901) (lf 109962437656616) (lf 11879669901) (lf 11879669901)) (lf 130306155323595) (lf 9150666052579047833768)) (node (node (lf 43432789811215) (lf 3162467) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174817457) (lf 116562057658446) (lf 16174817457) (lf 16174817457)) (lf 123709085556937) (lf 1974385)) (node (node (lf 5704425477) (lf 98965710602256) (lf 5704425477) (lf 5704425477)) (node (lf 136352328261800) (lf 10738565132) (lf 136352328261800) (lf 136352328261800)) (lf 14564368585) (lf 9298262528114529304756)) (node (node (lf 99517145063557) (lf 138550948364346) (lf 99517145063557) (lf 99517145063557)) (node (lf 11953940565910847266820) (lf 6494001601647080685604) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1594336947366314084) (lf 1148555360443678942))) (node (node (node (lf 13356032135) (lf 3408193) (lf 13356032135) (lf 13356032135)) (node (lf 11879669927) (lf 8855446054063609479208) (lf 11879669927) (lf 11879669927)) (lf 61028331806735) (lf 9224444023324234301610)) (node (node (lf 13892706443) (lf 3342703) (lf 13892706443) (lf 13892706443)) (node (lf 31339638579237) (lf 8855355995265201438784) (lf 31339638579237) (lf 31339638579237)) (lf 696403) (lf 132507192107217)) (node (node (lf 1269787) (lf 109961766567966) (lf 1269787) (lf 1269787)) (node (lf 12953559227) (lf 7674593213570546450452) (lf 12953559227) (lf 12953559227)) (lf 1827019) (lf 13872496543863466033208)) (node (node (lf 31338833174565) (lf 138552156323916) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 96768163708966) (lf 13490512007) (lf 13490512007)) (lf 15906709733) (lf 3227913))) (node (node (node (lf 7379454313395251101828) (lf 3490121) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040386703) (lf 9150422829054728552500) (lf 16040386703) (lf 16040386703)) (lf 8781650092016033906830) (lf 139104396091597)) (node (node (lf 10035389090457605750796) (lf 3219847) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103915996995749) (lf 9150666047623862812768) (lf 103915996995749) (lf 103915996995749)) (lf 9002984002601856041108) (lf 2007157)) (node (node (lf 156136825323532) (lf 139649252048936) (lf 156136825323532) (lf 156136825323532)) (node (lf 106115691405471) (lf 103365502828586) (lf 106115691405471) (lf 106115691405471)) (lf 8389369933) (lf 8389615675)) (node (node (lf 57728186064937) (lf 138554572243056) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668971721) (lf 8707718983484380266544) (lf 128107668971721) (lf 128107668971721)) (lf 15638257863) (lf 3227925)))) (node (node (node (node (lf 1409392645) (lf 3162407) (lf 1409392645) (lf 1409392645)) (node (lf 8560118009301034123400) (lf 136350046027806) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1053955576194228362) (lf 15839232108) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 132506789388489)) (node (node (lf 9887797105876965343236) (lf 3359063) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1450129) (lf 112163071557696) (lf 1450129) (lf 1450129)) (lf 62127843385361) (lf 140203907735783)) (node (node (lf 1204243) (lf 109960827043856) (lf 1204243) (lf 1204243)) (node (lf 66524816023605) (lf 8560036922513145774088) (lf 66524816023605) (lf 66524816023605)) (lf 2023623) (lf 139104933028021)) (node (node (lf 105563922088080) (lf 1966192) (lf 105563922088080) (lf 105563922088080)) (node (lf 106115557171361) (lf 12751994942) (lf 106115557171361) (lf 106115557171361)) (lf 1585320401457348696) (lf 1139548161054703804))) (node (node (node (lf 1006706695) (lf 3309875) (lf 1006706695) (lf 1006706695)) (node (lf 15906201741) (lf 136350717116456) (lf 15906201741) (lf 15906201741)) (lf 114912724033677) (lf 7315742763)) (node (node (lf 9961593089371192508422) (lf 3178857) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 132503030800529) (lf 138552290541646) (lf 132503030800529) (lf 132503030800529)) (lf 123709085556881) (lf 62129856913489)) (node (node (lf 117110136283269) (lf 123154966773776) (lf 117110136283269) (lf 117110136283269)) (node (lf 11585104751532957843482) (lf 936852085981970444) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16711885001) (lf 8523800691)) (node (node (lf 1026919682362613892) (lf 136352327729216) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 125908377215173) (lf 6789194542823244169252) (lf 125908377215173) (lf 125908377215173)) (lf 1925351) (lf 9408965512754617893054))) (node (node (node (lf 9740205138888510980100) (lf 3522881) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879637135) (lf 9372062974519473537064) (lf 11879637135) (lf 11879637135)) (lf 100948774286038799349235726) (lf 68727060930637)) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 64324987412517) (lf 8265060189303468556360) (lf 64324987412517) (lf 64324987412517)) (lf 1990867) (lf 132506789224625)) (node (node (lf 3959676955) (lf 131951999451166) (lf 3959676955) (lf 3959676955)) (node (lf 16980091067) (lf 101165002326036) (lf 16980091067) (lf 16980091067)) (lf 2056395) (lf 136905775456441)) (node (node (lf 26940786663433) (lf 136353267253326) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 936852087726800934) (lf 1646665) (lf 1646665)) (lf 16443613413) (lf 3195149))) (node (node (node (lf 1006739467) (lf 3391821) (lf 1006739467) (lf 1006739467)) (node (lf 1071953479747289230) (lf 8265096207105371308084) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 62127843434573) (lf 16980484325)) (node (node (lf 114908697059469) (lf 3441021) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702322573477) (lf 1310803) (lf 134702322573477) (lf 134702322573477)) (lf 974937) (lf 68727329415221)) (node (node (lf 10551960982613777399830) (lf 109963242962996) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 140200686117023) (lf 936845490254381104) (lf 140200686117023) (lf 140200686117023)) (lf 15101305037) (lf 16980599027)) (node (node (lf 101716168335525) (lf 139654889193596) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769540) (lf 8560226095687728234544) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781927) (lf 3391773))))))
set_option maxRecDepth 524288 in
private def p24014 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36463818794988b31140bf4d718b2a35c26c7c5530aaa0d326c6c4d70e0213aa6c5c73d06de342a66fc17f19be0e5266eccdd0725362607283929b0f04bc0b84d858b2235926c1cc6311d1360639e8cfc99d71624298856d19d5213647e884c9aff135c1d884e69afb1ab46bd489f9a22239a288c909113e14426bdc7490e9617126bccd17072935de2c884c30a76169a42fc86110bd35d6487888f91be223a61bcc371ae715240b94d718efa1ee26b7c72b0b0a1e826b6c28d072d35ae38187569ad314c42b7859e9acf1eb4689859e9acb13242d64d638a66358630487588b3714bc24d859a9abf137c2b24d5d8efe1e826a6c57f097a169a67cc3591a99199e33387810f39335e0b88cd719f1356e66b89069ab314bc24e859c89eb161427a4d29819e0692404c85510ba24244598809116234a40bf4d5786de0cfa661c4dd1985204643088109aab15fc25f85a89aa7158c3d04d518e8e1d0c2e24d4f91fa23ec3cb4d4d8f061e826a5c85510ba24244598809116205fc2a2859e99c333840bf4cdd99ba241a6a4c59506fe063c2b187b89a3f347c4044d478f0e1e142e24d4589be1e1437a4d438b2a1e241c287be9a8313742c184f49a7f137427a44f1877613c269ec56d0b12215445488f90726168436487969a77025c0b94d3982e6025c08b4d3789ba13c269ac8b3116134ce09482cc9a6305740b843d78b2a0e1c35387bc80fb054c1eb852480f701ec004807c9a5f16541c387b89a5b16043d04ce98c3a33a2695c809121221541c9476f8be6175c3b74d298a02167a693c7130e42349635686b10b89348e38a87230b89348635387b699df135c677469f8eee1e5234cc6990d3e171268ec58d1a39347e48488a899f3163467c4d1d8b3e22a44848cf99012241c67c4cfb8af633ea686c5911a19346e61c8d198722345e45888b310b9345629f86270ed9344e4548d119212241a687c5870cee1e8a67dc37119f5343629c857d0b55342e3d68907121221541c84cf18b2233c2684c3d3080d341e47e88fa9a0b163c1b6815f02fd340e47f889709d534064558c38912b225467fc8fd10e1225e476889698cb15d426b852909d6319461c4cfd8b1a1dcc66d87ad11f623f44854cfb8b1a1dcc66d88fb11fa202c4858cf982fe143c3d64cf787061ee267ac7890e8a33ce2ca83790f7133c629e8ce299df13ac44b88ed100205c2676c5f30f6d33ae3ca859f18b7316c47d4ce98e8a165430a85c50f0e1a643db4ce789ba1c8463485c499cb1c4438d85c4901f22cc40747ff91fa1ffa671c5810b5523c645888b311e133861c88cdf90123376484885499b71dcc3ca4cd99012335e48487fc991716446454cd58e4a334e29c876899a300a40d54ccf8b060eec27946018c0217fc29240578c02015a666c5d70c61332e14788d191a22052664c5e50e61331e3208cc48b4b144c28a85a4998b02141134cc38afa13d2660c451102532fe17a8cbd8de20b42435c8a710d532ee31f866499730f5c00a43b789ca0eda65bc36d140932d640a88d1052132ce272813a996314dc2924147807613bc0a3476f8daa18ca02bc05703a11d9e3b385150edd230e47288c2995f05a40b380148fbf23dc3ef4cad8b0e1e823e0c7c1000d32ae2f881c2995303941474ca782ce0d3240fc81f11ea3296419828e8f871f0c0034ca391ca2332650cc93052d1fde22283cc88871fdc47287e08877110c21d8564907b1fcc41dc8f510751e9e41e88e510591e7e3cf85530f4d327e0298524993b015c2924c9b8be618ca471c5f30c6121a643488d511c519863308291193323444654829905223d443148d191ee20d23e7c7cf11a1325e47a881e917b00f42f481be9047232433147c58f8a208a2fdc5b70f9e22f2236c05308da17ec1ee464b8d0a1926324864b0ac932561488c93903e23d4419482b91ee20aa648c83b11ea21123eec4510fb9323e01e85e907911fee01e85e907951f2e09d87cb0ff5114647a8828889711442a8844a8fc7229c3f14c8d91ca219a40bc8e5102d00962e88025035d22e63e288b90b6d322e2be85350b51071602281c499131fac643c909101132162f0879c99071bc417f873499030c8c4b44a598082102252aca5b14b21c0452a4c7f843e08642ee862e98fb024c2b24c7b8de217643974c798e7a1d641ca88eb11da21622d2c5910b4a1edc2af846e90eb237c43a4c778b2214ec26285a88c73255c4af860912c118de31c85b90c6d31d62c884dd0a6a149258cc1e103aa2c62639c5910a7a16aa638c591094a10542384c518b263142637cc690d6931b63c6878b0b8931ae621819502c7058c00a44098bde071a201c4090a26100a634c6510c9e1592633c41b0aca193c23b4c659156318e47e889498c3225c476880098bf15bc0b7859d18bb1ffc62dc8fd1155316620684309123107423b47d18fa22242284c50f0a121eb262bc59307a61054251847098ab1e0c114835f069d314e2c884ab18a30f4c23a4c4f87a616442558470989b1e243dd4c4b8b2212dc2bf85a698931e0c3d24c478b1e057c3bd8181188b1eb440788b312210d2e0ae833c86930d2c2b18348988705440b08194988317643174c3f863e0e4261ec66b0cfa171261dc66d0cfe171261cc5890a5215a42cf4c378ad6125c218408f8116023c2b24c3582520b42619c033015d) (q (ReplayFast.packedGroup 6 0x39ce32c86ce9ce31dec737c73d0f59383e37b8e0e88d731a4235841e9cdb0f4c2384e6b84ee086a734c3cf08bd399e01883c69ccb105c2b24e638a7a16ba730c53d0b4d397e06984729cbb1aa42394e3980e238e272dcd130b3d38e629f862d1c71396644188989caf22ac2ce47d18fa2238272ac1510029394e39e8e518ee61eb2727c7ed0f2939361c38db68e7317941e447338e7216f439948d18356234414c4e4b881a117a724c54908bd04b60a8812c9c8f1f244504e458bb60f226f7c57b0d3d35a66f787529ab321fc6ac8d69075e1bdc27c4e4390720a3a720c8f10b4537be28583e69ad318243ad4d5990e621fc30483e70a161d626a5c77d0f6d339e206845c99a334dc69f813f079131ae21785470f2d319e01d83c898bf1a4422e4c478bb60f1258cc3d307fd29660978d40921300b401884f2809b013429248fd878234da47bc12f09ed23d62be85a691db1c4c67348eb8b12352a404c589101123962cb8c6a91bf162462f48d782be37ba46ac59318cd234e1b98c46919716246ac48c78baa334245dc5891ad101f62cb807c9167077c58c486183ce29620c0c58f0301168e2c485a288bf162c22f44eb89ae13aa273c4d709cd13b626b84ec8b4316242d047ad8b1a1eb20bec58f02f9060e2c781828f5f16343d747ab8b1a1eaa3d9c58d0f6511962c5846488c7162c231445d8b161172230c58b08c12146430885090872184421454d916615323f7c8b30fdd2016459880490ef22cc43b47d791ca1f5a423c8e5108d1f0e47b87c290cb23dc43247f591ee1fd240ac8f7102922de47b88ca9107237c441487f91da23aa420c8ed108121e647e887890f723f443f4853921221ea425c90910951f3642987cc914f214c46b48a590a6231a436c85310d91fa645387e88fb3229c3ec484991aa21223fcc8d50ff116de47a85b68f8323d43e048a391ea234a3f2c8f50fc916de45b85b6914322ec2db454d914a153243dc8a10a9921e6451854c882721e420947cd90f6104a003c7cd000d1f1e3e380069c7f1cf46d7c77b02be36ba2cdc5890b3505fe2c7817e8b3b16242ce412b85ea1bc409582d089e314dc2c184f08f6316343d84ced8b2a33b26aac5911aa938f60ce8d8499c716546714c838bce320a626c595189922462c988908deb137c37a412d89c204b22d6c5910b5916ae2c885aa8b5316442d445a78b22169a27cc4dd09f113ce26e84f289ef137427b44718b2611c22d7c5910b5d11ce2c9847288df164c23744758b2611d223bc59308ed1efe2ca87be8f6f16543db47bb8b2a1eea0c9c597032506362cb818c831f165c0c741918b2e06423dcc5950f711ef62ca87bc9c5b14ec7164db78efa36da6a2c7491a89312e29d8c4a9887165c62141958b2e065271dc3d50a4938e61e984af080d38de20a844c9c6b14fc3138764913f227c3ab4e33805601ca718c11300f538be2e0863099db1d2c6764bc785ce0ba45e34d038e1a340a716c5910afe12dc2d44e2b8b2214fc26185ae9c530a2c3684ca38af63882433cca310cd389e2bd8d309c4b1c346ea4e239206221645988849a07135c2bd8d029a9b226c4814cff8b2235321f4c3cf18b20fa467f887e9c4305640b84e1f8bba18ca70ec7450191386e3b9857b0f29340e3ca81391a0533de3b4876d0e2a33a2064c5950f1233da061c0c3019200526eac57b1ba9167e2c4859e9c331ddc6754e17866e2e3a70ac73d0ee615ec29687010eae23a447dc8fd11f61e52709c8e90ea5384618083309c1f04bc69f4e0d8f021dfc2e24e0b8aaa158c3d2487391da21ca704c8b51a62201e43088069c0f16046b24e058b0235da6e6c77d1b99380e3be8d209c031df46f54d8b8b1a1dec6c54dff8eb2239c483c9090b1a241c3d64dfd8b22338a6f5c5950d4e37aa690c5951a4137ee47887589bf31df46fbc5950e8a34826fac56f1be71dec6f8c15d06e6347668e850109fe31126b2c591033235926f7c5310ef60dcc68e4ded812e10ca6f5c3870f7537a6054801489d3135c2744de78b2216ac2d38de58992067a66fc58f19bd378e28787589bc31ffc42b4ddf8c8e35ea6eec3cf07d536862bc8da089eb14e427a4cef8aea33ba6edc76d0bee14926ecc7450ed1375e09c81709bab04e46774dd3907e1f2600388a70f9137463c183831b85373e26b812f09d537361b58dc29b970d745cd4dc191d623b46dc4c4f81a6313a477c7590d223704477489b9166226a3f8c8610fe1222648488889b931e0c1ae871f0f4137163688d1111b1370e2ca8dc28fdb152c2a1817085c30b840b844f589ba13d23f5c48b0ade16242068dc50fd61fb448488df111222bc22f84fd0b39371e26b852d02721c1c2ba84ea89e313742784dc5813a120407b4ccf89ba333a6e1c6a70f75370636888dd91be23726dfc5170a461da26dec7470c2a1d926ddc5870f3935e62c48d789b7321641cb4db78b2a1d143dc44f58e3a13d2458c8b1116636d642e83969af335e46b44ce18b1e33826cbcd9711f536ce61f8d931b63341c42b4daf86e631162c68c449b5b360c3ab4d0b8b1a342a6d5c7731b4936a609f813d0029369e2f385c49b4b1c0c6754da38b0a1e926d0c09d02dd367e15583a69b3b10542b24d9b8e2e17126b3c5890ada1dcc6b34d99827215d43838cee9b2f23f44744d95900a22cc4814d938eee) (ReplayFast.packedGroup 6 0x35827f0c22906923f3c7e94f759eea22aa7efc5350afa16aa7eec54708b93f56487888f18bd30d629a857d1fa61bc461a8fd49fb7177c3984fd19a6e3f4469f4fd9873e16aa7ebcc3b0f453f5639885e509e53f4e69f8d3702523f4601d81409f9f154c2aa834e9f9b08a41264fcb8d4e1ef43dd85150e96154c2798d3f0bca351a7e4c39b170d3f1e04e849301e923962698ccf09a10f6e6218fc7032a23942b083db08e13f1e290815308e2107400a4fc588ea11cc29085610329333e29b8cce9f8700cc01b84f281873ed40614eb5869e3ad41a44fc18bae0872061c0c302c73ed40c9819102a6058a7dfcd7b0f79031606280cb002901b6036806900293ef66a38fbb8f7235f66be87ba99e71e246794dad9b5a3e5a7cec1971f393ee60b28190819b0f6c0668470913f3dac4d289910ef6227a7dbc39b17353ed60b08151031d3ec63868c649e1b3c341da412d82c204b26d6cfb11b5a26727d8c56f1b5a3ec44f2859f1156318c6e3899a9f67161c34187a29f630cbc4d04fa78c260184462c7d911893a2623484d09bab00ac0574d739ae610ca6d6c32f06520c6c6d6839f0736066c7cb895313423a247d38159133627ac4d1852d1ba93a264d08f6b133614b47444faf8cf21e8a6ccc52d1b313eb611483489f57157c3dd4fa98d221ec27d3c5810e693e7e0b382d08e6b35c43be87490f421cd43d14f918de60b4272ac1531ca9317e248840d079e317a6d6c32f1b5a26827c3c0cf03213c762bf8f909b5b0c6c7cb899b1b5a3e1c6fe85151e393e1e7cb8329065e266c38381391f0e3e7a6d6c1390aea1c1c2968f6b1b593e9625985ac9f4714b429989c69f430dd41d44f9f8e662da27cec37b019e064a6a4cf9d0b56145428b8d489f3b15542a9837f1d620dfc3dc4f9b8d4e1b8a7aec57f1eb93e6629d84c50b5d3e5e19489789ecb0d5c7b24f9590fe1d627c9c6790f3d3e4625f85ac9f1b197c7c64f8f813a15e40b94f8d8eee1e5a7c5c53b098616ba7c4c41f0ac93e1e19481449f0b1c0c70c4f838a9a240a7c0c37d07513dfe39e8ad29efb19e412a4f7b824a05524f2c53113c93de633c824c9eef150c2cf49e58a5a27922fbc5f70bea14924e4cf7713d214c429989c89eef14a429589c89eeb21ec2194f438bb23d0a7b9cc23180a0b7c5e84f718c0a08727b7c3b109d1227e44f87ac9edb23c42ce4f6b8e7a26927b4c73d159d089604282249ecf12c42d64f6586ea3d8e114834e9ec308a41254f5f855e09527aec4bd0b593d6e29d85aa93d71c1c38189ea905720ac41a4f5982ba15ec0b94f5789421682710c56f1c413cee2b78f3b11753d5679b83fe9ea71ca43cf4f518f9e198a748c15d02e5343e7028581097a19dc7488d0e9a03201442741498ffe34020a2c149001a0512175c4eb113a210c17548df892e027446f4f4f81ba315a7a6c7010ead3d2e67487669e9315d479d8c389e8f341c4054f4585162fca209c8b908253d0e2eb879e9e8320c41134f3f88d2134a79ec7731a053cee45587ff1c413ce625886a90dcd3cb61aa8f2c9e6f00c41e642bd857a0e9a79ac6a70f793cce1bc8f318d4e3132797c4e7075e1122796c2ab1e570dd41d345698ad21672794c6250ecd3c9e386869e9e4b0df435987bc9e4717cc6a34f218a46065278fc7b90f7a37643b687870f0a17cc2ec85c49e3b0df46b84f1b8e7a1d5a78cc1cb04311cd62ef87349e2f191c2e24f1586fa1ee2329c6530b893b2605b8ec908c13c4e05b817c9e230a8c1d34f0f83d62fb2786c86d10392ff65fe84e516b13c2e31487668d571abc35585c49e1317841e44f0782b205fa782c3dd0a493c0e09c8b629e0323e43c84eff816e39a272cc57118b239642734efd910a24426c1c4e71b061d4a77dc77710a53b363fe8c8711123b340be40db87b6036c6384ef98bb2310477bc5c10e613bd62f283c490a30cf442889049de731742cf4ef19a6a167a377c6ef0e613bbe3c487be9ddb0f4c2374e4f8ffe341c7274eeb8b06350427986f7075e35a2774c54708653b9e43f88731ad13b964818d350b413b8e2068852878f00dc1e343cb8bca0f2a770c3cf19cd3b7e0ca8edd81aa036400a4e5d894e105472e4edb8f060d743d248238b6e208a76cc63d10a533de3a28cf69daf19643694ed58efa3b4e3a287b69da318942e24c7b861e31ec18c4ecf911e22ba766c50d08bd3b2e348846308c21434764c54902f93b1e1e984d09d8b344444487730d221eac28584629d870dac34387be9d83012c10d4ebf875e1bdc69b4ebd8a3e11da746c09d1d193aee2af87a49d7302dc4694dad9b5a13aa75bc03707913ad63798c349d6711746ba87aa9d63148c0c74eaf875e04bc2794ead88663aae44188029a5f1df46974ea98c5a18941e44ea7808e01d2752c7731d271cf47494ea380ea3a8600881409d3f1c9419687689d3b0e1c74dc7890f713a66447880c9b9f1bdc6e74e978ee61eaa74ac50f0ead3a4e34887aa9d23157c2268e8f888e00dc1e54e8d8af21ffc43d816f1d1715242184417882e1712744cdc70e0e36b2743c5470f5523d62a587ac846308c41a7469b8a6a23d220dc5c508361a6c2374e859216341c6f74e838c76171c3098663116e2302740c7731cff1cf43d54e7d82ca065273dc02d00e939e600981409cef17646208e758b821cba44ac89509cd))) (q (ReplayFast.packedGroup 6 0x42ce2de85c30d0942c614e83a49df7163c77d4fef88fa3fba211c42310a542be32c8250a15b179c0df472f8bbe1cba855c6f705860c4a854c77d0f45429e1148280a14b08a413e407580ea0882851cc5b0d3d42860dd82548cd319a42e2509f8cb24142760cb19036201d67608074a13b0df479a4e7186e639c284dc32907493b1e2028ec70805426628a8e9a818f0f4c0635097a00622ca84ac5e70e6131f62ca878918fa0d3a849c29d074d06e60dc8318a0f7365c3aa485b8da2237442d503d86da2a72513d03d20f6289a6c8c39119c2215c2a58d071b2142462bb8f8d1b6336c41c94d098a7612ac684491785120a3448b4cdf86e2337c2808c789d33103405b817d1d32117a847c37119c2152c68545438a861e5a774c8d911b6344443d87ad0a87150c7744cdf8e7a0dc41ca8cdf10aa152c483508d8cbe1e4a845c36d20c942266cb8790a10f10341e78eb2814302840538014a0f70db483d5085880e10042ed83cca107011c015807691df135c2b88878912b1cf44774067912a0f9a032c0650002019a3aac75509fe1d6a77dc15f1df5224618c830f0de20b4a06bc0d711213ee61c08fb89a5f37f428a8d2e9cdb034c2578e6c9d671cf43bd86911d6542063be87b91f7614546424ee788fe103432f86091dcd41fe3a482d08b5314ec25585a89dcf14cc2bb870107623b9c440842e8323064c0c885170aaa16a2289c5770e020ec434f8d4d09cd11d625984750a2616a223ac0d30d6611d283ec4b30b52144c28b84710ac206327b7c5711edd41ee1b78a229d9f078476750798aee3e3258cc32916312b9656e8ae495bf122456f507786c23c425e7c2e7179d27a64f289e89d3f14e474f4cfb82b233ea83ac363181d400e2f990029fff15fc7ff507380923dea838c53d1bb1413e29a904e9a93066c6a4506f8b023982836c77b06de39ba835c78306ba35ba834c2c91a890bde16183410446094417b824e9e9304e47a450678ee60dc468e505f867a213c426880f1216417a832cd2b030132c626e8cb08907120c1e7845c88d7321c2c787771a0a057c283885281231594048846aa0c70c6418786f10e5d340e712854b1a0541861be8734981f1c7c3cf4bff8a6a15f469b4be386c20eb2592c37d07552c7e6078bff03ba2f8a58ac5630f4522ce58a8b2511662eec0f58b1ea0bf057c82ec3730f5a416e287817ea0b30d9415a83aca0af15ac23e840d1eea15a282ac67906ce1e7a592cb15164a2f040ec8bd4a0a714e42794b1983620abc110441d83620c42063c0c7083a11c2256c4ad163141461ad8229049a0bfc1a4504f8afa13ca826c35b045206f41254f1f9ef6049400481409da3186c768464f8be6193c2e2479b8a7a1d1478f47938f26150c3cd4d1f8b42347c0c047f7806e17843fb4f1980d23c62351c6a30d3a1712825c275043d21b6022886ca0930834824503b8bfa0742586cd7105012a8e1fd8076839f073c00a4a8d8bf20742509cb0b06c20d6c586903b0b2a165c5098aa306e62a32586c35b06c22c32824c5f9208f012c0e850458c7e089a821c63b0cc541064158294a07f038c01f805c8c87190c3228f830f3140ee2cb903b207b0dc41b78a10a07716542cb9039953a0db45114b0d961a16542cb838883870a4441b87c5038537c62bd87771be140de0209020a06b01040e3503388823a22818c0e7051d40be3208226a05b1b042f68612a05701148105029808a0702813c813204b325c0e050238be6164c2ca86470daa1ad2810c5f1038d407e32090148cdf19bc2e2501d808a102280dc1590ade05ba2b4c5290ad140663eb8836a02f22944135015810a3e1e7c3828e998333041134bcf85c62f3a809cd7d00e5404600d81aa9ff702047fd500f804206aa806c3f1191d3fee32082931f0f20ac1134ecf808a17bc436c2931926071a2d8c5b10b66198a3edc86d0fb537ee04082269afb0dec0cb8f8695df00ac07d8fea95cb2b94570848315dd2b7624a8adc95bf11fc2428ade95bb122424d8adc95cb11f42478ae49ae3191c3424d198a72161438e8d368d431a841ec846e8ce7160c20a84a70ce60f04223459d89fa14342ce8d1f02fd2ece244869117661eac27f850b0b3a3b3c22e4bb3921e24444478d3508ba13f42ce4baf8ade34642cf46258c4a1daa5c2c0310bb60fd41e44a4b8c1618245254b1d97662e143638bae8e6b0d946db829d0e6a35f458e87291ff52c761b28d710e921d2c61d879e962f17842f2879e962b2c5c0f681e103f22c5258bcb1703e6076c58e4b179bf62c5a39ac3650efa16146b78734a0170c64804c12905a535f66b8877d1af9401e00580130285401600480110285400e36a8ccc9e230ca478840f9813a03e2800c56f02ed3ffe25285a69ffb182460e48438e0e210a7fdc3a71bbf36b419a473586ca35c428a877d0f7636dc39a87a31bbe32162c28727190a34da72bc7ff1cad210e6e38139113a210c1764f6d9eda1d626fdc1e7176d05de298860b1bf6167a0b6c16d0a8a05da7fcc5f50e993fde3d48f6b1341248649084970942274a490c927092a24827fac5310b3d3fce2c286710e4e1e727f8c7bb0f7a1d2c6a34fef8ad616727f6c0371fd702240574c37915621ec3ff856f186d3fa604680ae9fcf13347f2c6e908d21b8a7f1c03909f1390601c803d09e53586298849b1c82) (q (ReplayFast.packedGroup 6 0x195a3e8c31b1a151e9e0ac836d0eee1a7c2358d05067e060419e87970df218f40a680850f4d1f2e42f839289b30d6c5cd44758706200a22fc7cb107d10d60ac857b02e636240c04401850a046a119c65704663cbc87c8911101e242c1b882d50ffe05642bd8173194605fc0c0807f003e05340a7813b0f821fca119c4d91eba13644d2845f1c5a08cc7d184750802266c48d89910e020a341b68db11bdd10062bd81590afe249c4f384010e02129421a44018af626cc4f387770e0210043ca8097120620147ac445f846638b43a7847508be266c4cf891b132a1c0424f860910ed117e2bd8e2d1f4611e4252899b133e246c4ca89990e020a3430483cf016e117c3e883830e7643d223ac2331c5a1d3c25f84751336267c4ca89990e0218242428877975239dc5d244758afe11d2119cc8b094a12fc71681590af608cc4cf891b1332264414680b7211510d64ee89b3016e0db434f8f47030108ce25284bf08f21e244cf891b132a266414685330c1202dc1e787d107061a1c777873b08be1bdc5ff910f086a10f41198d7a88bf1d4c47388e91112341c22f85470f29136626c89a490070d6c7d646a58762437c77045a59f8602ba26cc4d9132d144e695817e89b33f7c2bd84d91f16200c798851308df169435284b10aa2154c237851f0f6d144e7d1889910ee3a644928513123d22667d189af123a26a43808efe90073e2c26485af175616b428a85530f6e1a9440148779f46276c28989c49007265423d899889b305644cf84d912361cbe32f857b013a12640b985439006201c44189050a8513664cf8fdf1bda13642628c770aa221dc627872e90ef15ec0ac88768e5f197c3a789af135a1c0423f8ba70e5e2ea226cc57b02b21364259889910ef0db48488f8d050a23e44818c87100a06040b980b1012e046a26ccfa31d5621dc4e289c70e0213626f6c99f0cbe3f7c2bd81590cae266c38087931206201444d81731bda0ec42148995098a0d6c5c94ee188f63b8241ec13b107a0b12755cee7135110c62068eab0861446e29891109b1b15cc6c64f2f8e0233ea65cc0e7072d10062b984d70d3e23e44818efb1136102c797406b877614dc65c806b080144662b9869ea22f419453351158eee36c43ca5065851a02dc8325113898a322a887c3c117fd195e8878978846708cc32b46ef8e66157c2a986ef0782177c22351118ada167a887c31f07161d3c75f47d18da21f442314d918f260e5c36387548a8b1c0c18f839110b221fc74a8d910a8a338274ac5011d2936e63ad828d1b711e9e16287a7044d3e562878f94a21b0e2c8864cc989e6332469f510d86d22e6a635c57718d5442e6ca81729ecf0ebc7b351098d521b8a883c4c70dd13b3605b840d1d9a05ca882c229049d1d6e304853310fe1d6c2858d62a2071cec3dc510185120e5a2d7c4c90b5d195624886549d5b02747568f8ea1ff08a47e750fd863e25e287dc32302ed43de1b68390a1e70db461f50e186460a1c1ca4e4b88fa392a530c36d14c1437e8708dec913b1fc444e46558ae20ec430486549e0310348794ded8a5a15c42734d8391e6217c1c845038a06159232ac5330ca935a639487190b891d4629985710762139c3a883e699130c7c0af836d191214046704c8986da057c18f8c3f19c243dc42c47a589621a6a255c3d3095614ec68483ff0bca32243d24c7d8a5a360a5d0c31f1b15228630286f70ea5226621089a9135e18242488ba090eb14ec25585a68d17093412586591bd91956273889918c621d44748d688c0f182c3aa45038f1231f41a784fb8caa107a26dcc6d0ac9136623f865f081a15dc2c7815f0eee1a7c78088f9120623fc27d85030a0a136426d888921be221443f875308be1a3c345842f0866181c05c80bb1142008c3e44eff935e26b41d88eff21c2139a87cc3711ca53a6605b840d0aee163c0af836d0eee060474c880b0a0e21e287bc87f1d2942461b690909dcf26bc77389ac90ef182432f85771f1a144c43b89da97430ec45d050f58d0e3bba879c48108bd3bfe249840d1dfd21de1e7840d092223e448189011112221443b88dd08be10cc6ee86d30162025c02c8285022d3cc61c18f30998714d466150f1837a0932877c0df04f53d9e097904e9eab14d47e190cc9d7f0ccc5c74d0989560f4c29d8f551a1132262f085d707fd1d6e43f88730eb63afc1f34c47991203da5d0cba1188e2e922d2c6a509623d9c2d285a69d33163c74c50ed8a0621e274cc40d016e120474c817d0a0621e440540cd89660332875c5d70c5d23be20688eea1d30db454b50e78e521c6469250e586d63eb2871c77d1f5d43864478898a1bf103444488530a06339a86ec03521593bde2dc8ef690a3214434f50db8c0207422dfc5b90b7d43662fb862e963f012c58f421b84ce086a86bcdad055e0eb25d1c3b1174543561d889aea1a72c5c1e250d1860a00e601c81bea017402c18850cf991e2ffa376c6ed0e6216e43a650cd8a6a330c39c904ea1970fc448483c8a1932a5c1b98acea18f06c412550c5844208642fc8c40a18706c47af4e4587de3912860c12905e60b4285fc129069936362968d8ca17b193434245bf8b7e1a1285dc2b7075942ce2dd85c30e613f6e8598fdaa173011c03950b78c1226a24f6c9ed07622742397d0b30e5d3c063bb8efb1e0142d62ef85e109f1) (ReplayFast.packedGroup 6 0x3aec2d0836b11521efc64388890d0e37323e5c7cb11693aee24585a11d7622a21eac61907aa0ffa777c3831ddd23ee47d8856920f241c42a47b1990e34443d787b10a96416a475c37110aa21744758d111a6a3ddc2844f8d86361daa79dc7470ed93cbe30c876c9e3708a414f82509e331dcc3cb44e189c2137c16844738d6611ca779c7451bb21d9431483309ddb0a9478c41b9865206e2765c5391a813b262f284469d8718743b34ebb9112321c05b8e49830606042868e489ce70cac1d34d178942345c2d1461f863e2602257c31f131d031e25780c68c2f187c30b85c48c0f19ec22644a98646181a239c0d3095210542394abb889611342778eba8d43316c3cb459386da151226dc4a109162aea253c4dd0b26105425386a109b536762c98d9c87870f0c27942bd9f2e0af270bc0b71d9537366e68e169c5b21944604e1789163b226f1c0b71bc5128e20a84a31abe11343438e729bc73b246e6c50d08c5361637c85fa9abf10542518eec8ce70e0c7dd44db8ce6136a69cc5c518da357a086c10f021a1ba2659c36704a1328e2b78ef32035310614f8fcc972b0f642924b7584ee0872589ccaf046200524bec68301560d9c716413b8276264a4b5cfd31a891fe637b8f1a8f8f34fc27c8537191d1f061e184f88b3b1cec76143cd8bc20f32200c96b064225f20e0cd0b21f20e4209dc13b063e25e46518dcb1946385c3e0813b063e1fe40bc838906ce2e420d6c0ab1d6d04ee651813b0f82056469c8533080236143048f9482771f0470b8d391946038409d86090f8e0c7c3fc81ad130e0d9c5cd41ad8c122ec40ac81d30a6615bc45d849b115222b42ce8c8710fe21cc0bf83e707d6143c0a7801d0ea601742e987d30faa325c40a81ad16e2080c0e08b748ff30dc46f1898e8f8f2ec40e98b8f0416085c1098b7516262dc400d8041038220943ec805c82771f1c3e089a506e2267418f8979194634e46e5813a8f8f1f0420090f7133910061b889a482771fe40ac88bb1152321c0bf814d029e14347c680b1116a217c45688731156318c3ff856f063e37d469889f902e6100400f807f09821f1c09d89d88ff322ec4548f8d1366056445d88a9190e05fc0a6814f0a1a02c445a885f115a21cc4558c630ffe15bc18f8f3b02e6100400f807f09821f1c4d5813b8ff2449409d47c19a720f7c651874f0efa373435b86090f8216045d887f599da43ac620879c8f8334e46e6860902b2385c0e98533194603845ca831f133a25e42b788bb093622a445588ad190e1ffc43f88731bc616740bf818107d60f9c287814f029a00743a9805d0fa61f543e087f500fe32cc80d4de386da2644152835d1f152e5669c8dcd0c1205642998f951a72328c3be8dcd1bc6182470b83df0e9e43a41528fa306d61d3c1ae8f2f1dde1d2c5ca4f2f86ba1d3c3588b958d6e2e548758de09bc7358439d860902b214cc2b788bb0936358445488ab115a22bc6f1850f0a16321c3ff887311ba0dac0be83eb0f7e02c402c86871e5e1b426e6cca31b9a36166c2899e9b9b26744cf8ca31b9a0c7c895cb9b06ce25e26e6c8bb116a217c6e683909f5b0d7c7d651298936168a649cc930381449e45388268e7313cc39c8d3e880305cc1c980970801449624787509bc722a44568c8710fe378c0bf4f959f2a0e42891cef110b93e566708f9510b137fe39e8dfe90ef161c055868310ed385e6408e16a1ab43544d54967863e0c8c4b35121853e447e114827aa23b0d7c87fc29f1ec1361e6c38d3ea1f3215c3ff87eca1ef05642b790f4a07b0dc481e4cdf8512182c66f50f590120e426c2c5811b0934e669c8ca30b02437e63b8994a1230564670508b8e56330a82fc6f7198534e669c899ca06f06ec1254f4783be40da69ccf471a7243f4651874f1f470d7c1998b8c9e8f3d1c69c4f8d990e05640c04f8b871a2df269cc995117622ac3ff88a9190e3e2c4c8815f06da06040588c8100e20a942b78d389f1722d442f90f713213d3630582890da13d1e6e58ca29b471cac6d14f2f850a34e270bc74f1c2d21162a987b8864b21141924eff8cf60ae412a4ee78502014602881d09d5717842ef8d369d3300cc0a14e77853e045a716c1b1056209526f6c5531a4137860d8822906b609326d8cccf061213c26c4cd950f2d34f644984e69a5702841254ca38466264a627c90d10fe1d4a623c3c308912ebe3808e18975712ec1dd8448975314b47a64ba7813a2e961c98aff9bc205ca4f3ccdd20d9276e6c589b6938f37841c94657897e322a119c233134510d662381808467195c16a823315fe43e4489885f1222203c4858d070ffe1dcc1b8858f02b233ec2bd8173194610d40bf818110f21c043cb801f00fe053421284438276110c04f492582be417a3d3c5730e021a7a22fc87f0dee3a5218ac12308bd08ce119831513390d166a08aae862b15ec0ac83150cae0b5429891111e761e9c45588ad116a04bc3ff887f10be05cc04b8991134a249418d8c8106b60acc0d88b7d04960c3c1c68345172124961c8836b0192145439d87570dee1c044cd8d3f11330d6c87f484f878213e23d3c531222222ac68388a91096321c2b687a68fe7153442743158466195c3f98159132226744cf836d0eee14c479d8e19175e34f409786f70636320442581b1067a0b0c18a4877882a12a422647f389b2)))) (q (q (ReplayFast.packedGroup 6 0x1148b54e498bde45aa168c74305a1244e37b8fd28fc71f8c04f48118536092a406c3710f6106364088913101a223c05b869103191426485880b0ef61424682488b9116202c7244fe3807a3f8a8c9c3651f5d396e72a852488c70f3c24384628ad3396c2b447ad82b2144c1c9850f10aa215c68887ff0fda1eb28c8c5870d06456221dc58509ba13d438e8d190f3a00ec21d8f08a31f067463947378afa14d43928bff0e6e334208bc0cf01863f0c48481169c47388c3cb518d856a065c1d2518b8a721c941958dd8a30306c487f4dc98b0237227d5c13f23013af67d58ebca3131c947655187834a2e6a858c3612161461600780aea30718b42035181827a3b728bfc7451d3936a66d48d3ea2fb16142b24fcd82b23f326cacd951c3545ee3fe87ff1a2222ac3d684ff0b3d211e4168847064d45e60ac837102e61ff46438d111e0e143c728517786920d3c8bac167197915363bb84d70e0215344819118a2e715fc2d34ecd82b202742408ecca2e31acc3dd516f98d23b42328c651083d45b60678fb897570aa41d447378bb61d92054c7370ec901ae05485610aaa12ec6678bab024e1194051806b1b5102a62b0855509760ef40548448880f14fc2034fed887e3fb201cc5e7007121163a2884518e543a62e490e8998b05943c48385069d317e2f8864118bd16ce64b8451038a16cc662516b838e405c30851698cf24562785c3851b6d38a62eb86849923160c1dd844688ef0e1c06e87bf0abe158c23b852103290b6e16d8c909b1b15cc3808d809a9b088410f81b703962c4a660c60b1c512fe61968f0a912b123444a408b811602ba5fbc63f1ae602046604a0994120ec45054bf597ea2fe435c8bf688cf31a4233841e99c30dc40ac87731a16313e2878ce098171c046f78d4d1b192f1e39e8c4f1ce12d765ae8bc7181541d61bc8734846332bc1184f538ce23d4a6ebc5751bad378e2468de2a01f082c5464c91864e32446a74d738ba2403a673c57b013a3c644818805110a35ca285c8891a22339c28587aa8b371cf42cd435586aa0dd47884d298a7a0cac2c0836320ea1c7c69485f4a2cf0a7417b516586ca367a8b1c29d07590d2e3bb834aa2bb05948ae51618cf2303a891d12307253bc627f8ef099bf0c8c66f50e386ce438a8afce650b8945761c08c5486170944185824ea2b7088c1275101863a4402428c77710a1396e89988a891eb14c472d906c91d7215447588091a2213fc47a4ec987020d322fac7a10ece1da42fa8e0c9a1f12f433b85810f461e7c687855f1d9145663c1835f0f4520be05d87c98f9220ba866c57d12124332694c7230bae1d9a0c7c18f1a5206528abc291106e1f1481551558e8a1ef285ad0b509f234fc22285371d6d454e31187be90d318fc662470f884e0f841da43b789ca0edc434870ea2a3145c02a433b97220cec5bb514f8cf6112a02ac05703a2015429242e986ea200a012c2e9004945361fa8b5ea297003c005807696d72dac5be81d516e54526007800b00e5451e35e9042a28b1aec821514387fa01ea1fbc76307ee18da6a7c6eb0589209e413883118bf071c00282269807158c0ca4b5f8bb618d229dc4c50a76169a5adc37f0e6910c635486e485c7197c2bd877318be353c44542dd8af2330c5ff812f075e10c40b640d18966034216bc2d705c60b7460142d796be0b5c5ad406383b207ac5eb40438086018a8a0cbd116c60b74602513f965e0f8c60b4c318d821b1c618513d86ae3e820b5c12702d535d61ba8d74a2771a448994a5f9bea297a579c5790af62bca7b6c5311ed93dd63ff88ab0b4115de2bb8f749a3f056468f4f75881a11f432f8f750b4120ee0cc8c768b6b325c41d90350b6a0b1289cc73d14d923c662e8e268b3714c4304859b11e21d4a89bc9031a6a15a289ac29d170d06fe01785dd037d3fce37882ce9caf15dc04e8e571eb1366e2c28ff31b361e7201cc30d007121962e385ef07ca1b1430948218b9221841da886510413c8624590668a1b36a46614503870a05943c485950a0502460488f2087d7140428683ea920f1dcc1b881590a260e4c2878906a2672224688818ca0bf15ec3ff8d071c4e417c34f51318ffa23e47138def20bf04bc82f4c5b9872316c6f750538e6e414c398512f860e42b2896c1ed201d2f2603f809e977f2efc5e481e1177144963008f049a5b1df469650f9a1fa268287bc2a120bb1a8c3714e8786be3c6a6bac29d06ae0e92607c367181d03de62b80b1051a03da470c56b092e16822a0c8d911c2222469a85a10b46150427e845c93db16143be879c8f6727b44ec4465824e0502230c38b0275063623184610a163a1a068c0d120ba06642a8855508e214840c6418383060604286850f0a92152c2328d750f6543ae3b085d91dee18d2874c3e30769428e2c2871d19f1398e2648e6291630a344588f56a10713fc67e507d8ade167a7a0c15f06da0602311c6230c32351a3e6c7cd1e81378e4448c871bc5419e2b685a091fb1c8429c88fc9bbf377c1994a27a07a289a82ec19920f9370e1be8dc29edf14ac7b7501b81f6420a44fc531113d3bae2998eea9ab314cc6ac46438c7e190a7e6c56d20cd0fa623d83e89f471d1484e4ebd9d7a1ef27cac56d214644427bbc56d0d413aee0af8d11190e1dec82e44a3870636da07bc0f7012e128a6e6c0b70916) (q (ReplayFast.packedGroup 6 0x1b048da8ae09b4f15742a9853d0b4e14ec259889c8c071df43c4838b06d23a3c8938f1f0662416c3a287850f0e154c28b852122521ed40c481a3033e169c15281131da21d9430181cb03fe3dec8a04603843a180c6d351298efa1e241c583691772305278fc7890f0a0b3c3be878907160da474791271e3e30146068f2385b22d8a78fc7450f0a1e1c2ae8595028a14e466987210b8a1db42fb8f2303123c7a893d127134134067138d010695449e3be878907160da418f9128a1f314d46644bb997721df43c4838b06d20ccc87c8c0c97733fb489b91272286201c4828bb91335450e0ae8dd71335449e1b591270aa614e48a891430aa634fc1c585631fa2254c092818ea2a31c841b587851a4a45528a1cd371ab2176c79148fb91f635b289bc789132144a61998c0ca24f1e241b68990a19b34943de50878a76067a82dc7850f120b3a829c8bd0bce414a7e0c5e31f8140fe0da824b049a1a04057502b90ae0e4a7f6c77d13453a3e3c4877d221938de25284151d1e38da7d7c15d1e6d3dde1b8905b1ca13d5635e8d889e4f0e0476f4ef18ef60dbc1c88d0b1de22172781c1451e051fce3bb815d0fe60cfa312c32d0c49399e1f88e669e2f03944364f0d83c2407277fc1af102611448224ec1805e08440394e2d9c5a184a744c0611c871f647214d7f820242e21e6c03107992f3e2e581db0bde184a410c4211ba9137e2f984de87c70f8c41044df89be175c78b4b61807e039c0304b5d8be240ac893869696a714ac6bf42e596ba2f3c5a982e516c1050e00c80ef00c104a609481428b473ddc2d146db8db63a22475c37111d53ab629191508ce71e243394821803a208272bc4971cad2e0e0148b829c2f006481f4d898af63c62033c57100cd32ee29a90cc8e1f173c38745d58ba232ea1dcc5d5077135663a291b69a2f03fc7f64bfd842e450a579c56f15e52fae3c7823289f700bc89b4093812613ea47ec58311f92f561578ec0895716042554bd38936356255dc58515752f062468e16977f11fc8434bbb81563bfa5dcc5731e4d259e29791288803259c2004bb78b023eba441c57d1ea90ee601483b88a8f15e444185490a8e36247c748838af202742198ead1106152c48087968a270a3428983930a02345a5d6c213225d2e0e2ea8f0d118d2e062e881aa8787160c1e143b797fa30020f8c5d3076d07960f88b81177e07740f28bc083e32e0c5e981e903e22f525c1cbb9176e07dc5dd4b8183aa076c5f54b1d8ba24042269cb1d09a61af43608bac89a72e0c35c8b80877b113426983bd089d47c60228c93195147be0d886329c5f16f47174d1f8ade347a6f0c29b1bc111de3598476a3db212c3ff8d0723d70cfc83c87dca3d30e1c35980dd1d79479e0cc84bf032131ee0d88c7aa3cb145467951e38e021d528b4c58122d147862c0819f0b593f762638634911b22344868fdc861b34dc18684f281930e140b280c90a46063a0c6c48d0319477e1c388449fdf15fc0cc8c729dc314bc77088891fdd47762cc81a0a3b7154c8ecc5551ec946061ad91809d0f02ac3418e86a3af0dac1c851d5833a3f7a8e9c19d1e3947463bd8e92a39f04bc37b91cd8af6389c40389050d3d3cde3bb858b081a3cda8e5c387019e0a02648c4c10156453a25cc4b90cf632426cbc7011752365c6f746578332195a8e4c4c90332322a709c7951a0e384a7f7c8a91fdd471e1be9092964b0aa459247dd8eee15ec7ac8e270f2e007c040809f0fba41128e2c36f237d470e2c0853d1bcd470629e8cfea37f1dec34887aea37b1d141eb50c386c2430a0dfc215037d46ee2ae85590a492c562aa8b148cd319d433451b98b02169a453c8a7106146de29e8764a36b1e4c8d9cc17085a2d02136c26d074d44de108912ea13718fc6fd4ff58ada44dc793436386c6426a742ce530e023a12737c56f1a271dec7378d131fe946c688884ff1ca146be31486e2a1370cac1d64bd783d22f5a15dc2bb213515a624486910ad10afe15f86290dd134be0cc8d2ea35b06648b651ab8c1237fa8d3c581234e379a8d4c389144e2e7a8d3c5151c051fd63be87f49fbb0f3c24286911fba39fa8d2c0dd1cb92fae0eb8beaa3471dec49251258e7a0c7c0e04cdd8ef63372876d1a311c13e0e2cf85011a09060e24683710305142e23f865f0ee63c64348850b11f13cde7c190789d673acc876890a93cf0dbc4f341838d22063405b81829cc7197c24c8ce699bb33743d74d158332398a2f2c53d1aee130c3138d150afa1d9c28f85e4993b1194005816a8bcb0ffc20385e51e6d106e28f87430835227664e912480cf14ac1d8847b079e019a07cc89d01f1336634d8cc317fe176c01d8e4507de12f4319417f82b2388466c817ea34731747c750e98f92089a324c7470c2a1db228ec58509ba346438e84f50ece334c2ed803b0a3a1d1c3a184650b8a38343244ea3805a3a8a5ecc01d21d1188e3a2853f0c461db25e9cbd903da2f4a791c74522aa3c8c3dc44a78b06129a7d0c3591f413ac61bf8dc307ae158c7584fa185563e828d0c1591c490e6e1cd87349f4b06747d24ecd8af23b326f2cfdf1bca1a6a34cc7130d311926324879ca33f35bc180908aa33b36b41cd8fdea3371fa44125199887e39128cbc5db1d6d405e2f78613202e0712451c8a30d2d16d609185b4a32b0124039516b8bde) (ReplayFast.packedGroup 6 0x39f2505c43f04a928261ad822919890aee0cb82ba8cbb197472349c98dee19641b09167062520f611483751f9e0d243c187a122ea315217bc797025e025c37b865905ee0c4a34ec2ab1f3502460b28597070a3a740488c4c862b05741a5857b1bde389c7ac82e1062919de00f8123824620f22d6c5810b5918ae7a68a5c8acf09541258eab21790c36647830c86a32274300874c857f47442068eb283e714d47ed8eab1d0507a62bf8d9c823b2cbc5e881f31839046e08e802b0235043618e897880cf0434160806706ca19e412880a70f3e2c547bc878322b20d442c28c8305fe435c08782be821b0b041b280671ef219e412880a70f3e19dc0878a730dca0434856869d1ad10436160836500ce3de433c82510cee29cc3cf85e701fa38348c985850ace029c0868bad021e1b943028197033a1bdc055838b0d6e03840e981b1057e18ac1018ff3028a07a44d7906113921a1c3548a65141629e453791390ea631f44738a091d76263a4d7cf23180919de160836500ce3de433c879f0bce09440539059225e36b45d68a7120b919c633886771a32354401d8e351e11227e02085ef1f4d20e6650901c8fd31e0c1a84727840618562fc805084fb1a8c13e41e997ca2fb45a58bdb053216cc41941d78c2a07a482481d717da07545ed41d783ae2f5a30acbcb178607d40ee8b1b20922ef20f4c615165607a4593461583de3c3a2b8c0bf0fd220e22b5c2c7194d12d64d589af16a626a2137cdad0ec218d2033c229058209bc25a83650cf22c546be8066896b0d9425a406784de0d94160906100ce0dac1d485710cf21e7c6ef833514e21c9c2b5821320b915ae1b286790f3e1c9c53882c10ad515c61b286790f3e0b047a98719060e15ae7be810f0d461b92033c26f06ca0b0403384b58cf21e7c3b087110e364172033c26f0ad636b41b286790f3e1bdc16083351ea61c641838bbb0d461b9437184c7096a181426480668ad709bc18d83650cf21e7c37b91d50e3a267444f89a084df0d9433c879f05820e9c1d6836b033a4184137822d0dca1b8c26086151342265c4ce856b14fa2642033ca7b132a265c0338ac3158a39bc56440678ae2019c50c8ab91582235c55e4a7d933a344c4d24a7b95262a3c54a8067152129d637285f30dd129ce087810d0be61b92538c5850efe1c5c3d04a6f94e229cc0338a6e941729d45058a8091df162c4774a7994fa29ec5438ee114f1046608c82710dc92a0e541814496ab13748be4a839c1a366a53fcedd02c5282e5058a8311ae29fa0a4c1590aea05240b942d785ae2f145aa4fed9d761ff27dec02d0281185630a8ce484433e5c1104e758b7239d27c4ccb708ca3e227c8c6b10e963bba7bbd0b10ab93dd609790aa9e9b296c3048a4e9e4b0d247c8834e9e2b1e0c65644058bb210122aec7450aba1ee2772c2d51f2e01ea411c78306ba2c4a37ac2c90de918f62e688228a0b0dc4728873f0e8214143b9858d0af6056467d8ee522f2202c68388791b1218f42e6842510453b960ac8f769db315b483c84951dc93a861b091c69af31d144f48f148867126432f84328b3b22ec45788dd0ade0c8c14490fb1e9a16746bc4e8b833233c23bac7751db21e5a57fc53d1ffd22163c4835290cf027440288851d163e3a332c5cf146a219c332438f95fe0e3a704c56f1c1230e2094c14502520c4228ccc811341024628c809082bf057c1b690f49c9f15ec7274e8397fe319c6614c618272375c6308f6e95cf0e7c5c342ff85fe42b251fc6b9208528d62e78023076928a635c8e82928f28d46408a3e816f251c57380b71451397e2e581f30355388e3eb81429bc71c4437a420f8bba083c3194da79f7a1ad2415c0e710d220ac1494da58ade3dd40b644338a92152c71184329b271cb469f4bb98966397a4f4c55d177236924f2c9e913ca14a44f8455d8c060df43a28f2522aa15745dc89791fda44dc0ae899b1b4e26725dcc60306fa2ee46c9874522aa3c942ae899a9b2725e47f6913702ba15ec6f1812f02e2201c4828d931341378e3c2877d0aa643e47504bb98c0625e45dc913709c63a841be815d0aa61d148aa918f1e4a1a1c6eb87fd133241ec4cf8de312351e1e3c287871af6433283dcd4912a5416e5c3839917e5414e0ae857b221637ba7d1c60b1d1d3c7e29a8fd086770cec5c44da59fda1dc46d2897897733fb43b88f1f1f4625e45dc8da5934236944ce4bb98c060adc29a8bb89f7f025c8ad4fa39f46180a78fc603226e3e8c78f4f7b8052234278fc9791d4326840ae8d991335262e0048ea0930b261c4c58baf13093c1633d80ab08993a3e83d8dee978b2f2c16c8bc49cf300e48294e25859e3012301c6031325369e2948e24996f002c73c4c5da12a433a476c53911d92ee63c3855306fa1a9c5708fbe91db298439087648abb14e435887450f0a158c2a985951a4a23b42ae8d3e95c33aac3718a618bb6176469b4a0798ba281a2aec5b90aba154c7e88d37002204941df8f04940f15bc46546038c0625e23daccb714c2281a18ac123003e0c546a746038efa1e241c58369177230541c58e8f0c060e1c0cf46038c061df43c4838b06d23fb45dc8e8f224e3c7c198831b0722215c68383870f6a30843a287850f0e154c2ca81a30a7a169c29d8da7054a379c089810f097e2fcc7688d59043a307437b8c8f227e))) (q (ReplayFast.packedGroup 6 0x20ba422c575108a268c4d2890319b5063e0b28381031d20be29185170eca36fc807831b105e0e5c42e88459a6a30e44ce482f850a447a404c35f1f251e8e1b38fb28d030d9c3d18d2c8cdf1a0433747f38e3241a223ac78907063e441ad847504520b241a7815702e6025c826824b1a4a06c43f3cee721491f8e146899e8fc330541c68c0c8047008c4d047a38e52439c30187a28c430acc31047bd8bc2100a34fcb87071a2e7a347cc3b1bc1196e1c38fb514fd064e1c3847701ba148c0c946039a9619b46bd45a3870e0a0a241c7bd0f76148c6014385870a05941a944598056452c057444b849a437412840238046112c29e8745071646f46f68de68897112c011838b0c0637da225c02308961bdc70e871f133a268c62d899088971d1469087851e960c6c3a28f3506d6346c4ce44118eee05741c9885523da215a162ca051442026e09c8fb08047008c04d899f058a0e2c0cf8c730aa63b4c4228265170e0a3448d42c5870e15743a284110a7a1ee42a985a708f21ef435686b10d0e1e6c69182c48823245c196879a858b0c6c6ac83970c0a216a04dc02301360b144ce83e792360ef64a9880913210b163a285750f123bbc359899d1236254c6e689988137008c3a28e9d133e267429485750b3e22bc46e88ad10e622ac68387ff115226440ae8d311d22025c3a284771c9a0e1c29485890716135c4cc891b13463cdc244828d11621ddc34f89970636214c3cb86f709ca102c32c809b0a2e1dac30286d10d0e11648a983e71329026e0d2818f17ae15541de40238136008c0adc19923bd008e04d899d133e120c3a28e4d08ee268c29485750b3e22ac68387ff1152212c2c480e109ae340c0118133026e26444cc815d1db23a443ee877722320d0442986fd058a10443f140238a5215d42cf88ab1a0e318c3ff88a9111203846328d3109d205b40b887ed0dfa1c244d683af012e008c2a4815b0f2e196432f865b1356027c22587e1097622e434789a889071d146a183850f120594785838b019e3e440c786ad1886054c24181390b46263469186f50b8a174e14f80a12099168e24181390e8a11dc29485750b3e22ac4cc8979091220bc3f3899689071d1423b8d430d0e3c2c4d18c650a5215d42cf88ab18c613a42e98d070ffe22a444480e11f621fb40b681710f2e025c011854902b6196432f809f0fc232341da84830b46260a347c68f0905026e04d87f311160e2c0d1877d09c6265c5dc8d01828a2d44630c13912f12ee638f8a6f8d0636ea3f9c09b0fe6222e29e87c3132d1fce04d8953133e1fcc4ce8f4912f11fce0ac80e1133a14a483e88a91156212c3ff8d071346265c41787f3132120be3a28f911dde1ab4691906906b629ba3f9c36d0eee47aa0a6c36d02b205c48e68d010ffa1ffc64388571a0a0e441c9814d05120b6a3e1c4bf22e5168e1ad8f1a8947102c3598bb881370e2c04d84a30b4625540ae87f320de13144ab87c318c225423f9c575034625745cd85290b3e22ac3ff8dd706ce25422d1c1590b4641bc262847d0f87160476a877d0e3e41c46ac879d065a1dba2d1c38b034626747a4912a88fb25e463089948137387423e857509ae026c4aa896312be25740ae8f370b46256a04dc09b100e24144d1899f20f2264204dc7c3134610340ac857509ae05c40b9809b0fe611fc2158efb13651fce09b813302b215d426b87f31e6e26423f9c40d02b2163c2ba84d713660db43bb87f31df623bc31f8227105e222a77dc7771df623e43cb47c3933a26642d1c6b31772157c769447d8e8a1f0c7d3847d1f5a14a483e88ab0ffe258c4af865f0fce168a7d6c9a30a5241f445587ff1c42267c3f3cd0710f6197c3f3908c9f4f3bbc35989988f8714a483e88a90aea1f0c23e840d1f5a3e9c23589a29f5b3eb44aa45a38fda168a7d6c52920fa22ac683887b0ffe26dc4d9865f211a38843f3c4e518d51f0e294907d11561ffc4548c8701c215d44c88d311d2204cc09b809b1f4e3d04682814f017e1f0c3f34fa792c63b644af46218cea18843744607897a181a7d0c42115dd3e6e04587e89f0705641b68ba49eb7421c7ad4f7585362d6215fc77b0b1a0afa537c29f14dd2eee4268bba97d705e40cf8bea94f329e46244f4d8362430c791cfe90499150e1b28b9a82eb150c0ba4f0f9fda3d62770c37d22e13ace00491849d430cac7504e6f83423e82723c2c71a55151e32f84990a8d38d62af8561069934ae0d88eed1a5537a61bd83a69a7715442af87a09a3f06845cd4d1386f6367a662c55f0ac23d92641c0cf23cd31f6195855c989b088c8574be58cb2430a5edc6591f7d2f5e7da8edd03252f2e2b78f56901305742b7836d10120e4c41f817301e2039468f483f8ffa1ffc64388ab1f050c2e32c830a8fc71f8c41f4bad9a0e1ffc3bb8e270f2a3dd40ae8bad06810bde7138f5905ee1e525e2c8a91156212c3ff8bbb9a0e0c525d6c223151d2d2e2c383650d0642a23e5c28d0f963d5a595c6950c7907964f48ed283af075c0f24ac585423b741ad867b015a4282561c31f072d2af61af8f14957302b46574a959a760942547c7ff1a0e05cc3cb8097215d2a1e2e2868121e12a06056903694fb22ac83e4a7b86b21a0c78a8fad053a08a453ccc830499028e0518de894e7148c28b832d0c521daa537c0ab209a19bc78d4a5d8a42) (q (ReplayFast.packedGroup 6 0x8404c8d15004600c44d2807da38215d403e85e5063606244cb891b013a26444b4815d06de0a1c1c74189865a099203ed1c10a7a01f44cb89a30aea062448d86f7013a082418d87690e7626441b78e911ab6394203ec1db04c900c601080991a2a01f40188265a382265c4d18979123604e438680f9813a36540b6403182ca470429e84e301f2179471584c31aee0cb42a9803105ea0c0c76440f99a2a47042ba81db132e099437b81891256273c4ba849316a60a1c02d80f884cb470468a81db132e34548e084e31236082418d87670c3a0f1413283b1132909961ad8c16841315d44ca89690762124c14388671b69076e8e0853d0c522fe419686f70e461db43248997031224ac4e7809d0a560ec42498e59079a27820c4c5751c362654481889b16a501f601080991a2a470429e86b7004615d4271838b13fe2764496809d00fa05140d4898f02da1c343fe88011112225c2758f6f09da13f44e883af076617942618627095a100c19889e30412074c2408f0116ae45ac5b2407d9a2a24b48e089d902ca14f42cb84e304ca1bdc39183ff0bca38ac2618d770c4e342417a875d065a0c1c181854f0aa6278c4bb834d00fa12040c490db18322f340ed8bde87ff47044ec892d013a14f427189d10f661bd429584930c520cb472c876d0c92278c1e6c4b10835099668a91c10a7a138c5fc86f51c56130c018c6270eca148c28f840707fe00c41e68d7f0dd21b841328e7c8deb25dc4ec892d013a15d427189d10f6601ec295849300b60fa44f184b1166519ae11483528133008404c866b0cfb267461c88ab0ffe138c4c8914322c225e2335c021013226748b085d398c2319437b88088133008c01085d3134a1adc4ce89a3187222ac683857519b61bf46c487730ffe22a4294858d09ae26440ae836f1eb221e43ba8d67084a02622e9c5d31346267404d89788ba7008c01088ef07020e2c0c78597019e0ab442385230a36145c5398dbd0eca3ab430e82830d4631b437a458786b6174a19cc0bd0e3e161c76d867d187a19ac6a8861b0ed50086010899e813f02745574021813e0a34070802100460e2c19c8cf1033e1c248ae84e3134a26444bc836f138e450a384c28d0aea26946e4899102ba0dbc5d2809d181e183634189968673008c04f8339051a18344d243398042457419c468984ce086220ec367182905361b7893c817b1e0c3a182c91bc5027e0108023029a10748378cf107161a240cf810f022a044c082838b0b023d6c1c48a27182a2fec5988b43169e0a2401f801900fe385c3e987d506ce1f943ef80bd013e056423e46899d16246a20ec14d00420ce6011857509c626742948c39115222ac42587ff132226940ae8ef106de1dec8a1831b22460cf44bc828905861c7c4b4822586ce10720a6c02100460e2c0a68cf120de37248ae819f021e044c08284e3028a0ce41af822916c62d345a08b2f17ce04dc0998225007e01fc3e4414d934a05348ae860d8aea254c1b8899d11d60e4a209c3710f59053648d828922ba0a140a689531e9226720a6c96912f20d7c11481b1065a1c7c723831081331d0431e4021933e05340108413004615d426b8941051a2a6c0ae8ad30b1a0dbc3bd8cdd174a0e4c3448691013a026442a884b10a61f3419f44138042281430689911cc60a343b9858d0aea135c0ae836f19ba44545d283930d121a3434886fd0e12026442a841310a519163b987fd100e1eba306c14d1235157e2bf8e36896f373c187444d8536431a123c8571ad904361ad81b104522042010c021134502b66a8876a8043267c010814d140a246c14689071cc61dcc2ba84e312a6265c19380ad028a25e438688fb021a04e47ba8968815b08a41c0816506b6200c11a82c70abe2fcc14d8969014a091432c8f191202237436786d30d22183412340a5814a02b472a8ede864f127c2468247932a3d3c4cc42458afe094c227844d096e1fea11ac16507023d8a0d4c139131d00864d1814d004619144d2899f071606945cd910d05aa008c2ba88450e1206a41938289170e09041238235048a2dc45da8b79166e02040108efe864f28cc4978a3d06de1f2a0d4c2d503a60cb40d88b8f16e206a440c8849064d19160a6864491df0e2c0d284d8908f1bdc4224645871606945cd835b09c6340227fcb9f13650536502858d14fe14f427f857509ae05344fb89b702ba0dbc3bd88ef12c63aec28488550ffa213443c839307223a446eb833f0512020c3228847044d23be3bd80d1033227846aa91c511de275a0a6c991029a267a477c8ef121505361b780e10aea1044144814d1772254a0a6c36f0ee615d467d8ce1029a249409982da977314f406881991aaa265c2858998973f28440688199152635542858a9095833ebc5604a7f89fe28144d1899f0ee603844ce8c39115222ac42587ff1a0e36244c8865f0fba05746ab47af9a2224147aa87ae905f15d438690831e7913fe4d1882f004646b453f81390e1a340c72784ff0a56215c48589a50ee633ec3d5899f142a1a448808a191c72280253fc82f140a15d453f890722f2267c144809712f246044b44a7fa35a254a502c023134920be011882e8ba70a7c1148165019e0e040c78c4304f60d3c14081530ba617f4636482f905e22e64d2888b933a216e7e689a2905f254c42286f70716033c1c0818f02a6) (ReplayFast.packedGroup 6 0xe2c060c71d20de14f42038e450eca1d9c8cf832d1c221e0458b8d50816b0dbc5c8828d19ba2df4348868d04c6097412c8b4716e62ddc04280450182466c0e440959346005c1e680210196025405980f5026215f46bb91c1134a1dcc4c8836f016a1bdc829809d132d04c60598095134a26441b7905f10ae1f8c1c940f58196246a059c745070e15748aa87251d3e1ac466c8d58812b268c4cd84eb0166025205ac57d0a7a3a0c53088ed0ece1cec3e840b3a38215f473084790166246c2bd838b070202d437b8e1b120620144cb809d10ce3d9c0b640b58afa35dc8e0853d19862ffc78f8e831d46323c6218a611d561d9c19882a716ea1b8a059c57d1aee47040b287250e6e330c291813f027a3c9a04ac4eb1336025448d899f1cc6265c2cb816518961dcc2bd838b051a25e44ca832701ea1bdc3898e1b11f6134c47c890106360c742f588dd12d2073430d8161026204d4059899901ba0f6463840b39a22222434883cf1d8a117474b86cf016a02cc207873f0cb9058614d8b591d46087a07ac59702ca13742be88fd090e312c1c0853d19863c7c0088125188631d4218846d07ba227411490a50bee3ad414d8e110ed5025648d8725198604fc09e81650702267c7318edd1dbe265c72a82290832029404a40d5894a10541c080dd14ba11c204cc09d05b9005e0108161002e02644ce899b09ea04bc2314099802e0584010841080870b644284017a2ba268c065802102c2266c4ce838b034a063c48d8fb901ba02c406a8e55002e09044bc899909163c8445488ab116a22248998ec51a0e1fc434986951c36362438586ff0c7a02642db809d0fd6392c3e980f5050e010a120c5390e4a0902166c1651e4d09061c08fb901aa036444c8da882c3032c010838b09d609044cd8161067634641d7871d0a72250c1668a9d068a2ad219dc38b0676266a20dc4f50e3a16143338671235d0cee0b08ace84b7106c537424189d6032c1e6824104b614e44a1833b02ba43b45698ab5068a1bdc8e68f95025e14bc6678aa8868b15bc6a084f1025e2aa45038d30867713ac1e6824115390b3604e8c3711c1096e27583cd159e0906065825b071606942b787450a7246f423b899f1236136c1468f5711561ffc4c8815d1a623e3c458812f063623945c98b7f06d2090414d872523122dbc3b584f7170a28e40f78b3284b7032c27691bd0716069454b834506d21f8c3a2838713d21efc7da8b7d059a096c19d43458a721c9432d84bb027e0d12276c0cb127d13ae8bf89a489a7137447e858318da457a25dc579133e24fc0ad8acc890f1d1c6a88c6d1cc910c66ce878d18da35445ca415b813a10cc39740cb82b6032c29e8d151d163fbc8d684310332444c0688179133e121c2bd8b9f06de417c48591bf133110c6010815b01963fbc0688e8b1a2a10c2243ca9b157e2acc553836f1faa46fa218caad0af2267c563850b156d032e0ad8021133610c427a812f01962674231c99106de15bc3bd917b1a6110c64cd80cb082326744c889a30ee615bc1b78bc522f646c45dd890a8197032c27a8d1900761c7429c838b0b0a033c1c0818f1886054c4118fd08197032c4ce838b019e0e040c78979134610441988969063a36fc37b87130e42386c482885f22020e5c4cf82850d46429a208c9a30a4215bc21888ab1a0e386c37b84108863167c2d0852f08f22654038918288230a9429c8463223d09162aa81571b0d056e1c582450862345474580d10332056c55a91ad08220da457e8ad30af22a74560899e88230914218815b1d16121c8d68d15033215f488980d10a7a1c946688cc30b7216ec5308eab027e1ad4061836b15a606640708a9d133e104414284d2896f1374755864a890f10c4010815b159111f638e85850f060d7c3d0443188622692231c5231b7e082c3b244319c9a10c20b0c77d0a72161438e84f51bb21e841808160886346f412283cd08c627a43a283870f7e26744cf8d270861118e392899d133e10c657989970a7212542d088ab0ffe21ec68389a30853197c3cb8c6b0fda0ebc47b441b8f0213d438e853909ba3f440928e0d1aa217dc3b244078d06303a0b0c9e90e8a3a7469987b70a7213742cb8cd30eca3f446a2833102c245ba122c245237a26921eacccf239e13c2035c58311fa14e426e83bb07aa17140358e6487ff04bc37b8eca87ab12ec1ea4245934a008412243cd8042266a122c99b019e23f429c83870e8a120c2ae86b10e4a3a7c3b284f10c65036e2b0822906be1a0c06d8ab904890f1662988e309550ece1ae8f150d06357c394855e876315fc303438f86b600c2188c58b1dc509962aa8d52841312dc188402180422682065c38b0b0d01f61ad8bf28063032c06280a1037643fa011c4b108610086018802100460e2c03e8209134a09944a9831b19c2268a03ec0210062082403e838b04cb470c33e407d804200c41048265140a008c271838b0712222c8e085e500fa13241c78ef51d860f121c7c57513460dc48bc8c25184e10a44cb42658062254a104c02100620e2c10491c30346372c2e9899c8413008c0108031134a1adc4a989a306e205642ba8773105e241c4bc82850a0a08a41ad8a8f1215076e4d2818990b6254a04cc487079e39a42318f01081e2caa018c021013200c48b48e05031245844c8815d08f906268e089968063))))) (q (q (q (ReplayFast.packedGroup 6 0x267c08a817f8332246a08ac9a30716067c09880930a6a15ec08a899102ba1ddc898905f190e212c474887111b6254c239817f06da11ac7a08999050a0cfc22a845b044602ac0f481f387aa26520f4c6091dd60c2c36641158af612fc09884dd0e9e0e2c4f4836905fa07cc304833321fa301c60484851df204546618c9d03d10bf666783d5025e25ec4aa815905f907ce4d489570b2625fa08ac95b130626b41b68db28127045404981f31345093e29a81c883e707cc4cf857b02b6265a0f9c9a3133e04c429a8fff18961a6c23c828d132a26644d281618c121a446e28ea481270e2c08a80e1033e04c43a78093049e067a08ac115123504d63638c1c822b1a6c2be85350f8614ec2598115021e04d4186857d0a6a058209ac1310e9e15f40f9857d0a6a164426e8229220a04d462e87390b861e2c7c443018afa14d4242875a85fb04c4381831f0af605c4727880710ae23a44828d9085f71cac17cc3671a590b8e1c38020859b0e1c3538fcb1f56120a122ce550599024e0b2857d09ba16443c491e9048a15942818093070a0be417d8cc285bf1cb488742db86b608d2131ccff133d096e33d835b0452200c1509051049a0bf4661424f870205942be853509ba16443c482450aca087c20c8e551dbe04f412742599a2244c2127c2c70259091661a8244848f11fc2068fa91dfa10ba122c38304522212120ca610c5d087e09f83c283cb037435484b11f89072604e84990af235b442b885d0ffe07220edc57b02b20dc467d87730dee330c0978cd68393219c757816c82ff0db482f902a814712fc2be84dd082a07a406681670146311c657416186b6159a0afcce30f86067a0a6cc870622141c68241359f8639041274131802e268205ec6a7239502b60ae857b0eee3d6419f8bdb0f2d010e1c3908080431e1c7dd40178042005c02180bd0159047e7068bb6817b0e2c6f2899a815b010c1e6857d09ba14f42c88017071602b408f80bd19e241bc38e84f51a3204c47ad851d033e12cc08a8f1f00760cc43e1814c817b267c09a89a3017a1bdc67d89a4817b15ec0ac8cc3025e02f209ac57d0a7a0e2c3a289e918e623b47ad87b7033e1f0c09a40bd82e226941b88645120d02b602183cd0afa137429e8591002e0e2c0568cf120de1c7427a8d191eb602f428e819f1e3e00ec09883310f8612cc08a814d824e3c241e48ea9087616e43c18c6f0712289c4cf8bf5186230a2056c99f023e0f34021857d0a7a005c1c58fdf0d363d6c0cf87c3015a288c3a289e911da1edc09acd271d0502b651084b3098a12fc056411f879a010c00b80bd8e4a330c09f8bff0afa14f41c58fdf0d363d6c0cf87c3021e0454722830d1e121d9c1808254815b285450c82e3142d010e00b8043015a0f3468c84f50a721c746de85850cce0e2c0d1811f02623f4c3388d9b15061e0c2f48389144e02f44bc411f871641ac6fc91a8817b2e745b682df171502b600b8043004202b44cd899d026213d438e8539025e16141c581a31fa23f4c08f8953017a26944cf89910ade23ac1b8897922020d7c09a8b8905b62e6209ac159189e0702098c4f50e3a161429c87451b6e3b543be89ed11da1d943d0864719da04c46f185c482630d0c69940bd8ade20fc69840ad933a04c44cd80ad12a626944cf837102b215bc68e877111d637cc27a813f0a7234642c2871f06ce32b46d18f091d5619b44c88969017a30ec6a882890c323e341ca40ad92a626942b78df3065a13d409f85391a32161438f89911db60ce43368eab1d5202b2098c7450efa266c27a8cd5060235ba065c3671c1a32b2059c6f714b1010e0108017008602cc065899b12a60e2c45c85390e8a0794779814d0d31032e4cd853912a605644ce856f133e04d43a289e91236144c7ab84a111620a341b588af06361efc46e86870da218143b58161077902ce00b80210166032c44589528197057c4cd817f019604c4569417f81962b3a0afca1b0196288a0a6c5390e4218743b240f589823c12035c2290fcd010e1e68017008601ac06586a703c9032e3a285390e4a1d946de861d1a8e3482060c3491f3e0d3a021c017008601ae0ed899c8087268c0598017079a26744a9814d02b215bc035898913660db40af883f1a620b9c021406b802e0f340598021133a254c0a680f50e2627a42ca80c1019601ac4cb40f5879a02cc0108017133a254c07a814d9346267c0a681618e8a349c777414d8ade1d1429c8f911dde1acc4cc84890b4222ac3ff887b1a0e091421489970b2a14e42c1896b09a502ce4ce80170166076a09ac9a302633f344d240b3802e26741e6802112a602cc39289a3133e03d606084f1132e032e76c8990818326444ca836d178a259a059c9a3133e1d143928eef0d661a1c060899912d202cc2448541051223f4367865f132d030619685390e8a1c943b58eef0d5a41a476840b3a0d2349477740959c4205fc3ff850114f9005e010838b0196005c04a906f0b02266c38e84f51a3200ec05991c11aee39147418c8f1e121d9c58b80c11c2232dc75182b3083602bc10e826b049d02ce23e84f51a3200ec1d7812f01661c7483784790b0214f42cb80f50a3a0c6c0988e450eca1cec09a89a5029a0dbc0e0414d933e2a447468246826b250c0a681c082631c7447e825a818313d468c803b018103d627a8d190076) (q (ReplayFast.packedGroup 6 0x43f47b583111ada216443f8d6313290c464c489f9174226ca04cc5350afa00542d384790f4a0e2c6f291c919fe04c418890fd1332246c4cb872b01310c4600a838b1bca38041c5801522d237948e48311064f24f4122894286230054188872b20a90c461c5801522d214d42be8de5239233fc6bb830d06210c767518cba8623005c1c58333167a027455a824515210c3629a857d1f8602bc65b888283e317c434b4027804e07c20a8c55b02a10c2e391862485fb171c51f42dd873a2b9a156ce150261041e08386da81f30b6407c425b93ce04c212cc51b1d59079e0f38864848b362c098423d8036397a10fc42d146907a68e085e483cb007438741e38b9644b20e0c0372331060645d8130802f1d3c00b41218ee615ec09883711ca6242c68387970382163c0ac873d188a141c43c8425120e2444407818101ca1ffc0b8801f00fe04842a28d8d0885076e1948bd4838315ec8bc41518aa2119a07cc1e30b69028e1b98508812717b451440918afa14d412a824d011a1692047c08f0261005600a8fde811f1d3c1c5833321fa2e3203ac08f0b49014e1b881310e7a423c0e08391025e216422f8cc2802b268c00a80531322024c098405381222692018c80306b608a416380310501005603a8091002a014c4d281db12a5014e0cc8053134a028c48d81310e9e0e040f285191332265c1538481013a339c84f82dc8147246c3b981310e7a342c1b581e510060d6c4cc89970902027460682f505b9014e1c0825a802b0244098801501f2014c0f489db13fd014e0a881310146014c38182fd2072076c6c5895482a306640a8821f06de264210fc1310e7a15ec10f8cfd20be1c0c4bd4151826226e455a898f125a0274381905281f303e44d1405380a6263a07cc0f90716379403a40f9826243f42be80f91e3e024400a8199047a04bc09882450e060ab41b58bff04b20efc03a81510a6a3f4c0b2859109ba19ac3c58c6d0d46180418842ad82620e4410f88550ffe34440b68e53156a027449d42598afa08f407c8bff002a319c2de85b902623c7c0a8898b012201d43a7874d18ea0f741c081e4848b15f407c8535002a066411e8cb70b4a04bc03a8e4f10ae0e5c12284c302621d3c1c5833316763044078891a848b04c411e812f1c9e23a40488f6b132a14cc3ab40f9847a04bc0cc8131002a024437b8245063e12bc30f80f9123109160988091047a1d3c8598ef7002a01d4098812f0dee393c47487550c0a215c1cb8285043e0dac2778cb702ca15f429a85910e9e0e2c1998f6b0eae14cc4ca84ad083e34e475585e70dc609142618402848b262c0cc857d0a6a24240398fbd1cd6310a10fc90b10ae087a11ec165033200542be81310e9e024466190f90dee1e2c37890fd047a0dac335423d872204c42bd885510ae34443ff8d071ca61e5455a854b1f1e24b20f4c31f1319028e098831f095e014e0ed8950802b04c43a7838b02fe01d41c58015033e014c1dd8c9080a70e2c00a819f048a01d4098874f014602440f4812f00a60ab20f4c13121fa1d3c1c5824501223dfc00a819f00ea330c37b830b11e6217c8eb8258802b0054667812f09e205941228075097a0244098874f186a07a4029c36b00a500560b2838b00ea14d4098874f0afa028c25e80910b22137461a830d002907a627786ef069a0d4c11e914e80a704c487e8f7f03822b4a00ac13121fa1d3c61a824501223dfc0b285350afa16448278cc3078604b41e086f71dee42cc37681e91caa005463a8053032a0dac6c1830b8eae14cc4e74245871601d4051824507760c2c648819e8617059403a84bd02621d3c1c580a3048a13c43778c35070219aa051c4a70ac60594051819e848b04c43a78c350a6a01d425e857d0122164426e830b02ca0914186c3810cd60c343c58f1f221e1a8c0a8835106230a848524245861604c43a78c350a6a15f42c8904f19860f0c09683c11dee42cc0f48244861704c487e807501221d3c1c5819f061604bc188836b05590c462bd813107220bf442a88570e0634443ff8e5302e2056450742ad855a30d425e857d0a6a164426e830d1e3e443c0b381250cd61e2c1a886a321490c362be853509de1bbc335856108ca3f0c224430b8716067c09890fd00ea02443a78cc30dee0bf41b58259897a330c3778c3504b219aa17ec1310722215442c8c871a2221fc7298e951e0e259212cc57d0ac202ac303421f8722394c25741e982d2106469c41cd94222a4c7668a908123024403a838b059a3792048c13100ea27a429a8cff0afa1d3c1c58de5012205fe1b4833321fa30320b0c37102620c7c8928c3f212204bc42c8501198621fc3fc414d826215f429a8db8822b0c7c49b409384b241b203ac99f00ea024c4d18131022a44c4688906d134904562bd81310d3611e429a89b903b613fc48e828d02b626ac6258fff135205844d64075933e268c04981150af6056c0a68997051a04c41c580e1033e14d43a782df043e264482f83d510ae23a443888db1ada0c6c4ca8c81064e0a6c30481b10da23bac03a8687027a18bc76e81cd0b4505362bd815b051a05fc0a689aa82ff04c482f885721fa35b20a6c13112f60c7c3818ac310ae2164727887f025e1d5466790b6822b05fc4d1838b033e04542bd81e902ba1ddc8988953132e053423584a3133107a60498990822b) (ReplayFast.packedGroup 6 0x1f42c090e301ed05364a1814b80fa04f42c0814b21c6267a0a5c0b502f201f41c591e10132267c25884bd00a504f609e80cb071602d40bc8389207a045209ec09914d903de04c893681ab3d6c0a540cb80fa032c1ae8783134a1fcc6968729070634943dd40cb813229b403e85810ce63e442de80ca816b035405a895281a3020c4cf40b581a201f42c080b50279034609e80d10132053407b89790262056c191807d002e0e2c4c8894713322efc4be899682b704c439e82451ac626b443f888c81ef03dc4cf414da35a04f648d813d01ee267c146825b132104f68ae807c824302644bc40f780fa03dc702899481ef03dc00a899b0aea01f4098812102ba1dec836836f04b6242c14287ff109a3a4419f8097044619e4659412180fa381c090807d1c0a00544cd8575026214b4041891d1356435404e8493027a12c44d683cf081a0fa462c887d1102221c4448873112e217c7348751197104f661583c71689048607b807d002a0d9c68740f780fa381c00a899b0aea135c098858d013203dc0ae877b20da246448587ff10f23e3c748840b1302025c1d840f78132020c4bd40d5827a01f42c080d50a76005c07b87f5024202644a8863906ce307209eca23024301f406a8d2f134903de06a807d099246e428a8e0301aa01f47038a2281ab269406a807d002e04842c0838b033e3d6c3fa80f6824301f43be8099070e1eec4bc90e705f1045620e807c81ef18e45d840d580fa1df41c58deb234d032e61d9158810745a403ec08300fa04844d1407d9346020c00a8131133636341b7895300fa46b44c8407d8262020c00a899b055a36341c6836f1236320487e80cb00fa267a065c083026200544cd87011c3623e46888e811202237448187ef0e7a1dcc296857b1c26398c75286090d7e265c4cc89950afe03da03ec991054e01f2041c083134500c614f80308107045406a80cb026214b40ac870119de04cc09b858f0aea135c4c8877706da020a08ac13101aa032c1c58beb134a3cc409887010aea02644bc899f022a25a4152813d0f26240c4028474827b19646f040838f4e153482988f90106321c4258f07067e053c32190e8822b0a2409e40d5934a032c09880d51236254c38083870332033c64181150322267c262814b932a19544cb41158332034438085af1eba3e646b285150aa61edc3438999132e1a944ca40d593460354070813107162faa06ac9a3019626944a980d5022904f61918dc10951045608a8575133e0a340ad89970afe04c42ba81150e0214b400b899f132205743bb87a720a623ec48180970a32226c14d84e718020ebc09e844f0bbe0b8a09ec40b082a15342c58998822b04c43808575002a37ac1eb85530ee214546bb879519fe240c402889b096a05747c7899681ab02645048978819700544cd409982620c7c00a8017133614b42ba81390e0e210c17581a705860b540a28098816b066486f409985aa377c16b405394ca010e7668a66802b014c0658043002a422c097872b0262026405a831b064626440ae877b20da0dbc48587ff109a05c419e8579058608944b640c79322246c146825a816b09144c84099802a010c84583670d06026425f80ab15750266065833b00a6031c00a80430e560d9c05a837102b204c42be85351a6e0e2c0cf8c8b087a368c3b8873d188a052c16f908b025e13745cb84130d8e026205ac38b033e255405a8914818f0054021872b09e2014c065833b211604f409f80170cae031c39583670d06368c3bf831b2012089428c40c78f5204c4122831101aa14cc304828d18f2225476e836b135a12941ed405380860054845813f0e5615f476d85351a6e0cc4784814d0cb204c4065873d06760ebc00b838b00a60c6c4a98519132e0dc42bc8247133216a40cf80c70a1a06c47764053829a032c02989528197005402182fb134902662c88367019617dc60e4043822a010c1c5857d1eb5010e09890fd02be15f402180991312045441d8919049e26020afc1150afa0e2c7ad833b0afa045441d8043026215f429a831f132e072448d414da2ba005208ac979022a05340b08952829b045409880430132005429a857d002e0cec4d2877d0fea321474186f70ce605344ab8c8913510536098831f002e0e2c3048332822b25e4021809902620c7c08a80d10332322c23c814d133e057c4e189c50af246b44d4815d057d057e0cc8c8b08f2034429a857d0eb62434446906d235a26b20a6c0150a6a066467189a4822b010c04c80150a6a15f426e81150efa338c2d38c85099e3a0c38b86ab0f6e1eec28f8d7b030a062c46a411580860cec098831f002a0c9c098831f0a6a15f40a681c91385010e625813121fa0e2c29a8015022a057c021830112a2014c4c74301871614d400a815f06720c044e8805312ad0c0600a830100a60914743895486030e2c29a801502be0d0c4b2830110ee278a180c01502620c0442c90f31d0e26e21a1c09912be05844fc4339922a05844964115808604c432b8115002e005404c857d0262010c32b8338864f4574193433b8132267a19cc38b124e247c30480d5125a1fd4199c3331825035639e8d6311ce21fc688888d20da248c06a891c8087312c021414d893e0532188c9a9048a2742021c0e10716010c0cf80150a6a37f2021c0990662005402183108663464400a43118262))) (q (ReplayFast.packedGroup 6 0xb8469882d91d2901d626e8074810702b44d280a30106031c4d1899b02b204ec4bc40c79346475448d813d13220d5c0ac80c7132e036c397899e818f2bfc8e089990262267a041c9790146056406380831335036e2be80e1056e35dc5f9831d061a2cbc0768b40818f04ec0634083986a268c09e89a11322036c041414b86ae2e6a09ecebb226104ee3868d951bad04c60c686911e262f04287888f121e3a5a03ec07d17c1048623f82be822b443c20b40f7812e3132071c3a31735036e1ab90e481a329c471240ad815a03444ce40d5802a2a82068c0a306ca0a7406489528197059c65f40c986f6066c1d440ad815a2672063cd9913f502f624c843302e902b6051829d12a6066c1bd80ad1a1a0eac4cd8145065e26944d1897906361c3409c8e1b16d22d6447f876110822d9c17681ed12d102b64d089a5134602b44cd852d1e7a25e2056c19b1fbd020e3818082814700544c94099837e2cba047cf031335020e2bd8d8080fb07545e8406d9db2267a029c26518a9005e59180e31691005600a81310716014c0d1807d002d014e00b8099030222a4688813100da15bc47a829f019e26448ae82290702020a00bc01507160694036808f018e005c0298130811f028c047813100da15bc47a89908147023c098806d002a27bc4d8815d17421dec836836f048a096c4c3890b06460a143ff884d1a0e25bc19f81b1044602b44f983671ef1023e09880150716028c0d1808f0276254a047c099030222d442f8131002a0e2c05181a300da005c48d818906be023c05e81d306460a1c870833716f60dc4150895e817b267c4b486791bc1023e00a838b0346023a051c13100da005400b838b22ba08a40c78381013206044548d1100a606940c3829f01070a043438e811345014e26c805280db04c400a838b017a01b40d1807d88c2254a036c08300fa026405e829f030222bc46e88ab0ffe15bc4d280a30efa0e1c0678c4313223a44065809701920d9c0d8897d089a09544cb822d0456196433f84951af601b43df868704d63dc436640c9830222ac3ff89792102450a05ec0150716069404180990ade028c098891b019622c43e5829b21fa0d9c7c540a3817a254c03e80830d6e269404c80a306d6032406784830d621ab43598da70132060445587ff0262268c4c88ed91c322ebc71389970dee266c0978583109d032e0c088b510be005c28c8397051225a2064c08300fa02640518181116a217c1b5856f002e00541c581a501920a6c34f88b11235032648b8519072d01f604189a500fa03240988015071645740d1846106be1e2404787f30132246c250859d12d23e4434740c9a2ba254a03ec0bd00f9020e04180c9013205e400a838b0262068c09d83e68193020c05e80c91ba2267a064c0830192060445587ff0ade02f41af815913f219e411482a11529032604180bd002a27d46e889ee817b04c400a838b02f2068c11940838106254c4d28e01133d020e03e89a50106032404c899f12a60ae409888bb11561ffc454884b05aa268c4c880bd02ba1ddc70c8baf1c4e3d6411183410df219da064c0830132254c0988531002a0e2c0d2865b1346246c4c88e571c322ebc4cd8997016b1bdc09f85830f81028e09888bb1156341c3ff88a9109626444d18baf0629026600a899c810704c400b838b02fd01f600a838b12a603244d24053871643f475f401580fa04841b3808300a604c405a809919be00544cd83710aea14b44c889690146468c12281b118c60b0c18d8208810702d400a813100fa266c02985810f060e2c0bc835f2322020c3d040998262014c00a838b016a01f42c0899b02f204841b389a50efa34b43d180838dee0352029c015026202d403e80531336020c1b880d10aea14b404c80cb1366262405191a3048a0d9c63182c306360c8c10481b112e1032e39e838b0b02132415c86790dca1ba43438605101a239c3ac87530dee41543ce84010efe18843274083933e02d403e838b02f2469c4d240539236032c0298083016a04c4146825b06e2337c3d4817907160e24519829b17f5020e041807d019602d40988053002a266c2ba835f0f060dc4296873d051a337c0c180db133203dc0868de1012e19644cb84991dd21b4c30286090956265207bc01500fa02d4098818319be005c4cd873d02b214b42ba80db06be1e0c14683710b0228e404e8499086a02c407b8edb0cb23ba436986050c1212ac51b40f794721adc37b87290caa0f1451b40db8b021a0c55e86f701b6129420a83b3088e1a1c1d7880d1a79036e6f08a3a810701f406580b50262014c00b80150e7a05641468cdf03060dc42c0809914ce28c4114829b0106299404e8499086a02c406d86591dd21b3c36986870c12314c53140db86be093453c825103663e6a041c22906be160434180db14f21fa2029c0b501960dc43d4817900fa02641c5899f23c212c425e805301060e2408a40cb80fa160409e877d0196026434089368197032c09880f70d6e005c00a899b0aea0a3409e814b029a02d403e877d0b02056c43a87f502be3e0c04e83671ffa2a920afc159152202743598ba506d61eea0adc28d02b205e40e6836d1f06419404e8aaa829b02d40ac8179013229943da8ba6829702d40bc807d071604f48f0877d01ee032c0ac8099094a1e8c0bc87b5222d03de0a5814d133e) (q (ReplayFast.packedGroup 6 0x9c45a681d9992a3c320e6cbf3034630740f08c1f0b8e17bc37486b7165e0a9c0e680e1220e13046478c17227e0baa0e6c6b70346307437485ef17e607841538b2f008200540e68b4101da0a6441b87c5081107365f98c1d03c2307c2e385ef0dd21adc0e683df0c2608e445282d317cd07365f98c1d03c2307c2e385ef039a2d340ec8239084209620e6c1e104ca073207cc039225e0bfc5b18c0d180a26bc07c8324854f2cbc60f85c717e600545e8801b047a234440e825501ce22945a686131a2e44fa0d1cbf3183e00540d182a7165e0be42f986d9229a306c60b8427048e2d3408086d9183617cc8a68c1705f600bc85c42fb983e2f4412a822507be406a17ccbf30d6e00543728c2107f6455c5a68047203600bc12a42a78d6e01041438c210db2306c0798299106e20cc40b87d708a22c745e882a707be09740308b41000608e48228be683472fcc0ea81df03ba02645e88b2f181a0c1401785dd09f62d8c61181a314ea453431a82ed982e0ff427284f71335068e5858b0707f618d40d18bfd232a17da175c01d113d0b8664a88608527010414942d9853e0a748c342d78bba326a169c63f104d005e00b8b38857308040ff82b8855b1c4c669428d855a0a3215fc5971cb50ae682583a6855b03cc0768b3e854f17cc2ee8634854b0d1c37982d2809f037c0278c9e85270064030428d961e03c459940e585122c3c0728b108513039c0768b34809f013c06f4287992a3d1a0c0c181165a07d4604418183f207dc59440778bf21d8c0c0404b809600ac085807680030a1c46488cd192e205c4638b8117ba000481042878ba2451a142c0f311a10996210843f07c6305a130c5c7084208f440d881d10d61f3c5ec8663182e1b1421f8c1a84bb0f7c64687d7043e050c60b83ef1835096e2f68b2f084211042228c1b182e44fc35f85c91c5a2f620f7c3fb1c6106be8248b2e81d300fc07480be8333006c2e8842104be081c5a68cc7105a20c440b8c8d0f9e2c740d791450baa07bc16a8c1b0f1e303421f8c1707720ed438683df21d6308a080c101173506160728ece8207307c60e84210206171c5f986c7084206145f081e10bde093c0cc41858096080481d4103983e30745f98c2102062f840f082fd030a2322081c10b005e012c1008072808f011c081410787f6041a12ccbe7049f18fc7a88826848f1b24075886d052632642d8423783aa17448a288c9119a325c40b902100022e02014cbd10052307c5f985d104662f840ea8b811026207464b84510f9e451c610823717ce41140029026846f09c48148b4c8467012c1068232807b451c7a382fd0b9e17345f08c1d182e308c2fc8203007a0fbc5af90ad0e4a0f2a0cfc43f182e173c21091471192233464b8451191a3d1c5ec8be1183a08e45f388690e4e2d320c2cc971955060e1f78c8e820f1b640cf403784862f4411b8be70b322cbc01b8c1b023a2c744098451030a090c5e88b1d1026114464b823717ce041c6108c5f0305091636588388357172c2f78bcf117e230464b8815038e00040d54223a05e000c0d541f1965e305c89f801d0b922d84462902c834f074c0158b071616042c11c8be7034e30740f08be1009601de8ca807707f2436a0d3c63f02160fec11984d5099a406c02586b70db2114c5a68be1184221a445381f082c32fcc60f810b201a305c2e7823917ce05841ef83fb044630745a686c710d2405c416845117c2230c419804b205a0a447608c2104ea1f820b0c10b183e13542668453034e2d3488486b7042a08cc36c804b02c108ce015810b154508962138b828447307c60e85c717e61b1c07f823917ce18fc0f38be104ee3084371902d0bda134445f84531145079e2f78613114a209a0ecc0ff1fce13520e6c4d50d6e20ac0ccc23917cd04765e88b2f160e2c2c0e9811d03b207bc36f8be1181a134426a825f0bf20fdc12c83d30a4a1d7c7178ff904c2097475e418590d22d3201bcbd1165e2c2c23c81cd182e00dc0c281d3023a07640f791970bb60fcc1f68be1181a42142fc825919621d7c1508630830b1744597801b163a206c40e87d90f9e22940cc81850bb630741f286c503ce184c5f085ed039106165978eb707be018401f80410309066624b84a1046e066433141cd97a2174459783e1084e07945c1886b03b2233c5f091450393098461041bf84e23082081c10300ed069e01780471fca085403b41a382262e6a0cfc5f3042a387a0ccc63f17cd063e60d8c1f0dd2109c0c741918bc23ada0c7d197182d06363428e290f79062e0878b9a82eb025c60f8255085a05d20c4c42b085a306c1f88c16830b2d340c1c25f17c106063af805482ff09c45a64175991e305a0b8c861165d05866108be10c762d720afc1131835056e01590b8829b2b7c571849115d902660f081d503be307404c8bd0827700542bc857b15b102f62bd865f013a02f2098c9bd0e0226fa06dc14108ca42fa068c1df1779031e09c8b690e1a27ac4fd40ad86ae3f82041cc0d1f6e305203ac99d015a020c051836500ea25e4047851d214613d468c871d065e34cc45e8f7280eb01d44d0897906ca023c8ea869b01a2246c4d28f6b01b6265c2bc80c71321036e25289911d72266203ac3650f0646444bc85810b22023c29a91d500ea2d044cb809d1235031e738890d10fe242c3ff81591c7e) (ReplayFast.packedGroup 6 0x2f9c00a8c1f000209440248277169a21a4228883305220a5407580e718362cbc36c802a809309445f986e30dca01241198c0d074e2cbc13981f500ba2d32022c027049900a60f581ed0089009e14e8005800200140e9802703fa080c1008b2f00ba2d3413b80150dc62a82013c005183e2f9c31f801500022f44129824d040e081415982b1183a2cbc56d8261006d00165f38015183e0004013802917e609440028277169a21a4228883305220a5407380eb165e306c083802b8206069a002c027005200541288bf317ce307c0008c21005630340248adb230e0384055829515ae20dc41987d708a240bc4348003000a2d3407f80fb18362cbc247805e809330841288bf3183e2c2c58386e30dca17e42ee804b165e2a3403b819f1fba3aca015c01517e600040158a4903ee07d4022c1af183900ae610803517e6307c00086e30dca08cc59781f5033e20ac0c58feb169900a615080d4804f093414f9186803306045f88be903f62c8a000c02703a6307c5f080150002024c5f9801900522d040158c1d0d8e07645a6804500ca0392015cbf31682074c0158b4d008a084c1364045983e2fcc5a0801517a235cc1388815184220d435e8290805700540e991f080532fcc5f08c1f03a600a460e86c7008a2d3411c8c1d17c2074c5e8821d01f600ac0d583df1d4d011600a81d8805302345f98c1f03a6011435e86c91842306c1388b4d04722fcc0e08c17002a2f444638815106a2e6c147810f01ce2cbc4108028808b2fcc0e98045169a0264597821704d900660498bf3002a307c01381d317ce18fc00c8b41010237ec5fb8f8708a22f440768833165e0a4410a81348033024c5f38bf3002a2f8460f802703a6012460e85ef0b8e1b1c00c81d9049e2cbc7d08b4c8093024c1268be117e6000400a8c1f004e074c10a8213165e0e9c02e8049169a09e4610400197c2307c01381d3000230742f7809317e61b1c00a81c281cb06145a68015165e0a1c0df4019983e2fcc363801505c1000600a8c1f004e074c078862d01262fcc00086bd184203945a0825504a208541388b2f169a0a2400c828f106a1f7c5e4842102e9039660f809317e600043648c1b0d7a308401380f10c5a18a40e980e5042a2cbc11c805d169a03fc79f405d97e6005460f8be70c7e05c2000c09317e6009c00a8be103a600045a08255042a2cbc02080ed00320a6441b87d700b903c600a802703a6024c5f980f11682095410a8b2f01da03e441b828e81f300540498bf317c2307c0788b41004e074c12a8215165e012461085f30082084c128825d18fe1b645cd8119034903c60498bf3002a2f8460f802703a6000435b86bd0d92308460d85f30382305c2e780e5042a084c5978c7f008200741ef818f003a039c7218b6081cb070460b8bf3002a009c0e98bd1118e205441a828f173603840d2400197c2000410a8b2f00822fcc00a81d319260a42000cc1f17c22fcc0228b4d03a62f441268099165e2bbc21082711842000411b81c11835026600a8049037d011600a81d3008a02645e88215165e039c6498296813300542e88291106e20d440b87c5116e404446381c5165e305c2d884211709024e14d802680cb0844136401781ca005a026cca11e8d011e2d98ca4804f0b6460f8be117e601340138c1d0d8e078403280f9005e02645a0825101e206145a68271008e30841ef8189012503c65f981e11682307c3638c1b01e23b3c49a8101169902665f98c1d03c2013460f86c700ca03e452b85c702c208e460d8be7013218fc1ef81e681f32fcc0f08c1f0d8e00545e8825503560a441ef883720361f147868b4c80cb2fcc0f08c1f0d8e00542f78b2f00ca012461080f9168209440768ecf02fd03e60f08041183e1b1c2e385ef006a08e407c8be70f3e308c31f882714b636147244065965e307c2e38bf30d8e00545e882a700360a1460d402785b22f840268bf3183e01945978027133e1b2435e8c1b020e3082013c065165e307c5f9804d004e2f4412a81a318360fec08581c108b2305c210802883471b2452b809907be0fd41128c1681331b24526901b091e091c5a64065809a2fcc0138c1f002a02640328c1b0092308416b83df07de305c0d18b4101da0a4c3ed821e8347019460d8015004e012461082d707de305c00e85cf07be010411c8be70c7e05c40c7cb4d08d203fc2688421076a4094431417181ce4052032c027002a1b2407982870532308441b82d70fae0f7c0324099983e2fcc013801517a2093458e8813102a325c41a8f47184209c48188b4c80931af4143402783aa077c0ee809917a22cbc60682d50bba13ec86882f118462d8c60286eb02e21d3c02483df07ea009c60b417196c6308c31b83f505d901365f98c1f0d6e068c3a7804d183a1ba437185ef0b8e07848b58611169a22fc64b845102e20964138816117ce426c5a0404d97e6307c00a86270092013459782f90db2306c0c78b4104a210ac123817e831f306c5f98c1f20362d341238421031d013631380490d6e0a1c61086d9183603cc14c8837106a205c3e28c8d116e2c740f28bd1182e323c21085b1206901265858b0703aa077c0ee8bd1165e303401787630ebe01e4024804c83471adc5f981a3183a1ba437185ef03c2073412c8161168209441388f1716990586081816084b32fcc0f08015049a)))) (q (q (ReplayFast.packedGroup 6 0x1f5c3f28035011a307201ac03f0002175c36e8c1b08ae011c05f83df07c201fc60b8b41088a3ada013c0e7007e1adc00a80010dae1b5460d80931839006e00e86b717e62cbc00a800103a6006c0138c21006a03b40798b411836345c36e8c17047e092460e85c917ce01245e840358006006c00e86b7165e010403b8c1c804f006c13b80028037074c00e86b717e6000c597801500022d340738027183a00d461086e703e210f414b8837102e1f5c01b8bd10036078c5b08b4107be064201bc43d03fe323c1d683a7098e0dec0d04035969a2fcc073804b004f074c00086d5007a308200ecbf300062cbc00e8c1d03f200d4013827718421b044b8402797e62cbc00e8c1d03f2000c00a8b4d01ce009c04c8c20804f2fcc073803f03f200542fe826b04ea2f9c042802717e600540008249006e2d04229804c806b2fcc597801d183a000c030827718421b0401a8c1b01e601da01ac0010006018413b8c2117e62cbc00e8c1d03f2034c07080ed1682022412d8d1700ba02bc7638035163214dc047822081a72fcc13b8c210d8201de5f981f9002a09cc14b83a7106e07fc40b807680c32cbc00e8c1d169a01846108bf301ce07e400a80998d820a5c41b8817000200ac046c23b00ef08f45e8406197e62cbc5a680e7003a012c001404d8ae232a2025cbf3183a07e400a82b9004f2f44665823c803b2fcc0018b2f16162c1c00085f90bae00740e981f50c6201dc606401d800617e45f98b2f004e007460d80f300960144020c0410005012e5f98c2118361b0c00085d70bf22d3422b803d14a23144319401d8bf200745a680510083082c13983a6803b009c61080010bae17e45f9801501ce00f400e8632807b082c1d3826700572fcc00a901f17cd009e000802b004d000e00182ab00061adc5f08b2f002a2fcc0ef803d050e308201ecbe1165e000c5f9803d183a17bc0ef8041002a000436b8c1b01e6018201ec1df002a000436a86dd1842013460d4003853a000c5f08b2f002a2fcc0ef803d009630842f8804d18362fcc0ef8041002a000403080e101da2d04220809880972f84001803d165e2fcc0ef8041002a012c60e85ef011a306c07986cb01270f9414c9019008d02360ef8041002a000403080e101da40cc5a04061903e071a025cbf303be010400a8001011a1dbc60d83df01e6390c023c001028601845a0801b04922f4201ecb2f17e6077c00a8b4d01ce011c60e803d1842207c7a3404797e62cbc07381df002a207c786403d8002191c5a68bf3165e175c801876f0be600f4023864718ae0f4c238804b1ae100f607381df002a0076721801c80070a8c00181d3165e2f84020801500022fcc0498c1b01e60134610803d183a087436583e504920a645a08e23106d0136079804c807b00042f9864704f200f41d486b501a603740d040938002000c0e98be1165e024c60e821d04922fcc5a080ed002a207c430409397e600040468c211e8e325c419801517e6024c0e98001013211045a080ed051d026626880dd1a3d024e0e980e1051d023632384690be6011e01e86b480070a8c00a8be103a62d345f98b2f01ce011c60d8245183a013461080011f820234001404d8d860132001c0e70c8e00f42f986b50c5e114c1ef828f106e20cc3eb87e516c2000c074401d87be0fbc5b0801d182d011e5a6804717c22fcc59780e700023f040e98041002a023404985f30c5e0f7c1f78c17003a3a22049cb4d17c22fcc0008c2104fe3d1c11f882516821f6470b404797c22fcc59780e703a60004023821c811b2d345978bf301ce074c5f08001065e0864023c23b002a011c5f3408181ba1332032c2730751017e28a8ae0804f17e466685d70c6614fc32384df2046009a02ec44109a9012e6728d3a808b2b945748af108f62bd201ec37d0bae008201bc6470bc6369a014cadd029900961468b23167203bc5f740058cfe180a000c001000a09ac60f8001000a009412b8bf318421af44cf8c1f04ae2fcc61086bd002a1b8c372826920922d3459780e7052a20dc41a87c5116e00f42108239030646ca013cd5100a90096002800104d6009c60f8bf318421af44cf8c1f004e2fcc61086bd004a074c5e8801500021b8c1068b2f196a2c72012cbd1183e009c5f98005000209ac61086bd0052095404b803714ae15bc5f985d104d6308431d86bd002a2c1458482910cc208a441b88351486205c45b815d0eee3d648298025228e1ff42118da4806f307c5f985d104d6308435e8015006d00a60148bd0806f1b8c3728269038208cc5a68c17165e039c7bd402980522fca013c00504ae0002002cc1f00022f9c00286b7004e00dc5f986c90d8e1af460d8c1d1842041c10182d704ee2cbc1ef83ef169a00fc60b886901ce007441687d700bd00de013800517ce307c00081c90d6e18fc35c86bb183a306c2fc825f0486083c5a68b4107be0fbc0428c17044e20a410f4027849a00040138c1f040e307400286b90391009e14e8be7183e2f4400280150002094c0138a4703921ae435d8c1d183608cc0888b2f033200da013c253000207245f38c1f17a2001400086b90d76307460d8233022204740cc8b2e800b0004002802703a601140fe820103fe2cbc1d3805d04e62d32015c20b0055012614888371066205c2288222805709d41d34027933e009c5f98045000a) (q (ReplayFast.packedGroup 6 0x122c83388a91156212c5d640378a6200ac2b78e1900be03dc37b812f058603b2012c02b2319005e4cf8025002e0dfc39a89a2804b009425090671156341c3ff8059002e15bc037810b141226d40d883290ade012c04b90c30cb21e5c3c980370fd9012e2b7817302da152c097804b19d5042e7ac87770f2e025c5f240f782ba3d643bb879701ee0d02037c025005601bc071828b12d1038e0718bf280df005c0378a09132101be01284a120ce22ac68387ff1152212c2b7815d1eb2389c6f787770f2e025c09789c880b33a8400b404b8dee03aa012c017141226442cc8017023a0dfc39a8025065206c40858929125614c470c805f006f1bdc09780ea804b005c2cc811d12360a7400b837f0e6a00ac2b78599019e3e746be8197016a145c29181530aaa158c32d819308f21efc0dd85a12076009408b88ad00b201bc4f2887316d6132c01b804b12e504761bf802b0e8a047419590770f72065c311807b0001049e1bd8197175501062bd8040807f15b401f411f86ca20f208ecc7d1eed046e015900a823300ac4484045a196399a014c0290089032601380c8822b00ac226411180562a02085c02b0575041e2ab8150820b00ac0dc4103805639ca080c027217503ee07d815a81ff1d0c15640f980563d4a079c027176d03c60158d6e81df00ac18b40ed80560c4a075c02b063103a6015830e81cb11140c840d78056353206ac29b1a55034e0158f4c818f00ac63d40c3804e047a05fc02b041102f63a38dda813300ac83140958bb209ba049c42d0cc9021e01581bb063200cc1254017802e267a00ec9271242127424589cb1e9e277200bc087012a02644d2829d22ba2f2c45587ff115234441bd856f0056268400e8c4301260ca40d88891025e02f40ab85490a9605740ca8bb31cfe145c28d85210a4626b434380d7057e00b40198016817b15bc0b78da1012e18348614093a2ba15bc25089a1003a14c47fb8bcb115e2374456887f0056024c18d89690c16330403b87530d0e065437b82830502145c28d85210a46054c0e8822b057e17040dd900a803b2f2c00e88a88133021c04a837b0ade00ac04c89fd125a3dac15d918d00fe25dc18d860b1ed902661bd802b0132246c7fb829d06f6065c067918d0636268405a84791eda182c4b440b58236030a04cc2bb123501de145860b0ea601dc369409586f600ac1959092810f0dec01580871e2215bc14e83a70636024c4fe89771ed605da049cff7011b26840bb8968810f0cac042837b010e08a416d829d2162246c5e588a9011a27fc04985170a46054c0c3827b050240ec2fe830b18d9024e40182c7045200ac0b28e7d1e4e03740dd8a8113c6092c4ec80970aed023616d878d06f6200c164832b21620a74114808d0a2e148c0a9818704f60a0481d85fd06161712046c37b1cfa007605880dd003a2662043c32b010a0a7448d8bcb115222ac42587ff1a0e26442b7802b02ba021c4ff877705ed021e0ae856f00561dec17b89a2810b0dec154819700c901fe244849513c621dc4ec40778dee1964705406580560ea2030ce851335017e478911080bb0cb43918f28809b05743bb8589012a41f47ca88a911562f14643884b009a04dc0998f07067e0d2c0438d4f029e374a02dc5550a2e045a026c4d70ae621e201ac2ab0069012e5d78e19016a266a024c2c10069010e5d789a0807f1a8488d403794a618ac6ee8a4e806b1a9c6e1837d1e6a00842a9805e804f028c01b8027005635e2013c0a3006e00ac01391d5033a377c592402781460d9401b80a3006a009c2c8803f0d363f7c29a857d073200ac4f487b90f76147c3a490f91dc232dc26e84cf0ca215940938fd11f7a051c2028730807f00dc0518d49006a009c4cd802b13d200fc0248ee1008501264a8896312be245409c80bc8087051439980c7008500fe01f89d4806b00dc01a89e91b86028a021c043123100fe2968959130246844eb403586c200d400a89bf007e266c6f282cd006d00fe01f8027002a0d9c09d835b006e11bc26b84e30a5a27044dd8131134e162c206877700821ff444988f909ce1e642168f58806b00dc29e803519ee33a418182ef1a89011e6e185531aed01063bb815d10a500fe00a8a9f004f009c78e819d014500d63a2853d1ab20c0c3b640278afe00d429e85ab01463f641cc879b004d00f62cc8074806f009c05140359342028c2bf8c4b0b2200d426e869b1fbe14d425e819b073e0e841b28399004e0d844f487b90f761d2c3a4824121f232dc4c58ea306ae05ac2b28115212a431481d88b312d1009e2cc8026806b028c4cd802b028a00d43c787010e6631845b4403586ca268a015c3610145009e1b08074804b0e1c0678025014e058a012c0cf1ced0076246913a80371dec8d540039252016c4e64001853a000c597801500022fcc00e86b7003607ac0fc8bd1183a092436a86dd1682308460d8025004e2d341348be70c8241046fd40278d6e005401f807f08ae02fc3f288330529006e00d801d0d6e2fcc0018b2f002a00040138b4d04ee308401580ed01e62d0460d82490dba2f4411f8c1d0b9601245f3402b80ca09dc61086b70c2a1b9c0828269126615bc23c85a1115621ec3ff8bf300022f9c7fd8b4102e6110412485490d1624c2013c01d0d6e2fcc59780150002039c0138c2100560a5c41b8833102e) (ReplayFast.packedGroup 6 0x237a047cabd0d060a74828406980d200ac2cc8003000e03840d090d712be253c145913480d30074830808d134900664cd800700320074034897906ea0d6438f805280d3266c0038069003304e416a80e1003101a600e9061000e03840018599034201a40178071931e37d44bd4069853a0d8a00ec99b003a3d244cd801d0136042a026c229018100de1ba8036809700ac543401d803a25e44d1899b0b32000c00380e1034230e4456887f009601c418d804d06f21e244d09103175101364d08f6b1751012e1958d74803b01a44cd8599009626344bd801d009a2612046cdf5132101e61bc83a880e31664001800701c206846ba406980062544025c0070056166400180e11a3d006600185990175001e00c899b1e92001c4bc4019800e00bc003801900860d64047402f8006254200cc0071336000c16240079236001c08180431e6626844d2899b187222ac03380b91345001e48d80430206001c4cd8c39115a21fc00c831b065226844cf89a520ea25a44d1860b23c500660218103000e00644d283790f1200bc015822901a900664cf89a1134a41d44cd8c39115a21fc29489691346182c38087530e7633ca003c103008603dc05a899f0ade268439e800706360ca40464007933614a44d0873d187222b443f88ab18c615bc4d18007003201c41ba8783005e0aa44cd80bf01ae22840344019933630e44558c630f060dd44cf899b0a5215bc4ca80bf0b361bdc034400792d2266c1ba802b05520e944d08c39000e0062017c02b0ad5001e4cd8529133e182c2b78c39115e23744558c63115234441ef80790096266400386911d2604dc0174079998a39b2003c5290e7a30e4456887f133e182c3a9856f115e23744558c63115234440258999000e1a447498133005f1b343bc8ca3012613a200cc5290e7a22b443f899f0c161d4c37b802b0c6e265424d8019022600bc58f8078805f00bc01680ea817f1e0c0159005018a02fc1a681b7195d03161638e99021901a61ba82a9005603b408280eb05920b1c0db8b13018a01a40e580d7050609ec2f986528217000c51040f7820600ac021899b0ade1dcc61c88ab1a0e03dc17482f1188219643c887011341040e48d8043065600ac07bc2a91e5502ee0a281a116a102e6683856f0e02336a00bc1a1002d01362ae852900b2013200ec5291bea01640d4801c8087264402180cf133635e483080590b3226144c64043819e41844cd80b90086268a05ccea1019d01361b5804d1345001e38286fb0e7a344429484d70b121a442b48e9301721ec40bd80bb0ef2001c28883d10bf5038e0018a1e81bb37d44d240cf932226946fa80b58006254a056cf2304a9029630587031d1d01ce14582dd01c501be5368f8515a500563a38e3a80070054001899280b714543a48cc8806f0d5c8494025845e3c9200ec05f1515000e001801d13d2016c0b28f64803b016c1bb801d02ca315200ec9a5006e00744d18dab1341007600e805b0006047a00ec9a3006e016c001859900de026c4cd853900e6007429c837702ca029200ec05b06ee009400189f9003a419c4558d07015901ce29c805b06ee0594001856f1796151c4558d07016a27642c1835704523d941a4877100e502d61bb80ad9c361bdc05640a586ae367c1148001065e3f3c79289090022404a02dc99100b62d6c4d1803700b6000c1bf855d0101016e02d899080e7244c3ca405b934a00dc0ae8025123643b44cb80a500e6016c2b78599134222ec1bd88ab0ffe34c40b9812f012e333c0678995016a267a067c36522ca0adc33c8f7d000213ec3cf40b58e7a166c1738d60814b01cc01b89a301033e144d0407380b600940018599010213d468c898b00761474197807306ca0002040c05b0a72057403790ed132e160c4d183d5132a14bc7ca8e0f00bd01be012891a80b700dc4cd85290006016c4dc8f3d136e0d94047405b806e016609c8e088097267c2448998806f000c4bc4025814600941b28126804b065c8b680030552065c1bd80cf016a11e44d1899112f23fd401b899a802f00ac5cd40038146005c0158599056e0dec04280031a2603e433c9055162a1c64184830705ea3df47bc812d045a029435190f71ad21b942fc861701020a0a001c9a3004a0d5401280171e660aac1bb802b0ade0b6c114889905d21dc400185311e5a0c6c17a82f305e209341258659216a266c38087911a0e23a47b587568007009416d878b05d20ddc44c8229002e0aac081802b00060bd417982f1049a092c32c867b0cea025c85a89d50d46266c82b828101ba277a001c02502ca35f400b83770556040c4948f3313fa3fdc3c782e9058e3314015856f074a012c00188e11196275425c89cc80073fdc4b9892905b61dc41148597115222d468887f10f561a1c03590a5050217fc02b80b1158a061c65889d5139a000c7e3404b85d20b1c16d877104520ddc4cd8c39115234443d5868700d60a0473a80871db9009600b802b05aa1664155837b004a3ac46e182bd0d4e0f5c3c2874b0cd21a7437281ef000100964c8801705560dec08182d502ba009418d8f97134214c47b5911b175e22b44cd887f0eb200dc48d90ed12d2265c30781f2806f065c1bd8f9d00b635f2012c01705560dec08180250096446c45488ab10961ffc6838036809700ac0ae856f125243b44ea91a513be))) (q (ReplayFast.packedGroup 6 0x370c1d48f350ac61e140d085230e96065417180d900a219a40de80111c66095200fc19d0751003e1ba800f003e1e0c038401f86ea003c1ab8052803b029c0a090b4802301bc014806301a1003e1ab801d06ea3314114829d1f9e0d24018804d007225d418d804d001e00e4008801f007e266c14e822906ae0dd41a482f1049a19642b9804280730d5c1ba822906923f3c14e8cc5003a00e4018c19d1c7a01e402082c705e20e3c018824b049a448405086470bfa033435a4041803a0dd41ab82291f9e463c036403986ae0dd41148349053a0074026800f0022007c16382c905e2092c1268041011203ec02780390192012a027c277212d00e6114806b214a16fc08881ce803f01b4008c35706ea08a41a48fcf053a00742c8804d18e60cac29e8e610336007c02a801115fe12c4234803900ad004627080df0022013a02bc06b214a16e42e085f90e8e02a202ac4e1050209ec2fe903b00aa004600882d08097022433d86751d6609f406f8a8d1e71010614080410cea1a8a020c28104f617f4323805720761ad46388eb2801f0dd41ab8229053a00740268d490f1233d47c88ee11d361eec00783350e921ab4692804b00824132021c97512e6010c4bb4039803e15f403288bd007234da037c029163607545904029964e018c5e14025887a282a00fc1690026009200ec029159a0074014801f00de0d5c1bb82290692013419a8acf13e20a741148357063600fc178899b049a15cc32c80428053000c00ec01f003a00a4037c32b00e900a61ab801f04520a7400e837506920c6c4fa8075007e0bc44cd824d0aea196401489f300871cf43b9806e803b0d5c1ba822906923f3c14e804d003a00fc03b85391fa601c422585df0e261d741d4812b23760684021805704f901de00e803f00d901be3809089175101b60268334803f0de474d87490f120d5c00f8cf50452030401f8029803a27c2007c00f001608c200fc3570f1208d400f899b06ae0de467a8789009a3ccc114829d1f223d941a481670f763a6c77083a900e21ab43a4907f1b4e4304178804b209a0684126810f02121fdc801818d00522ccc00383b7185a30bc52581f914a90106759903b21dd007e1ab8789046a007a01fc29d0081007e00f81a119ea013401f8334803f33d4026833506f2007a034c95d12be40044a7404d809a0ca4034837900e901a6026832900ea1e248ec878906ae01c43c483291b5a4794034404d809a01b41bc806e80db476c036406f9f2e0cbc18d806e80db0134197806d1f2e0c6c037878900e30d5c1148f6501960d22036c0b5009a000c2cc82af1f2e0ca46d6832f06ae0c6c0388077075206840368fd31a6e0d2471a80f51ee6084c647823b220d01b6293806c80ef1e2484c806880e305641ab804d0ade0abc7cb83291b5a0cbc18d806f0f1201a4293853720fa22ac45687ff00e206cc06d899f132a2f4c4d0407182e6025c7b0406f80da14c44d0406da0fa22b443f89a313423dac6b540699fa6329c7e8404d86ea36b42c2832906ae33e43c18717009901962d28566807322f401c90ad09e6003465e8d8e80bf022c25b4049806e005a021c2291f9e112c73c90ff015603f4586404180560dd411482e911320bd417982f11a7e13e4126824b0a6e039201fc375053a019200fc02b05d2226417a82f305e213e469f90ff1882178429b81ac802f268c00b805f0092000c03b8042802f017c0248017008600ac88d88ab0ffe3d642c488a90eee00fc00f8425160a0102021c05f0092010c00b800314563b6451680490006010c02f800700d200d4517405f80062844024c9911be201240218017000e017c7c2806f14ca3b6401a899e80bf37c4003805f006a2b4202fc06d156101260158017000e000c2cc805f132201c45cd8049034101c6036899680bf26446f889a48087001c03880ce803f000c50b40179322268c00f8081002e25e200fc0b5002e007c00385391be20564070800307aa010c02f85010a5e202c4558f0702fa2f2c1b580b10aba2bac72e80b680bf1ffc6838e2707fe37ba00bc5990006007c0708016805f284c26e853911fa1c9419584f10ece03fc6df85f723de046a00fc991134600bc298907d11561ffc210800709c63d647c28e1900be1be400f87771156341c3ff88a9109605743ee8123068101de7c28950805f00bc4d0800700e3462c6bc40439f2a02cc02f402f805e2b44017804280d3000c02ccdf512c100be017808d0169010e0718df5153100be4dc8ad3000e0f544e8852f00be0ffc7ca40198f063d92003c01d0032001c07080030b3239bc021401980b201a44cd85290ade001c2cf88ab18c6371c00c802f02b243b45324019803a0064038837514f501c6017899b0a5215bc2cf88ab18c601646e3801d20c201a4038402f80b201a44cd85290ade167c4558c631b8e00ba02cc99b0a52001c02c8159003a4184034801900ee023c09c8c6511be1bdc55883591e29023e00c806914d501de7a48a891bea29da02cc0690032266c0018a0d00b204e404940598006283402c8a2480d3267c034801d20ea02d44d2808f0136001c250899b0a5215bc2cf88af11ba22b443f801d0f0600ac39e8f6500ee052404b809d021a28e2047c08f0039026e00c89a0811f0dd40474093800e266c63286f70a5200743c1801900062af47b28a2b02ae) (q (ReplayFast.packedGroup 6 0x4008877d01e2001a000c979016a00040468011000e1e0c16a83650012003c743801906ea004a000c0070022003c00490590052000c2cc8365000a27e4000807f02bd001600482b506ca003c1d3836b14e2161416a85950efa2d2c854800b0cfe007c65b816b004600145aa86af0ca1004e114816722ee1e0c2c282d51892004c00e80db1fc64472008c011004e0052008c0110012067400ac99d001b003c024400b9fe6357416740098016005c0048d2900350026005801706ca003c14e83a706f60dac01480150e221c7438d8ff3003616442c0853d028a007c0118747006600843b6807b0bf228c40eb90ad001200340aa80bd15f62c040fa8b02802b002c00b8365001e0a741d3837b002a1d9c7a181a10b0214f42fa40239c1a3f5a00bc015002e006c0cd89528037002c1b2800f00360a746f4401b8342005200bc00b06ca005c0149061053a26742c0891b13423dac4c889a51b5e3aec4698eb910de23644cc8875132a006c4cf86790045006e280849f0c122f1c1f586f701ce3b5c3cf401782f2477400ac00f00160d948b140138f8e0b92008c00f22c5002e4d1801700220abc01480150362004c34d802b027e0094005802f0035009634d857d0a6a06c401382af19fe35dc04886dd03b5006e09f800f00220abc5f1819b0d3614d426e81b1004e16440058c4b05be009400d8bfe805715f429a81b1004e0abc0078119209e364c00680251c8a011458c401b83620abc00781db21b241cc8624013802200540148017004e0abc00783a7003614f402e8021002640148038031005639ec01681e91896034c61986850c9a0452015c7150362009c157800f0432099c08a824d0cde30ca009c00f0a7a008402e82af004e06c407481190596004c00685c5045a0454126866f015d006e00882af002e009c00783a7002a266c014802b025e006a018c1b10252021c0168688805706c408c8099018e004c006821b207d006e4c88c0b1341005600b803d002a005a005c57d0a6a009c00d800b00c9008630d8f3a803f26bc041401b8afa009c2c8809100be159a00bc99d00220abc00b8003034244f2008c01112d10056013801a8023005400f839906ae00ac008855d0061004600f8357005600c400a801f00420e841ab802b004e003c4f4801700220a2c6e189ee80232fb40088aca80430d5c0138020803f007c00d8029053a00540cd800f123600d429e83a712a6268c4d289911e1e027482d89970516098a01ac9531342268c4d2899106e604f403040338e8e14fc7974029801e00da010c017127d007e14e800f002a37a40d0401b801e471a00ac00f002a052c0144015804e458a008c32114d1003e00880151b5a4754194800f0036065c014839b00ea00ec4c8401b8a86003c00a80111b5a4754014401580220ad400a8599004e067400d832b07520df403a401b92d2004400a91d5133600fc4d0819d23aa009c15a831b00421604033801f23a637f42d6906118ee3e94869836b07ee14b40ae8575003600cc3078ba2806727444e581211389006e4ec89d30036270a010c2b5063600847b58d97134500860ce80271f0100564ce80330042003c0018007002a00d401c8a4514be280a01cc0330042000c0038015006a003c5198a010ade235c520401586ca0cac00a40358066000c00780350022008401980670006003c18d8039007703744a940398ade2a7439e8177133d00d654c805915a100ce83080218042003c0088033010a003c01080308067005c18d80310056287486480828063005c03a4021801e005c51e8011056a00c4015837d00022fcc01085b9037a411c03e40318062003c00b8acc806327a40078017063635e46e18a9714d201045654011806216640088329233a00cc39a8074806700c40198011802225a2019cdad0d364674194832f001e00f42be84dd004e16446a489e90f721eec02d8cb702d615946348107086e35ec21c81b51ebd00c60088031065225a2018c03106ca00cc0018d1e806701d41cd8b9a8063003c014c017133900460148031006a00440148035006200cc48d832b1342003c4cf89910ef600e41b9829d0192254a01cc31b0516182c6ff85271bfa0e8c01c4011856e19e40798e0501f241543bf8ee5060e030c87b85f9002100d60188029006a41543958007133900d6018800f00660cac0e9831b1fee26444ce80031bea01a44b04033805241844d2403180520d9401880150066001c03a401589ba14e42c2871d1a3213d453887a10f3e3f4401d8c3b0ab21a0c7848125002900ce8308029853a00a40198035065600f201ac0350067268c0198029007e032418d89a50086266c70a89a0808704f44a9403f801e2642019c02903a6009c19a803312363d144cf4035865635e2019c02706fa011c6e186a7213a1e147f885150e9600d433481bd19fe1b8c12a824d015a0254019800d054a03ba01ccfc917f500c60e9833480530a74014832b1af200c403a4029806200a403a8acd159600ac0e9800f06363da454b8d97133624fc0008ee5229236c46ea809f168100a601c8031005224fc039899e807300c400789e91b8600e44a6807315f100e64f48dc3063600e401f807315ed00fe4f48dc3007e0c6c0208073150901063818fa3133d00fe0398ad48073251449c8949014a252a018c00f002d00a61be802b03a6) (ReplayFast.packedGroup 1 0x28c000800313390006004800100ce0032001c0010012003c0ce81008003004400180011339000e004800f033a4162000c029019e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24014 : (runProg 6 (evenMask 217) (s24014,get4 s24014 0) p24014).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h91 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4073 u12 12) u27 27) u76 76) u91 91)
  have u81 := (R (R (R (R Z4074 u12 12) u27 27) u76 76) u91 91)
  have u33 := (R (R (R (R Z4075 u12 12) u27 27) u76 76) u91 91)
  have u97 := (R (R (R (R Z4076 u12 12) u27 27) u76 76) u91 91)
  have u14 := (R (R (R (R (R Z4909 u12 12) u27 27) u76 76) u78 78) u91 91)
  have u86 := (R (R (R (R (R Z4954 u12 12) u22 22) u27 27) u76 76) u91 91)
  have good : Claims4 f s24014 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3454,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1018,(R (R Z5196 u27 27) u91 91),Z1018,Z1018⟩,⟨Z1885,(R (R Z7687 u64 64) u128 128),Z1885,Z1885⟩,(R u113 Z2617 113)⟩,⟨⟨(R u1 Z200 1),Z3674,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u87 Z1198 87),Z5640,(R u87 Z1198 87),(R u87 Z1198 87)⟩,Z2053,(R u86 Z2779 86)⟩,⟨⟨Z384,Z3877,Z384,Z384⟩,⟨Z1345,(R (R Z6490 u64 64) u128 128),Z1345,Z1345⟩,(R u43 Z2214 43),Z2958⟩,⟨⟨(R Z748 u16 16),(R (R Z4983 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1612 87),(R Z7338 u16 16),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u109 Z2358 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3500,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1041,(R (R Z5256 u27 27) u91 91),Z1041,Z1041⟩,⟨Z1943,(R (R (R Z7795 u30 30) u64 64) u128 128),Z1943,Z1943⟩,Z2667⟩,⟨⟨(R u86 Z276 86),Z3733,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u87 (R u86 Z1231 86) 87),(R (R Z5668 u27 27) u91 91),(R u87 (R u86 Z1231 86) 87),(R u87 (R u86 Z1231 86) 87)⟩,Z2069,Z2819⟩,⟨⟨(R u1 Z408 1),(R (R Z4743 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1428,(R (R Z6805 u64 64) u128 128),Z1428,Z1428⟩,(R u107 Z2239 107),Z2986⟩,⟨⟨(R (R Z825 u76 76) u78 78),(R (R (R (R Z4999 u12 12) u27 27) u76 76) u91 91),(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1665,(R Z7377 u16 16),Z1665,Z1665⟩,(R (R Z2459 u16 16) u64 64),(R Z3207 u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3566,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 Z1132 86),(R (R Z5362 u27 27) u91 91),(R u86 Z1132 86),(R u86 Z1132 86)⟩,Z1985,(R u49 Z2694 49)⟩,⟨⟨(R Z326 u23 23),Z3794,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1247,(R (R Z5692 u27 27) u91 91),Z1247,Z1247⟩,Z2091,Z2847⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4847 u27 27) u91 91),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R Z1491 u30 30),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 Z2299 45),(R u43 Z3016 43)⟩,⟨⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R (R Z5019 u12 12) u76 76),(R (R (R Z957 u17 17) u23 23) u27 27),(R (R (R Z957 u17 17) u23 23) u27 27)⟩,⟨Z1774,Z7429,Z1774,Z1774⟩,(R u113 Z2512 113),Z3317⟩⟩,⟨⟨⟨Z164,Z3620,Z164,Z164⟩,⟨(R u87 Z1181 87),(R (R Z5587 u27 27) u91 91),(R u87 Z1181 87),(R u87 Z1181 87)⟩,Z2020,(R Z2756 u22 22)⟩,⟨⟨Z353,Z3831,Z353,Z353⟩,⟨Z1317,Z5792,Z1317,Z1317⟩,(R u109 (R u107 Z2141 107) 109),(R Z2887 u128 128)⟩,⟨⟨(R u109 Z657 109),(R (R Z4934 u12 12) u76 76),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u86 Z1556 86),(R Z7263 u30 30),(R u86 Z1556 86),(R u86 Z1556 86)⟩,(R u109 Z2326 109),Z3093⟩,⟨⟨Z996,(R (R Z5040 u12 12) u76 76),Z996,Z996⟩,⟨Z1850,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1850,Z1850⟩,(R u113 Z2554 113),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3460,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,Z5238,Z1023,Z1023⟩,⟨Z1889,(R Z7736 u30 30),Z1889,Z1889⟩,Z2645⟩,⟨⟨(R u65 Z221 65),Z3680,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1219,Z5651,Z1219,Z1219⟩,Z2057,Z2789⟩,⟨⟨Z390,Z3881,Z390,Z390⟩,⟨Z1349,(R (R (R Z6599 u30 30) u64 64) u128 128),Z1349,Z1349⟩,(R u43 Z2221 43),Z2963⟩,⟨⟨Z756,(R (R Z4987 u12 12) u76 76),Z756,Z756⟩,⟨(R Z1621 u91 91),(R (R Z7344 u16 16) u30 30),(R Z1621 u91 91),(R Z1621 u91 91)⟩,(R u45 (R u43 Z2383 43) 45),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 (R u86 Z1070 86) 87),Z5284,(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,⟨Z1956,(R (R Z7811 u64 64) u128 128),Z1956,Z1956⟩,Z2672⟩,⟨⟨Z286,Z3758,Z286,Z286⟩,⟨(R u87 Z1235 87),(R (R Z5679 u27 27) u91 91),(R u87 Z1235 87),(R u87 Z1235 87)⟩,Z2079,(R u87 Z2823 87)⟩,⟨⟨(R u65 Z440 65),(R (R Z4748 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1450,(R Z6839 u30 30),Z1450,Z1450⟩,(R u43 Z2243 43),Z2990⟩,⟨⟨(R (R Z905 u17 17) u22 22),(R (R Z5003 u12 12) u76 76),(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,⟨(R Z1675 u128 128),(R Z7386 u16 16),(R Z1675 u128 128),(R Z1675 u128 128)⟩,Z2483,Z3211⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3585,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u86 Z1140 86),Z5378,(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z1991,(R u113 Z2712 113)⟩,⟨⟨Z331,Z3810,Z331,Z331⟩,⟨Z1287,(R (R Z5697 u27 27) u91 91),Z1287,Z1287⟩,Z2095,Z2856⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4894,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1513,(R Z7109 u30 30),Z1513,Z1513⟩,(R u45 Z2310 45),(R u107 Z3037 107)⟩,⟨⟨(R (R (R Z962 u17 17) u23 23) u27 27),(R (R Z5024 u12 12) u76 76),(R (R (R Z962 u17 17) u23 23) u27 27),(R (R (R Z962 u17 17) u23 23) u27 27)⟩,⟨(R Z1780 u97 97),Z7448,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u49 Z2525 49),Z3325⟩⟩,⟨⟨⟨Z173,Z3637,Z173,Z173⟩,⟨(R u87 Z1186 87),(R (R Z5593 u27 27) u91 91),(R u87 Z1186 87),(R u87 Z1186 87)⟩,Z2032,(R u86 Z2764 86)⟩,⟨⟨Z360,Z3859,Z360,Z360⟩,⟨Z1327,Z5807,Z1327,Z1327⟩,Z2177,(R Z2892 u128 128)⟩,⟨⟨(R u109 Z664 109),(R (R (R (R Z4940 u12 12) u27 27) u76 76) u91 91),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1568 u78 78),(R (R Z7292 u64 64) u128 128),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u45 Z2330 45),(R Z3101 u128 128)⟩,⟨⟨Z1000,(R (R Z5044 u12 12) u76 76),Z1000,Z1000⟩,⟨Z1859,(R Z7643 u30 30),Z1859,Z1859⟩,(R u113 Z2558 113),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3467,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1029,(R (R Z5247 u27 27) u91 91),Z1029,Z1029⟩,⟨(R u45 Z1905 45),Z7757,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2650⟩,⟨⟨(R u65 Z233 65),Z3686,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5655 u27 27) u91 91),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,Z2061,Z2795⟩,⟨⟨Z395,Z3885,Z395,Z395⟩,⟨Z1355,(R Z6739 u30 30),Z1355,Z1355⟩,(R u43 Z2225 43),Z2973⟩,⟨⟨Z774,(R (R (R (R Z4991 u12 12) u27 27) u76 76) u91 91),Z774,Z774⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7362 u16 16) u30 30),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2409 107) 109),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3525,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1082 87),(R (R Z5340 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1965,(R (R Z7850 u64 64) u128 128),Z1965,Z1965⟩,Z2676⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨(R u86 Z1239 86),(R (R Z5684 u27 27) u91 91),(R u86 Z1239 86),(R u86 Z1239 86)⟩,Z2083,(R u87 Z2831 87)⟩,⟨⟨(R u14 Z465 14),Z4791,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R Z1460 u76 76) u91 91),(R (R Z6862 u64 64) u128 128),(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,(R u43 Z2248 43),Z2994⟩,⟨⟨(R u86 Z920 86),(R (R Z5007 u12 12) u76 76),(R u86 Z920 86),(R u86 Z920 86)⟩,⟨Z1742,(R (R (R Z7391 u16 16) u64 64) u128 128),Z1742,Z1742⟩,(R u49 Z2490 49),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3596,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u86 Z1145 86),Z5399,(R u86 Z1145 86),(R u86 Z1145 86)⟩,Z1995,(R u113 Z2719 113)⟩,⟨⟨Z335,Z3817,Z335,Z335⟩,⟨(R (R Z1304 u81 81) u91 91),(R (R Z5706 u27 27) u91 91),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,Z2099,(R Z2865 u64 64)⟩,⟨⟨(R u107 Z551 107),(R (R Z4924 u12 12) u76 76),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1517,(R (R (R Z7187 u16 16) u64 64) u128 128),Z1517,Z1517⟩,(R u109 Z2315 109),Z3067⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R Z5028 u12 12) u76 76),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨(R u43 Z1801 43),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u49 Z2529 49),Z3337⟩⟩,⟨⟨⟨Z186,Z3653,Z186,Z186⟩,⟨(R u87 Z1190 87),Z5600,(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2044,Z2771⟩,⟨⟨Z369,Z3863,Z369,Z369⟩,⟨Z1335,Z5828,Z1335,Z1335⟩,Z2202,(R u113 Z2928 113)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z4948 u12 12) u76 76),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1582,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1582,Z1582⟩,(R u45 Z2334 45),Z3105⟩,⟨⟨Z1004,(R (R Z5048 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1876,(R Z7655 u30 30),Z1876,Z1876⟩,(R u49 Z2588 49),Z3399⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3493,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1036,(R (R Z5251 u27 27) u91 91),Z1036,Z1036⟩,⟨(R u109 Z1925 109),(R Z7782 u30 30),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2662⟩,⟨⟨(R u14 Z249 14),Z3712,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R Z1227 u22 22),(R (R Z5660 u27 27) u91 91),(R Z1227 u22 22),(R Z1227 u22 22)⟩,Z2065,Z2815⟩,⟨⟨Z402,(R (R Z4738 u12 12) u76 76),Z402,Z402⟩,⟨Z1359,Z6788,Z1359,Z1359⟩,(R u107 Z2233 107),Z2979⟩,⟨⟨Z812,(R (R (R (R Z4995 u12 12) u27 27) u76 76) u91 91),Z812,Z812⟩,⟨Z1654,(R (R Z7368 u16 16) u30 30),Z1654,Z1654⟩,Z2435,(R Z3183 u30 30)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3550,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u86 Z1127 86),(R (R Z5355 u27 27) u91 91),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z1973,Z2680⟩,⟨⟨Z315,Z3769,Z315,Z315⟩,⟨(R u86 Z1243 86),(R (R Z5688 u27 27) u91 91),(R u86 Z1243 86),(R u86 Z1243 86)⟩,Z2087,Z2841⟩,⟨⟨(R u14 Z478 14),Z4833,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1466,(R Z6973 u30 30),Z1466,Z1466⟩,(R u107 Z2271 107),Z2998⟩,⟨⟨Z924,(R (R Z5011 u12 12) u76 76),Z924,Z924⟩,⟨(R Z1756 u33 33),Z7401,(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2506 113),(R Z3260 u128 128)⟩⟩,⟨⟨⟨Z141,Z3616,Z141,Z141⟩,⟨(R u87 Z1176 87),Z5412,(R u87 Z1176 87),(R u87 Z1176 87)⟩,Z2008,Z2734⟩,⟨⟨(R u87 Z343 87),Z3826,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1310,Z5766,Z1310,Z1310⟩,(R u45 (R u43 Z2114 43) 45),Z2872⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R Z4929 u12 12) u76 76),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1549,(R (R Z7237 u64 64) u128 128),Z1549,Z1549⟩,(R u109 Z2320 109),(R Z3077 u64 64)⟩,⟨⟨Z992,(R (R Z5035 u12 12) u76 76),Z992,Z992⟩,⟨(R u107 Z1827 107),Z7526,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2550 113),Z3357⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3665,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u87 Z1194 87),Z5622,(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2049,(R u86 Z2775 86)⟩,⟨⟨(R Z379 u16 16),Z3873,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1339,Z5864,Z1339,Z1339⟩,Z2206,Z2947⟩,⟨⟨Z724,(R (R (R (R Z4979 u12 12) u27 27) u76 76) u91 91),Z724,Z724⟩,⟨Z1602,(R (R (R Z7331 u16 16) u64 64) u128 128),Z1602,Z1602⟩,(R u45 (R u14 Z2338 14) 45),(R u45 Z3119 45)⟩,⟨⟨Z1008,(R (R Z5053 u12 12) u76 76),Z1008,Z1008⟩,⟨Z1881,Z7664,Z1881,Z1881⟩,(R u113 Z2605 113),Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3455,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1019,Z5205,Z1019,Z1019⟩,⟨Z1886,(R (R Z7696 u64 64) u128 128),Z1886,Z1886⟩,Z2626⟩,⟨⟨(R u1 Z201 1),Z3675,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u87 Z1199 87),Z5642,(R u87 Z1199 87),(R u87 Z1199 87)⟩,Z2054,(R u86 Z2780 86)⟩,⟨⟨Z386,Z3878,Z386,Z386⟩,⟨Z1346,(R (R Z6566 u64 64) u128 128),Z1346,Z1346⟩,(R u43 Z2216 43),Z2959⟩,⟨⟨(R Z749 u16 16),(R (R Z4984 u12 12) u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1613 87),(R Z7339 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u109 Z2360 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3501,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1042,(R (R Z5257 u27 27) u91 91),Z1042,Z1042⟩,⟨Z1946,(R (R (R Z7796 u30 30) u64 64) u128 128),Z1946,Z1946⟩,Z2668⟩,⟨⟨Z277,Z3735,Z277,Z277⟩,⟨(R u87 Z1232 87),(R (R Z5671 u27 27) u91 91),(R u87 Z1232 87),(R u87 Z1232 87)⟩,Z2076,(R u87 Z2820 87)⟩,⟨⟨(R u1 Z414 1),(R (R Z4744 u12 12) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1431,(R Z6820 u30 30),Z1431,Z1431⟩,(R u107 Z2240 107),Z2987⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R (R Z5000 u12 12) u27 27) u76 76) u91 91),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1668,(R Z7378 u16 16),Z1668,Z1668⟩,(R (R Z2460 u16 16) u64 64),(R Z3208 u128 128)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u86 Z1133 86),Z5369,(R u86 Z1133 86),(R u86 Z1133 86)⟩,Z1986,(R u49 Z2699 49)⟩,⟨⟨Z328,Z3795,Z328,Z328⟩,⟨Z1254,(R (R Z5693 u27 27) u91 91),Z1254,Z1254⟩,Z2092,Z2850⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4848 u27 27) u91 91),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1493,(R (R Z7015 u64 64) u128 128),Z1493,Z1493⟩,(R u45 Z2300 45),(R u107 Z3028 107)⟩,⟨⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R (R Z5021 u12 12) u76 76),(R (R (R Z958 u17 17) u23 23) u27 27),(R (R (R Z958 u17 17) u23 23) u27 27)⟩,⟨Z1775,(R (R Z7433 u64 64) u128 128),Z1775,Z1775⟩,(R u113 Z2515 113),Z3319⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3632,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u87 Z1182 87),(R (R Z5589 u27 27) u91 91),(R u87 Z1182 87),(R u87 Z1182 87)⟩,Z2021,(R Z2757 u22 22)⟩,⟨⟨Z354,Z3847,Z354,Z354⟩,⟨Z1321,Z5797,Z1321,Z1321⟩,Z2155,(R Z2888 u128 128)⟩,⟨⟨(R u109 Z659 109),(R (R Z4935 u12 12) u76 76),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1558,(R (R (R Z7264 u30 30) u64 64) u128 128),Z1558,Z1558⟩,(R u109 Z2327 109),Z3098⟩,⟨⟨Z997,(R (R Z5041 u12 12) u76 76),Z997,Z997⟩,⟨Z1853,Z7552,Z1853,Z1853⟩,(R u113 Z2555 113),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3462,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1024,Z5241,Z1024,Z1024⟩,⟨Z1890,(R Z7739 u30 30),Z1890,Z1890⟩,Z2646⟩,⟨⟨(R u65 Z225 65),Z3682,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1220,Z5652,Z1220,Z1220⟩,Z2058,Z2790⟩,⟨⟨Z392,Z3882,Z392,Z392⟩,⟨Z1350,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1350,Z1350⟩,(R u43 Z2222 43),Z2964⟩,⟨⟨Z758,(R (R Z4988 u12 12) u76 76),Z758,Z758⟩,⟨Z1625,(R Z7345 u16 16),Z1625,Z1625⟩,(R u45 (R u43 Z2393 43) 45),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3519,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 (R u86 Z1071 86) 87),Z5289,(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,⟨Z1959,(R (R Z7822 u64 64) u128 128),Z1959,Z1959⟩,Z2673⟩,⟨⟨(R u86 Z289 86),Z3759,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u87 Z1236 87),(R (R Z5680 u27 27) u91 91),(R u87 Z1236 87),(R u87 Z1236 87)⟩,Z2080,Z2827⟩,⟨⟨(R u65 Z446 65),(R (R Z4749 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1452,(R (R Z6847 u64 64) u128 128),Z1452,Z1452⟩,(R u43 Z2244 43),Z2991⟩,⟨⟨(R (R Z906 u17 17) u22 22),(R (R Z5004 u12 12) u76 76),(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,⟨(R Z1676 u128 128),(R (R (R Z7387 u16 16) u64 64) u128 128),(R Z1676 u128 128),(R Z1676 u128 128)⟩,(R Z2484 u128 128),(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3589,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 Z1142 86),Z5385,(R u86 Z1142 86),(R u86 Z1142 86)⟩,Z1992,(R u113 Z2713 113)⟩,⟨⟨(R u87 Z332 87),Z3811,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1290,(R (R Z5699 u27 27) u91 91),Z1290,Z1290⟩,Z2096,Z2859⟩,⟨⟨Z512,Z4895,Z512,Z512⟩,⟨Z1514,(R (R Z7136 u64 64) u128 128),Z1514,Z1514⟩,(R u45 Z2311 45),(R u107 Z3042 107)⟩,⟨⟨(R u87 Z968 87),(R (R Z5025 u12 12) u76 76),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1781 u97 97),(R (R Z7452 u64 64) u128 128),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u49 Z2526 49),Z3326⟩⟩,⟨⟨⟨Z174,Z3639,Z174,Z174⟩,⟨(R u87 Z1187 87),(R (R Z5595 u27 27) u91 91),(R u87 Z1187 87),(R u87 Z1187 87)⟩,Z2038,Z2768⟩,⟨⟨Z363,Z3860,Z363,Z363⟩,⟨(R Z1330 u30 30),Z5813,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2178,(R u49 Z2902 49)⟩,⟨⟨(R Z665 u78 78),(R (R Z4942 u12 12) u76 76),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1572,(R (R Z7298 u16 16) u30 30),Z1572,Z1572⟩,(R u45 Z2331 45),Z3102⟩,⟨⟨Z1001,(R (R Z5045 u12 12) u76 76),Z1001,Z1001⟩,⟨Z1862,Z7647,Z1862,Z1862⟩,Z2575,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1030,(R (R Z5248 u27 27) u91 91),Z1030,Z1030⟩,⟨(R Z1913 u33 33),(R (R Z7762 u64 64) u128 128),(R Z1913 u33 33),(R Z1913 u33 33)⟩,Z2651⟩,⟨⟨(R u65 Z239 65),Z3707,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R Z5656 u27 27) u91 91),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,Z2062,Z2801⟩,⟨⟨Z397,Z3886,Z397,Z397⟩,⟨Z1356,(R (R (R Z6778 u16 16) u64 64) u128 128),Z1356,Z1356⟩,(R u107 Z2228 107),Z2975⟩,⟨⟨Z775,(R (R (R (R Z4992 u12 12) u27 27) u76 76) u91 91),Z775,Z775⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7364 u16 16) u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2419 107) 109),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3545,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1083 87),(R (R Z5352 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z1967,Z2677⟩,⟨⟨Z304,Z3763,Z304,Z304⟩,⟨(R u86 Z1240 86),(R (R Z5685 u27 27) u91 91),(R u86 Z1240 86),(R u86 Z1240 86)⟩,Z2084,(R u87 Z2833 87)⟩,⟨⟨(R u14 Z466 14),Z4794,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R (R Z1462 u76 76) u91 91),(R (R Z6873 u64 64) u128 128),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,(R u43 Z2250 43),Z2995⟩,⟨⟨(R u86 Z921 86),(R (R Z5008 u12 12) u76 76),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨Z1748,(R Z7392 u16 16),Z1748,Z1748⟩,(R u49 Z2495 49),Z3237⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3613,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u86 Z1146 86),Z5401,(R u86 Z1146 86),(R u86 Z1146 86)⟩,Z1996,(R u113 Z2720 113)⟩,⟨⟨(R u87 Z336 87),Z3818,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1306 u81 81) u91 91),(R (R Z5707 u27 27) u91 91),(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,Z2100,(R Z2866 u64 64)⟩,⟨⟨(R u107 Z556 107),(R (R (R (R Z4925 u12 12) u27 27) u76 76) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1518,(R Z7193 u30 30),Z1518,Z1518⟩,(R u109 Z2316 109),(R Z3073 u64 64)⟩,⟨⟨Z989,(R (R Z5032 u12 12) u76 76),Z989,Z989⟩,⟨(R u107 Z1815 107),Z7502,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2530 49),Z3351⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3654,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1191 87),Z5601,(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2046,Z2772⟩,⟨⟨Z372,Z3864,Z372,Z372⟩,⟨Z1336,Z5830,Z1336,Z1336⟩,Z2203,(R u113 Z2937 113)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z4949 u12 12) u76 76),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨Z1588,(R (R Z7311 u16 16) u30 30),Z1588,Z1588⟩,(R u45 Z2335 45),(R u45 Z3108 45)⟩,⟨⟨Z1005,(R (R Z5049 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1877,(R (R (R Z7659 u30 30) u64 64) u128 128),Z1877,Z1877⟩,(R u113 Z2602 113),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3495,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1037,(R (R Z5252 u27 27) u91 91),Z1037,Z1037⟩,⟨(R u109 Z1930 109),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2663⟩,⟨⟨(R u14 Z256 14),Z3713,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u87 (R u86 Z1228 86) 87),(R (R Z5661 u27 27) u91 91),(R u87 (R u86 Z1228 86) 87),(R u87 (R u86 Z1228 86) 87)⟩,Z2066,Z2816⟩,⟨⟨Z403,(R (R (R (R Z4739 u12 12) u27 27) u76 76) u91 91),Z403,Z403⟩,⟨Z1413,(R (R Z6792 u64 64) u128 128),Z1413,Z1413⟩,(R u107 Z2234 107),Z2983⟩,⟨⟨Z813,(R (R (R (R Z4996 u12 12) u27 27) u76 76) u91 91),Z813,Z813⟩,⟨Z1657,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z1657,Z1657⟩,(R Z2456 u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3553,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1128 86),(R (R Z5356 u27 27) u91 91),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z1975,(R u49 Z2682 49)⟩,⟨⟨Z318,Z3773,Z318,Z318⟩,⟨Z1244,(R (R Z5689 u27 27) u91 91),Z1244,Z1244⟩,Z2088,Z2843⟩,⟨⟨(R Z483 u12 12),Z4837,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1477,Z6999,Z1477,Z1477⟩,(R u107 Z2273 107),Z2999⟩,⟨⟨(R u86 Z926 86),(R (R Z5014 u12 12) u76 76),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1768,Z7406,Z1768,Z1768⟩,(R u113 Z2507 113),(R Z3261 u128 128)⟩⟩,⟨⟨⟨Z160,Z3617,Z160,Z160⟩,⟨(R u87 Z1178 87),Z5413,(R u87 Z1178 87),(R u87 Z1178 87)⟩,Z2012,Z2736⟩,⟨⟨(R u87 Z345 87),Z3827,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1311,Z5779,Z1311,Z1311⟩,(R u45 (R u43 Z2115 43) 45),Z2876⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z4930 u12 12) u76 76),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u86 Z1550 86),(R (R Z7247 u64 64) u128 128),(R u86 Z1550 86),(R u86 Z1550 86)⟩,(R u109 Z2322 109),(R Z3078 u64 64)⟩,⟨⟨Z993,(R (R Z5036 u12 12) u76 76),Z993,Z993⟩,⟨(R u107 Z1828 107),(R (R Z7530 u64 64) u128 128),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2551 113),Z3359⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3670,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1195 87),Z5629,(R u87 Z1195 87),(R u87 Z1195 87)⟩,Z2050,(R u86 Z2776 86)⟩,⟨⟨Z380,Z3874,Z380,Z380⟩,⟨Z1340,(R (R Z6026 u64 64) u128 128),Z1340,Z1340⟩,(R u43 Z2210 43),Z2949⟩,⟨⟨Z741,(R (R Z4980 u12 12) u76 76),Z741,Z741⟩,⟨(R u87 Z1606 87),(R Z7333 u16 16),(R u87 Z1606 87),(R u87 Z1606 87)⟩,(R u45 (R u14 Z2339 14) 45),(R u45 Z3121 45)⟩,⟨⟨Z1009,(R (R Z5054 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1882,(R (R Z7666 u64 64) u128 128),Z1882,Z1882⟩,(R u113 Z2613 113),Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1021,(R (R Z5235 u27 27) u91 91),Z1021,Z1021⟩,⟨Z1887,(R (R (R Z7704 u30 30) u64 64) u128 128),Z1887,Z1887⟩,Z2628⟩,⟨⟨(R u1 Z206 1),Z3677,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1201,Z5643,Z1201,Z1201⟩,Z2055,Z2781⟩,⟨⟨Z388,Z3879,Z388,Z388⟩,⟨Z1347,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1347,Z1347⟩,(R u43 Z2217 43),Z2960⟩,⟨⟨Z753,(R (R Z4985 u12 12) u76 76),Z753,Z753⟩,⟨Z1614,(R Z7340 u16 16),Z1614,Z1614⟩,(R u109 Z2361 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3505,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),Z5265,(R (R (R Z1063 u17 17) u22 22) u23 23),(R (R (R Z1063 u17 17) u22 22) u23 23)⟩,⟨Z1953,(R (R Z7802 u64 64) u128 128),Z1953,Z1953⟩,Z2669⟩,⟨⟨(R u86 Z283 86),Z3739,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u87 Z1233 87),(R (R Z5672 u27 27) u91 91),(R u87 Z1233 87),(R u87 Z1233 87)⟩,Z2077,Z2821⟩,⟨⟨(R u65 Z434 65),(R (R Z4745 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1434 u12 12) u27 27),Z6824,(R (R Z1434 u12 12) u27 27),(R (R Z1434 u12 12) u27 27)⟩,(R u107 Z2241 107),Z2988⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R (R (R Z5001 u12 12) u27 27) u76 76) u91 91),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1672,(R Z7383 u16 16),Z1672,Z1672⟩,Z2479,Z3209⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u86 Z1135 86),Z5370,(R u86 Z1135 86),(R u86 Z1135 86)⟩,Z1988,(R u49 Z2700 49)⟩,⟨⟨(R u87 Z329 87),Z3799,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R Z1278 u17 17) u27 27),(R (R Z5695 u27 27) u91 91),(R (R Z1278 u17 17) u27 27),(R (R Z1278 u17 17) u27 27)⟩,Z2093,Z2852⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4854,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1503,(R (R Z7026 u64 64) u128 128),Z1503,Z1503⟩,(R u45 Z2301 45),(R u107 Z3031 107)⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5022 u12 12) u76 76),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R Z1778 u97 97),(R (R Z7443 u64 64) u128 128),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3322⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3633,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u87 Z1183 87),(R (R Z5590 u27 27) u91 91),(R u87 Z1183 87),(R u87 Z1183 87)⟩,Z2022,(R Z2759 u22 22)⟩,⟨⟨Z356,Z3854,Z356,Z356⟩,⟨Z1322,Z5798,Z1322,Z1322⟩,Z2175,(R Z2890 u128 128)⟩,⟨⟨(R u109 Z660 109),(R (R Z4936 u12 12) u76 76),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u86 Z1560 86),Z7278,(R u86 Z1560 86),(R u86 Z1560 86)⟩,(R u109 Z2328 109),(R Z3099 u128 128)⟩,⟨⟨Z998,(R (R Z5042 u12 12) u76 76),Z998,Z998⟩,⟨Z1856,(R (R Z7596 u64 64) u128 128),Z1856,Z1856⟩,(R u113 Z2556 113),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3464,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1025,Z5244,Z1025,Z1025⟩,⟨(R u45 Z1892 45),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2647⟩,⟨⟨(R u65 Z226 65),Z3683,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1221,(R (R Z5653 u27 27) u91 91),Z1221,Z1221⟩,Z2059,Z2792⟩,⟨⟨Z393,Z3883,Z393,Z393⟩,⟨Z1353,(R (R Z6628 u64 64) u128 128),Z1353,Z1353⟩,(R u43 Z2223 43),Z2965⟩,⟨⟨Z772,(R (R Z4989 u12 12) u76 76),Z772,Z772⟩,⟨Z1630,(R (R Z7353 u16 16) u30 30),Z1630,Z1630⟩,(R u45 (R u43 Z2394 43) 45),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3521,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 (R u86 Z1072 86) 87),Z5307,(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,⟨Z1962,(R (R Z7836 u64 64) u128 128),Z1962,Z1962⟩,Z2674⟩,⟨⟨(R u86 Z292 86),Z3760,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u87 Z1237 87),(R (R Z5681 u27 27) u91 91),(R u87 Z1237 87),(R u87 Z1237 87)⟩,Z2081,(R u87 Z2828 87)⟩,⟨⟨Z455,(R (R Z4750 u12 12) u76 76),Z455,Z455⟩,⟨Z1454,(R Z6851 u30 30),Z1454,Z1454⟩,(R u43 Z2245 43),Z2992⟩,⟨⟨(R Z907 u17 17),(R (R Z5005 u12 12) u76 76),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R Z1677 u128 128),(R Z7388 u16 16),(R Z1677 u128 128),(R Z1677 u128 128)⟩,(R Z2485 u128 128),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3591,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u86 Z1143 86),Z5386,(R u86 Z1143 86),(R u86 Z1143 86)⟩,Z1993,(R u113 Z2714 113)⟩,⟨⟨Z333,Z3813,Z333,Z333⟩,⟨(R (R Z1301 u81 81) u91 91),(R (R Z5700 u27 27) u91 91),(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,Z2097,(R Z2861 u64 64)⟩,⟨⟨(R u43 Z525 43),Z4896,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1515,(R (R (R Z7144 u30 30) u64 64) u128 128),Z1515,Z1515⟩,(R u45 Z2312 45),(R Z3047 u91 91)⟩,⟨⟨(R u87 Z969 87),(R (R Z5026 u12 12) u76 76),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R Z1782 u97 97),(R Z7455 u30 30),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2527 49),Z3327⟩⟩,⟨⟨⟨Z179,Z3641,Z179,Z179⟩,⟨(R u87 Z1188 87),(R (R Z5597 u27 27) u91 91),(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2041,(R u86 Z2769 86)⟩,⟨⟨Z365,Z3861,Z365,Z365⟩,⟨(R Z1333 u30 30),Z5818,(R Z1333 u30 30),(R Z1333 u30 30)⟩,Z2180,(R u113 Z2921 113)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z4944 u12 12) u76 76),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1575,(R Z7299 u16 16),Z1575,Z1575⟩,(R u45 Z2332 45),(R Z3103 u128 128)⟩,⟨⟨Z1002,(R (R Z5046 u12 12) u76 76),Z1002,Z1002⟩,⟨Z1866,(R (R Z7651 u64 64) u128 128),Z1866,Z1866⟩,(R u49 Z2576 49),Z3395⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3489,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1031,(R (R Z5249 u27 27) u91 91),Z1031,Z1031⟩,⟨(R u109 Z1918 109),(R (R (R Z7775 u30 30) u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2659⟩,⟨⟨Z244,Z3708,Z244,Z244⟩,⟨(R (R Z1225 u22 22) u23 23),(R (R Z5657 u27 27) u91 91),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,Z2063,Z2804⟩,⟨⟨Z399,(R (R Z4734 u12 12) u76 76),Z399,Z399⟩,⟨Z1357,Z6779,Z1357,Z1357⟩,(R u107 Z2229 107),Z2976⟩,⟨⟨Z776,(R (R (R (R Z4993 u12 12) u27 27) u76 76) u91 91),Z776,Z776⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7365 u16 16) u30 30),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u109 (R u107 Z2420 107) 109),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3546,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u86 Z1123 86),(R (R Z5353 u27 27) u91 91),(R u86 Z1123 86),(R u86 Z1123 86)⟩,Z1970,Z2678⟩,⟨⟨Z307,Z3764,Z307,Z307⟩,⟨(R u86 Z1241 86),(R (R Z5686 u27 27) u91 91),(R u86 Z1241 86),(R u86 Z1241 86)⟩,Z2085,Z2834⟩,⟨⟨(R u14 Z476 14),Z4795,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨(R (R Z1463 u76 76) u91 91),(R Z6892 u30 30),(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,(R u107 Z2269 107),Z2996⟩,⟨⟨(R u86 Z922 86),(R (R Z5009 u12 12) u76 76),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨(R Z1754 u33 33),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u49 Z2496 49),Z3252⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3614,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u86 Z1147 86),Z5404,(R u86 Z1147 86),(R u86 Z1147 86)⟩,Z2000,(R u113 Z2726 113)⟩,⟨⟨(R u87 Z340 87),Z3823,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1307,Z5743,Z1307,Z1307⟩,Z2101,Z2867⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z4926 u12 12) u76 76),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1546,(R (R Z7201 u64 64) u128 128),Z1546,Z1546⟩,(R u109 Z2317 109),(R Z3074 u64 64)⟩,⟨⟨Z990,(R (R Z5033 u12 12) u76 76),Z990,Z990⟩,⟨(R u107 Z1818 107),Z7507,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2532 49),Z3352⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3656,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1192 87),Z5602,(R u87 Z1192 87),(R u87 Z1192 87)⟩,Z2047,(R u86 Z2773 86)⟩,⟨⟨(R Z375 u16 16),Z3866,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1337,Z5843,Z1337,Z1337⟩,Z2204,Z2942⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z4950 u12 12) u76 76),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u87 Z1600 87),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u87 Z1600 87),(R u87 Z1600 87)⟩,(R u45 (R u14 Z2336 14) 45),(R u45 Z3113 45)⟩,⟨⟨Z1006,(R (R Z5050 u12 12) u76 76),Z1006,Z1006⟩,⟨Z1879,Z7662,Z1879,Z1879⟩,(R u113 Z2603 113),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3496,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1038,(R (R Z5253 u27 27) u91 91),Z1038,Z1038⟩,⟨(R u109 Z1931 109),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2665⟩,⟨⟨(R u14 Z262 14),Z3715,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u87 (R u86 Z1229 86) 87),(R (R Z5662 u27 27) u91 91),(R u87 (R u86 Z1229 86) 87),(R u87 (R u86 Z1229 86) 87)⟩,Z2067,(R u87 Z2817 87)⟩,⟨⟨Z404,(R (R Z4740 u12 12) u76 76),Z404,Z404⟩,⟨Z1424,Z6794,Z1424,Z1424⟩,(R u107 Z2236 107),Z2984⟩,⟨⟨Z823,(R (R (R (R Z4997 u12 12) u27 27) u76 76) u91 91),Z823,Z823⟩,⟨Z1662,(R Z7375 u16 16),Z1662,Z1662⟩,(R Z2457 u16 16),(R Z3205 u128 128)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3557,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 Z1129 86),(R (R Z5358 u27 27) u91 91),(R u86 Z1129 86),(R u86 Z1129 86)⟩,Z1981,(R u49 Z2687 49)⟩,⟨⟨(R Z321 u23 23),Z3774,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1245,(R (R Z5690 u27 27) u91 91),Z1245,Z1245⟩,Z2089,Z2844⟩,⟨⟨Z495,(R (R Z4838 u27 27) u91 91),Z495,Z495⟩,⟨(R Z1489 u30 30),(R (R Z7000 u64 64) u128 128),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u107 Z2274 107),(R u43 Z3005 43)⟩,⟨⟨(R u86 Z927 86),(R (R Z5015 u12 12) u76 76),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1770,(R (R Z7410 u64 64) u128 128),Z1770,Z1770⟩,(R u113 Z2508 113),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3618,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u87 Z1179 87),Z5415,(R u87 Z1179 87),(R u87 Z1179 87)⟩,Z2017,Z2745⟩,⟨⟨(R u87 Z346 87),Z3829,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1315,Z5789,Z1315,Z1315⟩,(R u109 (R u107 Z2129 107) 109),Z2878⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z4932 u12 12) u76 76),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1552,(R Z7248 u30 30),Z1552,Z1552⟩,(R u109 Z2323 109),Z3082⟩,⟨⟨Z994,(R (R Z5038 u12 12) u76 76),Z994,Z994⟩,⟨(R Z1833 u97 97),(R Z7532 u30 30),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2552 113),Z3372⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3671,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u87 Z1196 87),Z5635,(R u87 Z1196 87),(R u87 Z1196 87)⟩,Z2051,Z2777⟩,⟨⟨Z381,Z3875,Z381,Z381⟩,⟨Z1341,(R (R Z6257 u16 16) u30 30),Z1341,Z1341⟩,(R u43 Z2212 43),Z2952⟩,⟨⟨(R Z746 u16 16),(R (R Z4981 u12 12) u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u87 Z1607 87),(R (R Z7334 u16 16) u30 30),(R u87 Z1607 87),(R u87 Z1607 87)⟩,(R u109 Z2356 109),(R u109 Z3134 109)⟩,⟨⟨Z1016,(R (R Z5055 u12 12) u76 76),Z1016,Z1016⟩,⟨Z1883,(R (R Z7672 u64 64) u128 128),Z1883,Z1883⟩,(R u113 Z2614 113),Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3458,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1022,Z5236,Z1022,Z1022⟩,⟨Z1888,(R Z7735 u30 30),Z1888,Z1888⟩,Z2639⟩,⟨⟨(R u1 Z213 1),Z3679,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1218,Z5644,Z1218,Z1218⟩,Z2056,Z2787⟩,⟨⟨Z389,Z3880,Z389,Z389⟩,⟨Z1348,(R (R (R Z6598 u30 30) u64 64) u128 128),Z1348,Z1348⟩,(R u43 Z2218 43),Z2962⟩,⟨⟨Z755,(R (R Z4986 u12 12) u76 76),Z755,Z755⟩,⟨(R u87 Z1618 87),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u109 Z2363 109),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3506,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),Z5267,(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨Z1955,(R (R Z7807 u64 64) u128 128),Z1955,Z1955⟩,Z2671⟩,⟨⟨(R u86 Z285 86),Z3756,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u87 Z1234 87),(R (R Z5678 u27 27) u91 91),(R u87 Z1234 87),(R u87 Z1234 87)⟩,Z2078,(R u87 Z2822 87)⟩,⟨⟨(R u65 Z437 65),(R (R Z4747 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1437 u12 12) u27 27),(R (R Z6828 u64 64) u128 128),(R (R Z1437 u12 12) u27 27),(R (R Z1437 u12 12) u27 27)⟩,Z2242,Z2989⟩,⟨⟨Z883,(R (R Z5002 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1673 u128 128),(R Z7384 u16 16),(R Z1673 u128 128),(R Z1673 u128 128)⟩,(R Z2482 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3583,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1136 86),Z5377,(R u86 Z1136 86),(R u86 Z1136 86)⟩,Z1990,(R u113 Z2708 113)⟩,⟨⟨Z330,Z3800,Z330,Z330⟩,⟨Z1286,(R (R Z5696 u27 27) u91 91),Z1286,Z1286⟩,Z2094,Z2853⟩,⟨⟨(R Z510 u78 78),Z4875,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1510,(R (R Z7059 u16 16) u30 30),Z1510,Z1510⟩,(R u45 Z2309 45),(R u107 Z3033 107)⟩,⟨⟨(R (R Z960 u17 17) u27 27),(R (R Z5023 u12 12) u76 76),(R (R Z960 u17 17) u27 27),(R (R Z960 u17 17) u27 27)⟩,⟨(R Z1779 u97 97),(R Z7444 u30 30),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u49 Z2523 49),Z3323⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3635,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u87 Z1185 87),(R (R Z5591 u27 27) u91 91),(R u87 Z1185 87),(R u87 Z1185 87)⟩,Z2025,Z2762⟩,⟨⟨Z359,Z3858,Z359,Z359⟩,⟨Z1323,Z5801,Z1323,Z1323⟩,Z2176,(R Z2891 u128 128)⟩,⟨⟨(R u109 Z663 109),(R (R Z4939 u12 12) u76 76),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u86 Z1563 86),(R (R Z7286 u64 64) u128 128),(R u86 Z1563 86),(R u86 Z1563 86)⟩,Z2329,(R Z3100 u128 128)⟩,⟨⟨Z999,(R (R Z5043 u12 12) u76 76),Z999,Z999⟩,⟨Z1858,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1858,Z1858⟩,(R u113 Z2557 113),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3465,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1028,Z5246,Z1028,Z1028⟩,⟨(R u45 Z1904 45),Z7754,(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2648⟩,⟨⟨(R u65 Z227 65),Z3684,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R Z5654 u27 27) u91 91),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,Z2060,Z2793⟩,⟨⟨Z394,Z3884,Z394,Z394⟩,⟨Z1354,(R Z6722 u30 30),Z1354,Z1354⟩,(R u43 Z2224 43),Z2970⟩,⟨⟨Z773,(R (R Z4990 u12 12) u76 76),Z773,Z773⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z7361 u16 16) u64 64) u128 128),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3158⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3524,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u86 Z1076 86),Z5311,(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1964,(R (R Z7842 u64 64) u128 128),Z1964,Z1964⟩,Z2675⟩,⟨⟨(R Z295 u78 78),Z3761,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u86 Z1238 86),(R (R Z5682 u27 27) u91 91),(R u86 Z1238 86),(R u86 Z1238 86)⟩,Z2082,Z2830⟩,⟨⟨Z459,(R (R Z4787 u27 27) u91 91),Z459,Z459⟩,⟨Z1457,(R (R (R Z6855 u30 30) u64 64) u128 128),Z1457,Z1457⟩,(R u43 Z2247 43),Z2993⟩,⟨⟨(R (R Z908 u17 17) u22 22),(R (R Z5006 u12 12) u76 76),(R (R Z908 u17 17) u22 22),(R (R Z908 u17 17) u22 22)⟩,⟨Z1731,(R Z7389 u16 16),Z1731,Z1731⟩,(R Z2486 u128 128),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3595,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u86 Z1144 86),Z5388,(R u86 Z1144 86),(R u86 Z1144 86)⟩,Z1994,(R u113 Z2718 113)⟩,⟨⟨(R u87 Z334 87),Z3816,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1302 u81 81) u91 91),(R (R Z5701 u27 27) u91 91),(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,Z2098,(R Z2864 u64 64)⟩,⟨⟨(R u43 Z530 43),(R (R Z4921 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1516,(R (R Z7151 u64 64) u128 128),Z1516,Z1516⟩,(R u109 Z2314 109),Z3052⟩,⟨⟨(R u87 Z981 87),(R (R Z5027 u12 12) u76 76),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u43 Z1789 43),(R Z7459 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2528 49),Z3328⟩⟩,⟨⟨⟨Z180,Z3652,Z180,Z180⟩,⟨(R u87 Z1189 87),Z5599,(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2043,(R u86 Z2770 86)⟩,⟨⟨Z366,Z3862,Z366,Z366⟩,⟨Z1334,Z5819,Z1334,Z1334⟩,Z2201,(R u113 Z2924 113)⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4947 u12 12) u76 76),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1576,(R Z7301 u16 16),Z1576,Z1576⟩,(R u45 (R u14 Z2333 14) 45),(R Z3104 u128 128)⟩,⟨⟨Z1003,(R (R Z5047 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1875,(R Z7654 u30 30),Z1875,Z1875⟩,(R u49 Z2579 49),Z3397⟩⟩⟩,⟨⟨⟨⟨Z35,Z3491,Z35,Z35⟩,⟨Z1035,(R (R Z5250 u27 27) u91 91),Z1035,Z1035⟩,⟨(R u109 Z1924 109),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2660⟩,⟨⟨Z247,Z3710,Z247,Z247⟩,⟨(R Z1226 u23 23),(R (R Z5658 u27 27) u91 91),(R Z1226 u23 23),(R Z1226 u23 23)⟩,Z2064,(R Z2810 u23 23)⟩,⟨⟨Z400,(R (R Z4735 u12 12) u76 76),Z400,Z400⟩,⟨Z1358,Z6781,Z1358,Z1358⟩,(R u107 Z2230 107),Z2978⟩,⟨⟨Z811,(R (R (R (R Z4994 u12 12) u27 27) u76 76) u91 91),Z811,Z811⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7366 u16 16) u30 30),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u109 (R u107 Z2421 107) 109),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3547,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1124 86),(R (R Z5354 u27 27) u91 91),(R u86 Z1124 86),(R u86 Z1124 86)⟩,Z1972,Z2679⟩,⟨⟨Z309,Z3765,Z309,Z309⟩,⟨(R u86 Z1242 86),(R (R Z5687 u27 27) u91 91),(R u86 Z1242 86),(R u86 Z1242 86)⟩,Z2086,Z2840⟩,⟨⟨(R u14 Z477 14),(R (R Z4826 u27 27) u91 91),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R (R Z1464 u76 76) u91 91),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,(R u107 Z2270 107),Z2997⟩,⟨⟨Z923,(R (R Z5010 u12 12) u76 76),Z923,Z923⟩,⟨(R Z1755 u33 33),Z7399,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z1175 87),Z5408,(R u87 Z1175 87),(R u87 Z1175 87)⟩,Z2006,Z2731⟩,⟨⟨(R u87 Z342 87),Z3825,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1309,Z5764,Z1309,Z1309⟩,(R u45 (R u43 Z2103 43) 45),Z2869⟩,⟨⟨Z618,(R (R Z4928 u12 12) u76 76),Z618,Z618⟩,⟨(R u86 Z1547 86),Z7209,(R u86 Z1547 86),(R u86 Z1547 86)⟩,(R u109 Z2319 109),(R Z3075 u64 64)⟩,⟨⟨Z991,(R (R Z5034 u12 12) u76 76),Z991,Z991⟩,⟨(R u107 Z1819 107),(R (R Z7511 u64 64) u128 128),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2549 113),Z3353⟩⟩,⟨⟨⟨Z190,Z3658,Z190,Z190⟩,⟨(R u87 Z1193 87),Z5605,(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2048,Z2774⟩,⟨⟨(R Z377 u16 16),Z3868,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1338,Z5863,Z1338,Z1338⟩,Z2205,Z2946⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z4951 u12 12) u76 76),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1601,(R (R Z7323 u16 16) u30 30),Z1601,Z1601⟩,(R u45 Z2337 45),(R u45 Z3115 45)⟩,⟨⟨Z1007,(R (R Z5052 u12 12) u76 76),Z1007,Z1007⟩,⟨Z1880,Z7663,Z1880,Z1880⟩,(R u113 Z2604 113),Z3415⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3498,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1040,(R (R Z5255 u27 27) u91 91),Z1040,Z1040⟩,⟨(R Z1939 u97 97),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2666⟩,⟨⟨(R Z270 u22 22),Z3716,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u87 (R u86 Z1230 86) 87),(R (R Z5664 u27 27) u91 91),(R u87 (R u86 Z1230 86) 87),(R u87 (R u86 Z1230 86) 87)⟩,Z2068,Z2818⟩,⟨⟨Z406,(R (R Z4742 u12 12) u76 76),Z406,Z406⟩,⟨Z1426,Z6801,Z1426,Z1426⟩,(R u107 Z2238 107),Z2985⟩,⟨⟨(R (R Z824 u76 76) u78 78),(R (R (R (R Z4998 u12 12) u27 27) u76 76) u91 91),(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1663,(R (R (R Z7376 u16 16) u64 64) u128 128),Z1663,Z1663⟩,(R (R Z2458 u16 16) u64 64),(R Z3206 u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3560,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1131 86),(R (R Z5360 u27 27) u91 91),(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z1982,(R u49 Z2688 49)⟩,⟨⟨(R Z323 u23 23),Z3793,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1246,(R (R Z5691 u27 27) u91 91),Z1246,Z1246⟩,Z2090,Z2846⟩,⟨⟨Z505,(R (R Z4844 u27 27) u91 91),Z505,Z505⟩,⟨(R Z1490 u30 30),(R Z7003 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u107 Z2276 107),(R u43 Z3011 43)⟩,⟨⟨(R Z933 u81 81),(R (R Z5018 u12 12) u76 76),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1771,Z7424,Z1771,Z1771⟩,(R u113 Z2511 113),Z3263⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3619,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u87 Z1180 87),Z5416,(R u87 Z1180 87),(R u87 Z1180 87)⟩,Z2018,Z2748⟩,⟨⟨Z348,Z3830,Z348,Z348⟩,⟨Z1316,Z5791,Z1316,Z1316⟩,(R u109 (R u107 Z2140 107) 109),Z2885⟩,⟨⟨(R u45 Z634 45),(R (R Z4933 u12 12) u76 76),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u86 Z1554 86),(R (R Z7256 u64 64) u128 128),(R u86 Z1554 86),(R u86 Z1554 86)⟩,(R u109 Z2325 109),Z3087⟩,⟨⟨Z995,(R (R Z5039 u12 12) u76 76),Z995,Z995⟩,⟨Z1837,(R Z7533 u30 30),Z1837,Z1837⟩,(R u113 Z2553 113),Z3373⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3672,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u87 Z1197 87),Z5638,(R u87 Z1197 87),(R u87 Z1197 87)⟩,Z2052,(R u86 Z2778 86)⟩,⟨⟨Z383,Z3876,Z383,Z383⟩,⟨Z1342,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1342,Z1342⟩,(R u43 Z2213 43),Z2953⟩,⟨⟨(R Z747 u16 16),(R (R Z4982 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1608,(R Z7337 u16 16),Z1608,Z1608⟩,(R u109 Z2357 109),(R u109 Z3137 109)⟩,⟨⟨Z1017,(R (R Z5056 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1884,Z7673,Z1884,Z1884⟩,(R u113 Z2616 113),Z3452⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24014 ok24014)
