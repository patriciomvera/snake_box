import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s35326 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457325) (lf 855760899175546892) (lf 57349)) (node (lf 123705863954577) (lf 819734300642869264) (lf 8560090984400371990570) (lf 123705863954577)) (node (lf 69823216607263) (lf 105564391079976) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852597349) (lf 1098994316951322636) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605869320014209030) (lf 3440993) (lf 792721505279934484) (lf 79791760605869320014209030)) (node (lf 31339370061833) (lf 83565971079192) (lf 8707908134668730171440) (lf 31339370061833)) (node (lf 128106595147913) (lf 1008922871206674476) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726059) (lf 1098994318964588586) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394254614662) (lf 1335324) (lf 855777398426681386) (lf 927828394254614662)) (node (lf 61026049810471) (lf 3892674588) (lf 61026049810471) (lf 61026049810471)) (node (lf 62128917192721) (lf 12885426234) (lf 62128917192721) (lf 62128917192721)) (node (lf 13724918087124272316500) (lf 747685508200841224) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10268893331) (lf 16644333688) (lf 8707655926492527198244) (lf 10268893331)) (node (lf 105015642841239) (lf 92369580261406) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 136347495825466) (lf 15101272265) (lf 15101272265)) (node (lf 9408965512754617893054) (lf 6936615359831718608908) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1335435) (lf 3359035) (lf 8560172032700990390284) (lf 1335435)) (node (lf 417827) (lf 9664151568) (lf 9002857878166480322602) (lf 417827)) (node (lf 4362543153) (lf 9371846801737359360040) (lf 4362543153) (lf 4362543153)) (node (lf 16443547845) (lf 122606553661476) (lf 16443547845) (lf 16443547845))) (node (node (lf 7379454317793767399558) (lf 3457393) (lf 765693304271880212) (lf 7379454317793767399558)) (node (lf 8560081976655523119240) (lf 100065759117336) (lf 9002866889763781591090) (lf 8560081976655523119240)) (node (lf 1925323) (lf 15033172014) (lf 1925323) (lf 1925323)) (node (lf 1941733) (lf 1071979318672736304) (lf 1941733) (lf 1941733))) (node (node (lf 79724190736521) (lf 11275624488) (lf 846774597218435122) (lf 79724190736521)) (node (lf 26941189333009) (lf 139646432821276) (lf 26941189333009) (lf 26941189333009)) (node (lf 1990867) (lf 116561655005256) (lf 1990867) (lf 1990867)) (node (lf 16712130743) (lf 8560027915313891016712) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560988168) (lf 1008911880586788928) (lf 8707709969688055742500) (lf 10330573028832560988168)) (node (lf 66524279136281) (lf 954849988058660894) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728715) (lf 9150593972437638709312) (lf 1728715) (lf 1728715)) (node (lf 3285391) (lf 882793497290637324) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1071944681774759950) (lf 11074084997)) (node (lf 125355399856260) (lf 9150449830861283524624) (lf 801737494453698608) (lf 125355399856260)) (node (lf 1663171) (lf 136347495284780) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 1004396186398179364) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624500363) (lf 3539327) (lf 8781496937186935144468) (lf 13624500363)) (node (lf 33538393350187) (lf 7600923333064909127704) (lf 8560145037491505184828) (lf 33538393350187)) (node (lf 129755929673868) (lf 927847081589604398) (lf 129755929673868) (lf 129755929673868)) (node (lf 131407344877774) (lf 1062972120223285308) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 97317584773257) (lf 10939662380) (lf 936856485370658884) (lf 97317584773257)) (node (lf 91882494582086001678942224) (lf 123151745237020) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 581655) (lf 139653010145376) (lf 581655) (lf 581655)) (node (lf 136905708437720) (lf 6936768480020026228744) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3959676955) (lf 136352529055856) (lf 792724797640802342) (lf 3959676955)) (node (lf 94905178124558541550665770) (lf 9150404802561591132190) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 2089183) (lf 9371900865823608832078) (lf 2089183) (lf 2089183)) (node (lf 3178773) (lf 6494001588452941152268) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 6936777490517815869454) (lf 10134610055)) (node (lf 26940786663461) (lf 954846689523630104) (lf 7231970450385677025328) (lf 26940786663461)) (node (lf 15503794375) (lf 1116992771199516716) (lf 15503794375) (lf 15503794375)) (node (lf 128108474212521) (lf 1004406082137194534) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 81604190059559036492267526) (lf 107212584632344) (lf 1071946882005975076) (lf 81604190059559036492267526)) (node (lf 59927477723173) (lf 10603446300) (lf 8781713133058793504830) (lf 59927477723173)) (node (lf 131405532684431) (lf 1117009263874179118) (lf 131405532684431) (lf 131405532684431)) (node (lf 7584194641) (lf 7231754255613330292744) (lf 7584194641) (lf 7584194641))) (node (node (lf 7748434236364146507923) (lf 139651063988270) (lf 8707610890496253411364) (lf 7748434236364146507923)) (node (lf 133602945163411) (lf 954876376337989660) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002143725928598) (lf 954868679756480570) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16779215084) (lf 8707709954294892953608) (lf 16779215084) (lf 16779215084))) (node (node (lf 88521357615247) (lf 86871082516496) (lf 8707709970787567370278) (lf 88521357615247)) (node (lf 69823350956091) (lf 9150539910550412492830) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925349) (lf 122604673761288) (lf 1925349) (lf 1925349)) (node (lf 3490079) (lf 6567833600744187363340) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 7231970430594467725324) (lf 155659)) (node (lf 123708011454617) (lf 1116971880478507024) (lf 855777391849963562) (lf 123708011454617)) (node (lf 140200551833759) (lf 123156577386536) (lf 140200551833759) (lf 140200551833759)) (node (lf 7315693637) (lf 1004399483456716814) (lf 7315693637) (lf 7315693637))) (node (node (lf 110511187370119) (lf 3162467) (lf 855771900063236116) (lf 110511187370119)) (node (lf 97318121824421) (lf 954846689523761176) (lf 9003083061446384140336) (lf 97318121824421)) (node (lf 128106595131529) (lf 123152819290156) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 122607358115888) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898509) (lf 107215269134364) (lf 1062942981286101034) (lf 44531361898509)) (node (lf 34637770711055) (lf 123151745122332) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027448465) (lf 15033172026) (lf 14027448465) (lf 14027448465)) (node (lf 16712114405) (lf 846764700003172360) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 17047249022) (lf 7010564478907416199204) (lf 10671546515)) (node (lf 105015642742935) (lf 86865311268894) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564270233) (lf 8265042170506912530496) (lf 14564270233) (lf 14564270233)) (node (lf 8523751521) (lf 720657313635139596) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8707908114877520871436) (lf 7158066364012550996100)) (node (lf 1466531) (lf 9664593936) (lf 8781505956480817807402) (lf 1466531)) (node (lf 106115691323553) (lf 1008898683024703528) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 122607358967856) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3277173) (lf 6936768486617095995412) (lf 2885787659)) (node (lf 1400875) (lf 113259898847256) (lf 9003074055346641010738) (lf 1400875)) (node (lf 15906513099) (lf 100059450884142) (lf 15906513099) (lf 15906513099)) (node (lf 69826572574799) (lf 1062965522482430002) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 88520417992841) (lf 92369916395560) (lf 103364830920760) (lf 88520417992841)) (node (lf 35737416605737) (lf 13422362652) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 139651399532616) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783927) (lf 7674593206973476683784) (lf 17114783927) (lf 17114783927))) (node (node (lf 88520954912905) (lf 1116998271643877440) (lf 8707718976887310499876) (lf 88520954912905)) (node (lf 66524279021593) (lf 100066161770526) (lf 66524279021593) (lf 66524279021593)) (node (lf 1663131) (lf 9372062987713613070400) (lf 1663131) (lf 1663131)) (node (lf 3547567) (lf 6125057699778824273932) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221601413) (lf 3227975) (lf 7010501416418004992014) (lf 13221601413)) (node (lf 88858040197222780681601030) (lf 9371846788543219826704) (lf 8707664940288851722288) (lf 88858040197222780681601030)) (node (lf 97926681115941660810297348) (lf 13422362668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 122606552809508) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 15944059559941) (lf 878288798419763216) (lf 8560226080294565445652) (lf 15944059559941)) (node (lf 24741897609229) (lf 9371810764144247308312) (lf 7674728343549600366652) (lf 24741897609229)) (node (lf 61028331806735) (lf 1116998268757737518) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211053) (lf 1071979319612260414) (lf 7584211053) (lf 7584211053))) (node (node (lf 6493974569610265067656) (lf 1335342) (lf 1044949473497514064) (lf 6493974569610265067656)) (node (lf 105564995911824) (lf 927847081589604380) (lf 105564995911824) (lf 105564995911824)) (node (lf 1777863) (lf 864791188308705334) (lf 1777863) (lf 1777863)) (node (lf 2056315) (lf 8560081958509419560968) (lf 2056315) (lf 2056315))) (node (node (lf 33537050976269) (lf 684626311284719632) (lf 8707655927592038826022) (lf 33537050976269)) (node (lf 1548349) (lf 86868935262238) (lf 1548349) (lf 1548349)) (node (lf 123709622460577) (lf 9371954912317672259668) (lf 123709622460577) (lf 123709622460577)) (node (lf 3473689) (lf 8707610877302113878028) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 7010609502809062080526) (lf 13356032135)) (node (lf 31339370061863) (lf 711652307095502872) (lf 8781496952580097933360) (lf 31339370061863)) (node (lf 8486430125394151096454) (lf 123151745237036) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1049465172316979368) (lf 950357389318963242) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81605370723245044522893318) (lf 900827138058944536) (lf 91270202982438) (lf 81605370723245044522893318)) (node (lf 26941189349415) (lf 86868935032860) (lf 8707908145663846449220) (lf 26941189349415)) (node (lf 8781650092566125265038) (lf 1144037459110920238) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584161841) (lf 6272532570977943535624) (lf 7584161841) (lf 7584161841))) (node (node (lf 117108257235091) (lf 1597498) (lf 6936741473815424745508) (lf 117108257235091)) (node (lf 133052920774802) (lf 1144027563506122780) (lf 133052920774802) (lf 133052920774802)) (node (lf 8120901717) (lf 1008916274136809530) (lf 8120901717) (lf 8120901717)) (node (lf 16376496316) (lf 8781505937789120135176) (lf 16376496316) (lf 16376496316))) (node (node (lf 105014032031895) (lf 711647913478176784) (lf 792726996664057898) (lf 105014032031895)) (node (lf 35738356146207) (lf 1144001175227334686) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925351) (lf 950340894631034892) (lf 1925351) (lf 1925351)) (node (lf 3227941) (lf 7231916387398939181068) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3326259) (lf 8781496932788888633356) (lf 1204357)) (node (lf 1008911880453079192) (lf 79168729890832) (lf 1071950177184972842) (lf 1008911880453079192)) (node (lf 139650863194270) (lf 7379562412976084877352) (lf 139650863194270) (lf 139650863194270)) (node (lf 6778560549) (lf 116009215361044) (lf 6778560549) (lf 6778560549))) (node (node (lf 92919001391241) (lf 3309929) (lf 1071944682177413140) (lf 92919001391241)) (node (lf 128104984289447) (lf 1143997876691894296) (lf 1062947375842525234) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 139646433361964) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722662957) (lf 1004406082808283184) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 26939175837705) (lf 136352529055772) (lf 846773497706807344) (lf 26939175837705)) (node (lf 91277957943850287122169894) (lf 376860) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206729) (lf 109964048269376) (lf 15101206729) (lf 15101206729)) (node (lf 1117027414004498644) (lf 1062937482117349384) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282159239) (lf 1144014371850010678) (lf 855774093315080228) (lf 12282159239)) (node (lf 1107986125593821334) (lf 1008893184392396830) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 761883) (lf 8265069192104676802624) (lf 761883) (lf 761883)) (node (lf 8121098305) (lf 7010429357724455305228) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 747685508603494414) (lf 2483101701)) (node (lf 10773348923201055662114) (lf 9371765723749927010320) (lf 8560226092389193351210) (lf 10773348923201055662114)) (node (lf 869299194305052832) (lf 9372062974519473537064) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16040927463) (lf 122608298491966) (lf 16040927463) (lf 16040927463))) (node (node (lf 9597722763) (lf 3187075) (lf 8781442893991406600212) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 136349643374616) (lf 1044938474622779448) (lf 90068884478223274941366282)) (node (lf 15906463885) (lf 1116992771199516718) (lf 15906463885) (lf 15906463885)) (node (lf 110621361578709332567834670) (lf 116011227922488) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 114909770817679) (lf 10939121708) (lf 129753110380600) (lf 114909770817679)) (node (lf 62126769446957) (lf 917532) (lf 62126769446957) (lf 62126769446957)) (node (lf 134704470204565) (lf 136353267253326) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131113) (lf 7010528434717234380808) (lf 8121131113) (lf 8121131113))) (node (node (lf 720660063086346376) (lf 1144024269602144328) (lf 8781695104366632828964) (lf 720660063086346376)) (node (lf 94300641436780481776779288) (lf 116558836432926) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 6510321693) (lf 9150539933640156676168) (lf 6510321693) (lf 6510321693)) (node (lf 3326217) (lf 738667308461096972) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1105927) (lf 3457353) (lf 6936741461720796839950) (lf 1105927)) (node (lf 100616656707719) (lf 9150593946049359642640) (lf 855780690384846896) (lf 100616656707719)) (node (lf 125908377215173) (lf 917548) (lf 125908377215173) (lf 125908377215173)) (node (lf 108807456308923179341512744) (lf 1004407181514620964) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731940485) (lf 10939924496) (lf 801730904363253796) (lf 9731940485)) (node (lf 59926403964941) (lf 8265096191712208519192) (lf 8560226102284798001212) (lf 59926403964941)) (node (lf 100949364644900102929432590) (lf 109958679560238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129856913489) (lf 1062977069569114216) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 107215269134382) (lf 1099005863165591656) (lf 1204243)) (node (lf 105564995911824) (lf 1116998268757737500) (lf 105564995911824) (lf 105564995911824)) (node (lf 2023635) (lf 7822284278442500816950) (lf 2023635) (lf 2023635)) (node (lf 2056435) (lf 7010564463514253410312) (lf 2056435) (lf 2056435))) (node (node (lf 10478164998020038606860) (lf 79167924437008) (lf 8560090982201348735014) (lf 10478164998020038606860)) (node (lf 35738221912093) (lf 7600923336363444011038) (lf 35738221912093) (lf 35738221912093)) (node (lf 123709957996704) (lf 1117015860944175200) (lf 123709957996704) (lf 123709957996704)) (node (lf 3440925) (lf 6936741460621285212172) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 8707709957593427836942) (lf 22541666230281)) (node (lf 57728185999399) (lf 7822131139562495524888) (lf 8707718983484380266544) (lf 57728185999399)) (node (lf 57729796874309) (lf 954873077803057196) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 1004406082405629994) (lf 7449976939) (lf 7449976939))) (node (node (lf 113809185431687) (lf 954870333587488792) (lf 1044926383753330726) (lf 113809185431687)) (node (lf 34637904994343) (lf 864783491727163420) (lf 34637904994343) (lf 34637904994343)) (node (lf 62127843434569) (lf 12214288438) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852679219) (lf 7674485120582419595272) (lf 7852679219) (lf 7852679219))) (node (node (lf 954846693886673028) (lf 14228414548) (lf 8707628904894762926116) (lf 954846693886673028)) (node (lf 31339772796967) (lf 1144030862041055260) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 113257214492730) (lf 6510288921) (lf 6510288921)) (node (lf 8523735103) (lf 8707800026287440527368) (lf 8523735103) (lf 8523735103))) (node (node (lf 8191210140627843104918) (lf 92368640737296) (lf 7674638261661448142890) (lf 8191210140627843104918)) (node (lf 34638576148511) (lf 11274666024) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990891) (lf 1004399483322499084) (lf 1990891) (lf 1990891)) (node (lf 3162407) (lf 8781442889593360089100) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1204359) (lf 3211577) (lf 8707718963693170966540) (lf 1204359)) (node (lf 1335331) (lf 79172353769488) (lf 7674692304856976687146) (lf 1335331)) (node (lf 4362592317) (lf 9150449844055423057960) (lf 4362592317) (lf 4362592317)) (node (lf 15638241445) (lf 950356288330924052) (lf 15638241445) (lf 15638241445))) (node (node (lf 6198790635083801870468) (lf 3162479) (lf 6494001592850987663380) (lf 6198790635083801870468)) (node (lf 128104447385737) (lf 954846689523777560) (lf 8781496953679609561138) (lf 128104447385737)) (node (lf 8560262142083443753096) (lf 12885426222) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639371844329750572) (lf 1044957720908464176) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 10035389073414974177288) (lf 954870333990141982) (lf 1062946279820984368) (lf 10035389073414974177288)) (node (lf 26941189365801) (lf 113254932529180) (lf 26941189365801) (lf 26941189365801)) (node (lf 1008921229322158224) (lf 12885819456) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8523800631) (lf 6493992579054663139336) (lf 8523800631) (lf 8523800631))) (node (node (lf 31337759285257) (lf 10939662394) (lf 7010609514903689986084) (lf 31337759285257)) (node (lf 35737953558553) (lf 10603577374) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007643) (lf 954868681635692608) (lf 1007643) (lf 1007643)) (node (lf 3162371) (lf 792721504743063564) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 846764700405825550) (lf 4630683653)) (node (lf 125905424130181) (lf 7379562399781945344016) (lf 8781695107665167712298) (lf 125905424130181)) (node (lf 581699) (lf 105557411610668) (lf 581699) (lf 581699)) (node (lf 16577847527) (lf 129757338665068) (lf 16577847527) (lf 16577847527))) (node (node (lf 10403045515) (lf 3383707) (lf 7010609506107596963860) (lf 10403045515)) (node (lf 128654337392778) (lf 954846689523875864) (lf 1062953972912341048) (lf 128654337392778)) (node (lf 15906414733) (lf 7516667950) (lf 15906414733) (lf 15906414733)) (node (lf 140203773485263) (lf 950367286131720252) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114908697043081) (lf 10939220012) (lf 1044938478381236284) (lf 114908697043081)) (node (lf 62125695639569) (lf 864791188308672540) (lf 62125695639569) (lf 62125695639569)) (node (lf 9002984002601856041108) (lf 136353669906516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775554793) (lf 8707628889501600137224) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 972865490711117960) (lf 1144030866671910996) (lf 765703199876530214) (lf 972865490711117960)) (node (lf 33539064487979) (lf 139648580960286) (lf 33539064487979) (lf 33539064487979)) (node (lf 1040479) (lf 1144024264971518024) (lf 1040479) (lf 1040479)) (node (lf 3408145) (lf 7674584201973245181964) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2617368583) (lf 3440975) (lf 7010555459613533536270) (lf 2617368583)) (node (lf 1035920284480454790) (lf 9372062961325334003728) (lf 1062946276330897456) (lf 1035920284480454790)) (node (lf 1630279) (lf 900819985864507436) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 950352991003951142) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 43432789811215) (lf 1144021517400522768) (lf 882795697656070180) (lf 43432789811215)) (node (lf 33538393350157) (lf 1008889886931681304) (lf 8781695117560772362300) (lf 33538393350157)) (node (lf 114912858267791) (lf 113257214492718) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856716849) (lf 6272523563778688778248) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 10939662382) (lf 6494001601647080685604) (lf 10403094675)) (node (lf 11289668611578869858322) (lf 1008916274136809500) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1826967) (lf 9150539923744552026166) (lf 1826967) (lf 1826967)) (node (lf 16846332141) (lf 7010609499510527197192) (lf 16846332141) (lf 16846332141))) (node (node (lf 10551960982613777399830) (lf 79172353622032) (lf 7010609516003201613862) (lf 10551960982613777399830)) (node (lf 1564735) (lf 7822320294045380313118) (lf 1564735) (lf 1564735)) (node (lf 876647) (lf 116009215262728) (lf 876647) (lf 876647)) (node (lf 3359007) (lf 8560054939110678544396) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79790579942186610048679940) (lf 3539291) (lf 8781587005880947834894) (lf 79790579942186610048679940)) (node (lf 57727649128485) (lf 92369177608216) (lf 8560172052492199690288) (lf 57727649128485)) (node (lf 99135164195684672269221896) (lf 1144024264971190316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7181262891) (lf 950373881993625642) (lf 7181262891) (lf 7181262891))) (node (node (lf 7600770206283894702214) (lf 1144021517937393688) (lf 792727003643379754) (lf 7600770206283894702214)) (node (lf 61027123601455) (lf 1144006672784883740) (lf 61027123601455) (lf 61027123601455)) (node (lf 62127843434513) (lf 123157516910646) (lf 62127843434513) (lf 62127843434513)) (node (lf 16846315699) (lf 7010429355525432049672) (lf 16846315699) (lf 16846315699))) (node (node (lf 1677910035) (lf 917539) (lf 6936768495413189017636) (lf 1677910035)) (node (lf 34638307680295) (lf 136347495825436) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 1144030862041055290) (lf 15101272277) (lf 15101272277)) (node (lf 1148555360443678942) (lf 720654015100207116) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88521357598865) (lf 756683909751963664) (lf 9002803834970951778346) (lf 88521357598865)) (node (lf 69823216705567) (lf 1116985074618056744) (lf 69823216705567) (lf 69823216705567)) (node (lf 1597603) (lf 1004406080392364044) (lf 1597603) (lf 1597603)) (node (lf 3309863) (lf 7010564465713276665868) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 1062926485121597452) (lf 90117)) (node (lf 123708011454623) (lf 79168729874448) (lf 8707664936990316838954) (lf 123708011454623)) (node (lf 106115691372703) (lf 109962437656616) (lf 106115691372703) (lf 106115691372703)) (node (lf 7047258181) (lf 116009215311886) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869320014209028) (lf 3473761) (lf 801728704534691860) (lf 79791760605869320014209028)) (node (lf 57728186064937) (lf 10200907800) (lf 9003056039848619868208) (lf 57728186064937)) (node (lf 114912455598217) (lf 116555749425196) (lf 114912455598217) (lf 114912455598217)) (node (lf 16846282987) (lf 950357389721616432) (lf 16846282987) (lf 16846282987))) (node (node (lf 1187857) (lf 1597468) (lf 882798996190953514) (lf 1187857)) (node (lf 34637770743823) (lf 109955994976284) (lf 34637770743823) (lf 34637770743823)) (node (lf 12396716465226540187664) (lf 13422362682) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1675403390463279188) (lf 765699906710355976) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 10671562903) (lf 16644595832) (lf 8781442902787499622436) (lf 10671562903)) (node (lf 135802505322675) (lf 756691606333358110) (lf 135802505322675) (lf 135802505322675)) (node (lf 16711950553) (lf 139646433361978) (lf 16711950553) (lf 16711950553)) (node (lf 8523817073) (lf 7674485122781442850828) (lf 8523817073) (lf 8523817073)))) (node (node (node (lf 1597579) (lf 3391803) (lf 8560226075896518934540) (lf 1597579)) (node (lf 1351843) (lf 105562780467216) (lf 7674701312056231444522) (lf 1351843)) (node (lf 11806208975238779568176) (lf 9371873823335123632168) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 16443547813) (lf 116009886548010) (lf 16443547813) (lf 16443547813))) (node (node (lf 7379454317793767399556) (lf 3482023) (lf 6936741465019331723284) (lf 7379454317793767399556)) (node (lf 1044928033423917192) (lf 10201022488) (lf 8707908135768241799218) (lf 1044928033423917192)) (node (lf 1663115) (lf 917550) (lf 1663115) (lf 1663115)) (node (lf 1957999) (lf 1098994319367241776) (lf 1957999) (lf 1957999))) (node (node (lf 88520417992845) (lf 819747502097350696) (lf 855781796473192498) (lf 88520417992845)) (node (lf 35737416622097) (lf 12214255644) (lf 35737416622097) (lf 35737416622097)) (node (lf 1728659) (lf 123158724870216) (lf 1728659) (lf 1728659)) (node (lf 17114783987) (lf 8707601867903835865096) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560971784) (lf 1008913531800387648) (lf 8781496945983028166692) (lf 10330573028832560971784)) (node (lf 35737953443865) (lf 86868935163934) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 9371954901322555981888) (lf 2056403) (lf 2056403)) (node (lf 3293443) (lf 1044923083876270092) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 6272631653468280750094) (lf 13221568645)) (node (lf 1368103) (lf 9371810759746200797200) (lf 6936777509209513541680) (lf 1368103)) (node (lf 1613893) (lf 12214255660) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266164902) (lf 950356289404665892) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1155085) (lf 3178881) (lf 7231979442191768993812) (lf 1155085)) (node (lf 26941055131661) (lf 7822284261949826400280) (lf 8707718990081450033212) (lf 26941055131661)) (node (lf 129756332327052) (lf 954868679756480558) (lf 129756332327052) (lf 129756332327052)) (node (lf 139654017663182) (lf 1098994320172548156) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 114909770817673) (lf 13087146028) (lf 1044942876427747396) (lf 114909770817673)) (node (lf 91882494649641645491159056) (lf 136347495383068) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038938879508502) (lf 16643981424) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1121531563521933528) (lf 7010555456314998652936) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10671579283) (lf 139648916504688) (lf 6936768496512700645414) (lf 10671579283)) (node (lf 94905178124558541550665754) (lf 9371765731446508404766) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826975) (lf 1117005965339525198) (lf 1826975) (lf 1826975)) (node (lf 3375385) (lf 747674507715854348) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 8560090969007209201678) (lf 11208351879)) (node (lf 31338833174565) (lf 83570400133144) (lf 7674692308155511570480) (lf 31338833174565)) (node (lf 13490512007) (lf 1144014369366392876) (lf 13490512007) (lf 13490512007)) (node (lf 136904835670185) (lf 1004407181648838694) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 81605370723237347941498886) (lf 10939990040) (lf 1098968479770247204) (lf 81605370723237347941498886)) (node (lf 59926403915789) (lf 86865311154204) (lf 9003074061943710777406) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 1144030862041055278) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194609) (lf 7674476113383164837896) (lf 7584194609) (lf 7584194609))) (node (node (lf 1220629) (lf 12215148598) (lf 6494019616045590200356) (lf 1220629)) (node (lf 100067571941522) (lf 1008919572671741980) (lf 100067571941522) (lf 100067571941522)) (node (lf 1777753) (lf 1144019866924613690) (lf 1777753) (lf 1777753)) (node (lf 16779215036) (lf 8781496930589865377800) (lf 16779215036) (lf 16779215036))) (node (node (lf 105014166282395) (lf 6715326490739862650896) (lf 8781496947082539794470) (lf 105014166282395)) (node (lf 35738356211759) (lf 9371900839435329765406) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990885) (lf 950362884595482632) (lf 1990885) (lf 1990885)) (node (lf 3522847) (lf 792710503989641228) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244337) (lf 7674692288364302270476) (lf 77978150488493595035746308)) (node (lf 123708011454609) (lf 1143993478645383184) (lf 882798990016839722) (lf 123708011454609)) (node (lf 105565935550622) (lf 11275206696) (lf 105565935550622) (lf 105565935550622)) (node (lf 7315693605) (lf 950362884998135822) (lf 7315693605) (lf 7315693605))) (node (node (lf 110512261111943) (lf 3178857) (lf 882793497827508244) (lf 110512261111943)) (node (lf 92919941079177) (lf 1008889885857513496) (lf 855781789896474674) (lf 92919941079177)) (node (lf 128107668971721) (lf 1117015860944044076) (lf 128107668971721) (lf 128107668971721)) (node (lf 15772246187) (lf 846773492539424816) (lf 15772246187) (lf 15772246187))) (node (node (lf 26939175854089) (lf 116559171977244) (lf 1071950180540858410) (lf 26939175854089)) (node (lf 61027123585063) (lf 7516553244) (lf 61027123585063) (lf 61027123585063)) (node (lf 123709085573321) (lf 917562) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712114389) (lf 882793497022201864) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 878307492667850806) (lf 8560090981101837107236) (lf 12282159251)) (node (lf 855784546461073558) (lf 864777994169057310) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16711884953) (lf 900825486107148352) (lf 16711884953) (lf 16711884953)) (node (lf 8523751489) (lf 6272559594774731063308) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 1089541) (lf 3178813) (lf 8781713105571002810380) (lf 1089541)) (node (lf 1351717) (lf 136349106503696) (lf 9002866885365735079978) (lf 1351717)) (node (lf 106115557105825) (lf 9150593959243499175976) (lf 106115557105825) (lf 106115557105825)) (node (lf 7449944167) (lf 14161281080) (lf 7449944167) (lf 7449944167))) (node (node (lf 5033271307) (lf 3342709) (lf 7010555462912068419604) (lf 5033271307)) (node (lf 32438747504683) (lf 116558433779736) (lf 855787287454646328) (lf 32438747504683)) (node (lf 14027415693) (lf 864791188308672558) (lf 14027415693) (lf 14027415693)) (node (lf 69826572574767) (lf 1062972119552196658) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316511015049) (lf 107213658914856) (lf 104464342564920) (lf 97316511015049)) (node (lf 26941055115281) (lf 13825064988) (lf 26941055115281) (lf 26941055115281)) (node (lf 102762089264516544363790356) (lf 116562057658446) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16577781943) (lf 6494019600652427411464) (lf 16577781943) (lf 16577781943))) (node (node (lf 119307817394325) (lf 1116999922857476160) (lf 8560172045895129923620) (lf 119307817394325)) (node (lf 11511056563710617518104) (lf 10603675678) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 2056347) (lf 7822347338732888768584) (lf 2056347) (lf 2056347)) (node (lf 3178761) (lf 6272631652368769122316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 8560027918612425900046) (lf 11074183301)) (node (lf 88859811120685952419553314) (lf 927820695592353808) (lf 8781451916583824146480) (lf 88859811120685952419553314)) (node (lf 11953940565910645915652) (lf 13825065004) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129453998121) (lf 950362886474530852) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 24740957921293) (lf 89619861700624) (lf 747687708834709540) (lf 24740957921293)) (node (lf 59926403964965) (lf 7822320290746845429784) (lf 8560172059089269456956) (lf 59926403964965)) (node (lf 61028197523471) (lf 1144019866924613678) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856946257) (lf 1062965523690389572) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7674566190327676371080) (lf 1597486) (lf 1062963872007028816) (lf 7674566190327676371080)) (node (lf 12886352040) (lf 954868679756480540) (lf 12886352040) (lf 12886352040)) (node (lf 2023641) (lf 1008906378532044854) (lf 2023641) (lf 2023641)) (node (lf 8523833451) (lf 8707655911099364409352) (lf 8523833451) (lf 8523833451))) (node (node (lf 10478020865789331144716) (lf 83572547584016) (lf 8781442903887011250214) (lf 10478020865789331144716)) (node (lf 35738222026797) (lf 1116979577060016158) (lf 35738222026797) (lf 35738222026797)) (node (lf 123709958062288) (lf 1117009263874408532) (lf 123709958062288) (lf 123709958062288)) (node (lf 3522841) (lf 6494019602851450667020) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7305658333200028598407) (lf 3424599) (lf 7231970431693979353102) (lf 7305658333200028598407)) (node (lf 26940786663433) (lf 86871619387416) (lf 9002857881465015205936) (lf 26940786663433)) (node (lf 1646665) (lf 7516667948) (lf 1646665) (lf 1646665)) (node (lf 1117020816129196200) (lf 116009885696042) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 87420906365067) (lf 954846689523687448) (lf 846768000148668454) (lf 87420906365067)) (node (lf 34637904994347) (lf 1116979577059786780) (lf 8707908152260916215888) (lf 34637904994347)) (node (lf 8781650092016033906830) (lf 136347495825454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129454063665) (lf 6493893499862860808200) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83572884127876) (lf 12886237248) (lf 7010528450110397169700) (lf 83572884127876)) (node (lf 1089971177395601554) (lf 1008922871206674460) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973385241) (lf 109958679560250) (lf 5973385241) (lf 5973385241)) (node (lf 2089087) (lf 7674728314962298044424) (lf 2089087) (lf 2089087))) (node (node (lf 105014032031887) (lf 9150296708473952649232) (lf 6936768498711723900970) (lf 105014032031887)) (node (lf 69823350956079) (lf 9372062969021915398174) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990887) (lf 116009215295500) (lf 1990887) (lf 1990887)) (node (lf 3260709) (lf 7674638245168773726220) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 9002857861673805905932) (lf 1335429)) (node (lf 1008911880453079184) (lf 864770297587679248) (lf 1098971775351849002) (lf 1008911880453079184)) (node (lf 1144019871287656606) (lf 7600923341861002149928) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15906709733) (lf 87970863112212) (lf 15906709733) (lf 15906709733))) (node (node (lf 110511187435657) (lf 3342697) (lf 6493992585651732906004) (lf 110511187435657)) (node (lf 128104447402121) (lf 10200924184) (lf 1098976173398360114) (lf 128104447402121)) (node (lf 8560226109437932765320) (lf 1144050653250650156) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639371844329750628) (lf 950363986791481392) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 44531361882121) (lf 139651063988252) (lf 882802294725836848) (lf 44531361882121)) (node (lf 91277957943850287122169870) (lf 100059182383132) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027399313) (lf 113262583201856) (lf 14027399313) (lf 14027399313)) (node (lf 2023543) (lf 1071944681372106760) (lf 2023543) (lf 2023543))) (node (node (lf 6715326495144419672198) (lf 1144021519950659638) (lf 1044925280483213348) (lf 6715326495144419672198)) (node (lf 1107989974220062870) (lf 86868935147550) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 680011) (lf 927847083871420480) (lf 680011) (lf 680011)) (node (lf 8120967233) (lf 738678309214519308) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 765699907113009166) (lf 4630585349)) (node (lf 88255274378863047984037892) (lf 1008885487811117072) (lf 8707800044979138199594) (lf 88255274378863047984037892)) (node (lf 106115624206496) (lf 376876) (lf 106115624206496) (lf 106115624206496)) (node (lf 16577798375) (lf 116011631378500) (lf 16577798375) (lf 16577798375))) (node (node (lf 10403029131) (lf 3219847) (lf 801722101290909716) (lf 10403029131)) (node (lf 90068884532267569981440010) (lf 139648178307096) (lf 1062952873400696888) (lf 90068884532267569981440010)) (node (lf 15906513093) (lf 1144014369366392878) (lf 15906513093) (lf 15906513093)) (node (lf 110620845065368920025317422) (lf 122608297689144) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 114910844559503) (lf 1335340) (lf 134151156957240) (lf 114910844559503)) (node (lf 62125695672337) (lf 16643981340) (lf 62125695672337) (lf 62125695672337)) (node (lf 1098997070630109380) (lf 139651802185806) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121131065) (lf 7231889363602151653384) (lf 8121131065) (lf 8121131065))) (node (node (lf 972865490711134356) (lf 1008922877850550356) (lf 8781713118765142343716) (lf 972865490711134356)) (node (lf 11511308769138242289688) (lf 123155906297886) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6241820701) (lf 9371900862525073948744) (lf 6241820701) (lf 6241820701)) (node (lf 3162383) (lf 6936714439023520940044) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3539273) (lf 8560054940210190172174) (lf 1006706695)) (node (lf 127005875314855) (lf 9371954874934276915216) (lf 882802288551723056) (lf 127005875314855)) (node (lf 15369674949) (lf 16643981356) (lf 15369674949) (lf 15369674949)) (node (lf 108807751456828358694338600) (lf 1044957720103157796) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79174300680324) (lf 13087408144) (lf 90170691354660) (lf 79174300680324)) (node (lf 33538393350181) (lf 954846691403137048) (lf 8707800054874742849596) (lf 33538393350181)) (node (lf 131405666967755) (lf 1117002666804314158) (lf 131405666967755) (lf 131405666967755)) (node (lf 62129856913457) (lf 1099008065611399276) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422724115) (lf 109964249595950) (lf 1071986464424575084) (lf 3422724115)) (node (lf 105564995911824) (lf 1144019866924613660) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728663) (lf 9150449851752004452406) (lf 1728663) (lf 1728663)) (node (lf 2056427) (lf 7674647250169005228040) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038557708) (lf 9663905808) (lf 846767993437749286) (lf 10478164998020038557708)) (node (lf 1423172670715281452) (lf 7822284265248361283614) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1013431976446263456) (lf 1144037459111051360) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473693) (lf 7010528436916257636364) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 8781496933888400261134) (lf 40133852274697)) (node (lf 57727112241161) (lf 8264852997332330070040) (lf 8781505959779352690736) (lf 57727112241161)) (node (lf 44535120437257) (lf 1008916274136809516) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315742763) (lf 950363986388828202) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124972175) (lf 1008913529116033048) (lf 1062940782262845478) (lf 113810124972175)) (node (lf 26941189316623) (lf 1008898681950502940) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535523123217) (lf 105565330604086) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 720657313366704136) (lf 16846332147) (lf 16846332147))) (node (node (lf 116558232961156) (lf 14228676692) (lf 8781415881189735350308) (lf 116558232961156)) (node (lf 34638441930791) (lf 123152819290140) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 1117005965339246650) (lf 8120901705) (lf 8120901705)) (node (lf 115457101795695841518534718) (lf 8781587002582412951560) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843104910) (lf 7084306408210998558736) (lf 8560081977201117233194) (lf 8191210140627843104910)) (node (lf 69823216705591) (lf 864783491727212584) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925315) (lf 116007872430092) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 9002803818478277361676) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1335431) (lf 3227961) (lf 8781505939988143390732) (lf 1335431)) (node (lf 303139) (lf 1116971880478523408) (lf 8560136020396645777450) (lf 303139)) (node (lf 4362592313) (lf 9371810772940340330536) (lf 4362592313) (lf 4362592313)) (node (lf 16443613413) (lf 950362885400789012) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379382255801213173892) (lf 3285391) (lf 6936723450620822208532) (lf 7379382255801213173892)) (node (lf 128104984289417) (lf 83570400280600) (lf 7231979458684443410482) (lf 128104984289417)) (node (lf 1663051) (lf 13422362670) (lf 1663051) (lf 1663051)) (node (lf 1639370194860933164) (lf 1062965522348212272) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10035389090457605750796) (lf 1008913529518686238) (lf 1071953479075741744) (lf 10035389090457605750796)) (node (lf 35737416622125) (lf 123151745138716) (lf 35737416622125) (lf 35737416622125)) (node (lf 696403) (lf 136352327729216) (lf 696403) (lf 696403)) (node (lf 16712130803) (lf 6936714436824497684488) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330428896601853558792) (lf 13087146042) (lf 7231970443788607258660) (lf 10330428896601853558792)) (node (lf 66524816023607) (lf 819741997224280094) (lf 66524816023607) (lf 66524816023607)) (node (lf 104576584825608356753915930) (lf 9150539929242110165056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3187075) (lf 87970325921804) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 882793497424855054) (lf 4630814725)) (node (lf 92370051022980) (lf 7600923328666862616592) (lf 8781713122063677227050) (lf 92370051022980)) (node (lf 614467) (lf 113254932529196) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 134154579869812) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476787339) (lf 3408255) (lf 7231970434992514236436) (lf 11476787339)) (node (lf 128654337392778) (lf 1116976278525132824) (lf 1071986461069115448) (lf 128654337392778)) (node (lf 129756332376260) (lf 136347495383086) (lf 129756332376260) (lf 129756332376260)) (node (lf 140203773452495) (lf 1004417078730031164) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 97317584773261) (lf 109962102112300) (lf 1062952876890751036) (lf 97317584773261)) (node (lf 62126769446929) (lf 1008906378532012060) (lf 62126769446929) (lf 62126769446929)) (node (lf 1098995421161226388) (lf 139652204838996) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905641238745) (lf 8781415865796572561416) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1269787) (lf 123156241973344) (lf 6936741474914936373286) (lf 1269787)) (node (lf 34638576115755) (lf 819741997492781086) (lf 34638576115755) (lf 34638576115755)) (node (lf 778271) (lf 9372062992111659581512) (lf 778271) (lf 778271)) (node (lf 3440913) (lf 8560027917512914272268) (lf 3440913) (lf 3440913)))) (node (node (node (lf 9597689991) (lf 3457359) (lf 7674638246268285353998) (lf 9597689991)) (node (lf 8486322021408760414342) (lf 83565836730392) (lf 1071953475719856176) (lf 8486322021408760414342)) (node (lf 5302198343) (lf 927841584031383596) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 1004399485067329574) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 43433863553039) (lf 878288798956634136) (lf 936838893184614436) (lf 43433863553039)) (node (lf 59927477755949) (lf 9150593950447406153752) (lf 9003056046445689634876) (lf 59927477755949)) (node (lf 131405666967695) (lf 1117005965339246638) (lf 131405666967695) (lf 131405666967695)) (node (lf 7584194665) (lf 6493884492663606050824) (lf 7584194665) (lf 7584194665))) (node (node (lf 12013707411) (lf 13087146030) (lf 747687701855387684) (lf 12013707411)) (node (lf 11289920815357227327522) (lf 109958679560220) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023623) (lf 9371900852629469298742) (lf 2023623) (lf 2023623)) (node (lf 16846332093) (lf 7231970428395444469768) (lf 16846332093) (lf 16846332093))) (node (node (lf 10551960982613777399822) (lf 1116971880478375952) (lf 7231970444888118886438) (lf 10551960982613777399822)) (node (lf 35738356244535) (lf 7822347315643144585246) (lf 35738356244535) (lf 35738356244535)) (node (lf 942183) (lf 1004392885984198664) (lf 942183) (lf 942183)) (node (lf 3408159) (lf 8707628891700623392780) (lf 3408159) (lf 3408159)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 8781695092272004923406) (lf 79791760533807327459983364)) (node (lf 31338833158153) (lf 7822176175558769311768) (lf 8781532981377116962864) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 113257214492716) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16040960235) (lf 1044951123436044330) (lf 16040960235) (lf 16040960235))) (node (node (lf 927820697673220230) (lf 107212987154460) (lf 801734202898137130) (lf 927820697673220230)) (node (lf 61026184060943) (lf 3087368220) (lf 61026184060943) (lf 61026184060943)) (node (lf 62128917192777) (lf 12214730806) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 7674512142180183867400) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080579607) (lf 1335408) (lf 7010555471708161441828) (lf 2080579607)) (node (lf 93696104730989123407855638) (lf 139646433361948) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 123152819290170) (lf 14564368585) (lf 14564368585)) (node (lf 1148555360443547838) (lf 6051171644292049518604) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 106113677910169) (lf 9371702673355143708688) (lf 801734195918815274) (lf 106113677910169)) (node (lf 34638307647519) (lf 1144006672784932904) (lf 34638307647519) (lf 34638307647519)) (node (lf 8929278100447367282850) (lf 950363984375562252) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 7674647252368028483596) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 90119) (lf 3522863) (lf 1071933684510556172) (lf 90119)) (node (lf 106113677861009) (lf 927820693310373904) (lf 9002812842170206535722) (lf 106113677861009)) (node (lf 140200686117047) (lf 113260972589096) (lf 140200686117047) (lf 140200686117047)) (node (lf 7047258149) (lf 950352989393338382) (lf 7047258149) (lf 7047258149))) (node (node (lf 84122371432583) (lf 3490145) (lf 87970862792724) (lf 84122371432583)) (node (lf 57727649128457) (lf 900803493190008856) (lf 8781713125362212110384) (lf 57727649128457)) (node (lf 128107668906181) (lf 1117009263874179116) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 1004400585250062384) (lf 16040943819) (lf 16040943819))) (node (node (lf 9346855575561) (lf 100066497314844) (lf 936842191719497770) (lf 9346855575561)) (node (lf 61027123585067) (lf 113254932512796) (lf 61027123585067) (lf 61027123585067)) (node (lf 14027448521) (lf 13825065018) (lf 14027448521) (lf 14027448521)) (node (lf 1675405039932047444) (lf 792721504474628104) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 10268893319) (lf 17046683683) (lf 801730897383931940) (lf 10268893319)) (node (lf 100617327796375) (lf 10603560990) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 7600959383852160712768) (lf 15101272217) (lf 15101272217)) (node (lf 8523817057) (lf 8707502790911056789516) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 1335443) (lf 3440955) (lf 8707800028486463782924) (lf 1335443)) (node (lf 1368227) (lf 116557896908816) (lf 8560145027595900534826) (lf 1368227)) (node (lf 106115691421873) (lf 954855487496159272) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369543845) (lf 122606956314666) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3178869) (lf 6567833605142233874452) (lf 1138699)) (node (lf 1044931881915957384) (lf 105563317338136) (lf 9003056040948131495986) (lf 1044931881915957384)) (node (lf 13893197963) (lf 16643981358) (lf 13893197963) (lf 13893197963)) (node (lf 69826572574827) (lf 1099000916437008432) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 97316511015053) (lf 864783498371137576) (lf 1044932980823097394) (lf 97316511015053)) (node (lf 62126769446959) (lf 475164) (lf 62126769446959) (lf 62126769446959)) (node (lf 1744981) (lf 13422690376) (lf 1744981) (lf 1744981)) (node (lf 16577880247) (lf 6936723444023752441864) (lf 16577880247) (lf 16577880247))) (node (node (lf 84122774184073) (lf 105564055928896) (lf 7674701308757696561188) (lf 84122774184073)) (node (lf 66524816023593) (lf 1116979577059917854) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 1116998268758130752) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 1062937482385784844) (lf 3326211) (lf 3326211)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 6493992582353198022670) (lf 10000375941)) (node (lf 30239724216359) (lf 900799097828081680) (lf 7010564485504485965872) (lf 30239724216359)) (node (lf 11953940565910847266882) (lf 475180) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1908841) (lf 1004399484933111844) (lf 1908841) (lf 1908841))) (node (node (lf 15944059559947) (lf 3277185) (lf 8560145015501272629268) (lf 15944059559947)) (node (lf 59926672416811) (lf 864774698855563288) (lf 8781505966376422457404) (lf 59926672416811)) (node (lf 1695823) (lf 1008911876090232878) (lf 1695823) (lf 1695823)) (node (lf 139654017630414) (lf 1062965523287736382) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 114910844559497) (lf 136350381572140) (lf 1062957274937262148) (lf 114910844559497)) (node (lf 91882494649641645356941328) (lf 139646432919580) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1777875) (lf 17046683760) (lf 1777875) (lf 1777875)) (node (lf 136905708339416) (lf 7231916385199915925512) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10671579275) (lf 139651063988336) (lf 7010555472807673069606) (lf 10671579275)) (node (lf 94905178124558541550600218) (lf 864777994169171998) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 9372062995410194464846) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 6936723446222775697420) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13355835527) (lf 3424597) (lf 846754799298215950) (lf 13355835527)) (node (lf 22542605918217) (lf 1116976278524887064) (lf 8560136023695180660784) (lf 22542605918217)) (node (lf 15503843527) (lf 109955995090988) (lf 15503843527) (lf 15503843527)) (node (lf 1117020816129425608) (lf 950356289807319082) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81605370723245044590043146) (lf 13087473688) (lf 765703206855852070) (lf 81605370723245044590043146)) (node (lf 59927477723149) (lf 864777994168942620) (lf 9003083069142965534782) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 123152819290158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722499121) (lf 8559919828922833928200) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 46731190542357) (lf 13087719478) (lf 6567806592340562624548) (lf 46731190542357)) (node (lf 133053122240674) (lf 113257214492700) (lf 133053122240674) (lf 133053122240674)) (node (lf 6510288981) (lf 927851479636181050) (lf 6510288981) (lf 6510288981)) (node (lf 16779149500) (lf 7674701293364533772296) (lf 16779149500) (lf 16779149500))) (node (node (lf 105014166282391) (lf 711647909854298128) (lf 7231979452087373643814) (lf 105014166282391)) (node (lf 35738356211743) (lf 9150593953745941037086) (lf 35738356211743) (lf 35738356211743)) (node (lf 1876163) (lf 1044909887320645640) (lf 1876163) (lf 1876163)) (node (lf 3178789) (lf 6936768482219049484300) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1106053) (lf 3162419) (lf 8560136003903971360780) (lf 1106053)) (node (lf 864779649745617040) (lf 9664053264) (lf 1044928579018096682) (lf 864779649745617040)) (node (lf 139650863194294) (lf 136350717116456) (lf 139650863194294) (lf 139650863194294)) (node (lf 7852564549) (lf 1004407180038225934) (lf 7852564549) (lf 7852564549))) (node (node (lf 84122371432581) (lf 3211625) (lf 1044923084413141012) (lf 84122371432581)) (node (lf 128104447402149) (lf 83570400264216) (lf 882803388063350834) (lf 128104447402149)) (node (lf 128107132035209) (lf 1144037459110920236) (lf 128107132035209) (lf 128107132035209)) (node (lf 9224444023324234301610) (lf 950362887279837232) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 44531361898505) (lf 123158389325852) (lf 1098971778305130538) (lf 44531361898505)) (node (lf 61026049777679) (lf 136347495268380) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912858284177) (lf 16643981370) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905641205973) (lf 936836692550746120) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10671546503) (lf 1116992774085738550) (lf 8707664933691781955620) (lf 10671546503)) (node (lf 1107989974220161190) (lf 900806791724892190) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 761931) (lf 9150485886046581620800) (lf 761931) (lf 761931)) (node (lf 8523620417) (lf 6493920523659648335884) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 872488965) (lf 3244349) (lf 6936642382528994508814) (lf 872488965)) (node (lf 24741763391493) (lf 139647641436176) (lf 7674728333653995716650) (lf 24741763391493)) (node (lf 106115624304816) (lf 1116985074618597416) (lf 106115624304816) (lf 106115624304816)) (node (lf 7047274535) (lf 116011094507580) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3252619) (lf 8560081965106489327636) (lf 2885804043)) (node (lf 58827831894059) (lf 123155503644696) (lf 882808885621522488) (lf 58827831894059)) (node (lf 15906463941) (lf 1008906378532012078) (lf 15906463941) (lf 15906463941)) (node (lf 62129856700463) (lf 116011093688376) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 114908697059465) (lf 1116985077504344104) (lf 107762877497400) (lf 114908697059465)) (node (lf 62125695672361) (lf 14227767324) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726248130400632852) (lf 123159127523406) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 765686707202113544) (lf 2039929) (lf 2039929))) (node (node (lf 119307280490633) (lf 1144021520621748288) (lf 8707800041680603316260) (lf 119307280490633)) (node (lf 11511308769138242404392) (lf 105563719991326) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1126021966727823514) (lf 927851481917931592) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3211529) (lf 6493992581253686394892) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 8707601871202370748430) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 9150512881256066826256) (lf 9002812845468741419056) (lf 88859811084653856798556166)) (node (lf 14295834821) (lf 14227767340) (lf 14295834821) (lf 14295834821)) (node (lf 66527500509225) (lf 1004406082002976804) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 24740957888517) (lf 107212047745040) (lf 765702107344224292) (lf 24740957888517)) (node (lf 33538124898317) (lf 9371846792941266337816) (lf 8707746011679214305340) (lf 33538124898317)) (node (lf 100948774286038799349235726) (lf 954873077803057198) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129856946225) (lf 1044951125986181200) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 7674638247921714299016) (lf 10939220014) (lf 1071971071261786192) (lf 7674638247921714299016)) (node (lf 11879645328) (lf 1008911876090232860) (lf 11879645328) (lf 11879645328)) (node (lf 1777815) (lf 1116992771199549494) (lf 1777815) (lf 1777815)) (node (lf 8523833403) (lf 8781442887394336833544) (lf 8523833403) (lf 8523833403))) (node (node (lf 10478164980977407000588) (lf 7084234350616960499728) (lf 801731996895559718) (lf 10478164980977407000588)) (node (lf 35738222026781) (lf 1144001175226892318) (lf 35738222026781) (lf 35738222026781)) (node (lf 1013431976446263456) (lf 1144030862041284692) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375389) (lf 6567806579146423091212) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1122313) (lf 3473751) (lf 7674692289463813898254) (lf 1122313)) (node (lf 57727649128487) (lf 7084261376612771282968) (lf 7231979457584931782704) (lf 57727649128487)) (node (lf 44535120453701) (lf 136347495383084) (lf 44535120453701) (lf 44535120453701)) (node (lf 1117020815994978472) (lf 122606955462698) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 113809185431691) (lf 954852741401444376) (lf 855775199403425830) (lf 113809185431691)) (node (lf 26941189349391) (lf 92362064068636) (lf 26941189349391) (lf 26941189349391)) (node (lf 1712209) (lf 139646433361966) (lf 1712209) (lf 1712209)) (node (lf 7583965233) (lf 6936615357632695353352) (lf 7583965233) (lf 7583965233))) (node (node (lf 954846693886673028) (lf 13087801408) (lf 7674611236765148987428) (lf 954846693886673028)) (node (lf 1499191) (lf 116555749425180) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 1117002666804314170) (lf 6510288969) (lf 6510288969)) (node (lf 8523833407) (lf 8707745983091911983112) (lf 8523833407) (lf 8523833407))) (node (node (lf 105014031999119) (lf 9371657637358869921808) (lf 7010555475006696325162) (lf 105014031999119)) (node (lf 69823350956063) (lf 11274649640) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 950352989259120652) (lf 1892547) (lf 1892547)) (node (lf 3309861) (lf 8560081960708442816524) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 7674701295563557027852) (lf 1597573)) (node (lf 8265006124671624741008) (lf 927820693310390288) (lf 7010609518202224869418) (lf 8265006124671624741008)) (node (lf 139650796011678) (lf 8265006128515753967656) (lf 139650796011678) (lf 139650796011678)) (node (lf 16443580645) (lf 122606285127700) (lf 16443580645) (lf 16443580645))) (node (node (lf 110512261177481) (lf 3195245) (lf 738671706507608084) (lf 110512261177481)) (node (lf 97318121808009) (lf 819738698689396760) (lf 8560136024794692288562) (lf 97318121808009)) (node (lf 8560262138234951729288) (lf 12214255662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429734148749317144620) (lf 1004407182319927344) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44533509398541) (lf 878307491057238046) (lf 936845490254381104) (lf 44533509398541)) (node (lf 91277957943850287122137102) (lf 3892690972) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206673) (lf 116561118134336) (lf 15101206673) (lf 15101206673)) (node (lf 8523817079) (lf 1098966279136378888) (lf 8523817079) (lf 8523817079))) (node (node (lf 1253401) (lf 123156241842234) (lf 1062939679261130788) (lf 1253401)) (node (lf 9076653868811560468630) (lf 1116979577059901470) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 679963) (lf 9150512907644345892928) (lf 679963) (lf 679963)) (node (lf 7584096321) (lf 747685508469276684) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 792721504877281294) (lf 2483134469)) (node (lf 10773348921001831055364) (lf 79172353867792) (lf 8781587021274110623786) (lf 10773348921001831055364)) (node (lf 106115489988768) (lf 100059182383148) (lf 106115489988768) (lf 106115489988768)) (node (lf 15638257863) (lf 127557510103144) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476770955) (lf 3416479) (lf 7010564470111323176980) (lf 11476770955)) (node (lf 11476942986) (lf 7379517368183718068248) (lf 1071960072789655608) (lf 11476942986)) (node (lf 14027366541) (lf 105557411708974) (lf 14027366541) (lf 14027366541)) (node (lf 110621361578709332567638062) (lf 127558314950712) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 88520417976457) (lf 1597484) (lf 882808891795603516) (lf 88520417976457)) (node (lf 35737416572945) (lf 17046683676) (lf 35737416572945) (lf 35737416572945)) (node (lf 972894631594852500) (lf 123159530176596) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 66528306077753) (lf 7674611221371986198536) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 972861642219094152) (lf 116561319690324) (lf 6494019617145101828134) (lf 972861642219094152)) (node (lf 34638710399027) (lf 10604118046) (lf 34638710399027) (lf 34638710399027)) (node (lf 794719) (lf 1008916275210747976) (lf 794719) (lf 794719)) (node (lf 3293455) (lf 7010501415318493364236) (lf 3293455) (lf 3293455)))) (node (node (node (lf 2617319431) (lf 3244363) (lf 792711603501269006) (lf 2617319431)) (node (lf 819747502366670982) (lf 1116971880479064080) (lf 936845484885475376) (lf 819747502366670982)) (node (lf 14295801989) (lf 17046683692) (lf 14295801989) (lf 14295801989)) (node (lf 108807751488355205487591464) (lf 1062965521542905892) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1171471) (lf 878307490117713936) (lf 846766900637040676) (lf 1171471)) (node (lf 26941055082509) (lf 9150539907251877609496) (lf 8781587031169715273788) (lf 26941055082509)) (node (lf 114912858300559) (lf 1144024264971190318) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584211025) (lf 5239505895649074839560) (lf 7584211025) (lf 7584211025))) (node (node (lf 3422773267) (lf 116559171977262) (lf 1099008062188847212) (lf 3422773267)) (node (lf 1466419) (lf 927851479636181020) (lf 1466419) (lf 1466419)) (node (lf 1827015) (lf 9371810780636921724982) (lf 1827015) (lf 1827015)) (node (lf 17114816755) (lf 846751500763332616) (lf 17114816755) (lf 17114816755))) (node (node (lf 1302559) (lf 864770297587531792) (lf 1044926379994841126) (lf 1302559)) (node (lf 1423172670715166748) (lf 9150449838557864919070) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 843877) (lf 9372063005305799114848) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 7231889365801174908940) (lf 3490077) (lf 3490077)))) (node (node (node (lf 40134926016521) (lf 3440987) (lf 8560145012202737745934) (lf 40134926016521)) (node (lf 31339370061861) (lf 711652311524687896) (lf 9002866888664269963312) (lf 31339370061861)) (node (lf 57729259970569) (lf 109958679560236) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960523) (lf 1004407181917274154) (lf 7449960523) (lf 7449960523))) (node (node (lf 113810124955787) (lf 107212585173016) (lf 1071947981517602854) (lf 113810124955787)) (node (lf 61026184060967) (lf 92366493253660) (lf 61026184060967) (lf 61026184060967)) (node (lf 62128917192783) (lf 109963377180726) (lf 62128917192783) (lf 62128917192783)) (node (lf 16443662515) (lf 6493920521460625080328) (lf 16443662515) (lf 16443662515))) (node (node (lf 116558434312324) (lf 15033720928) (lf 6567833613938326896676) (lf 116558434312324)) (node (lf 31339772698647) (lf 1117015860944044060) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 116555749425210) (lf 5973286937) (lf 5973286937)) (node (lf 140204578824383) (lf 9002947931467330224136) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 8191210140627843072142) (lf 7379454313390888255504) (lf 8707655929791062081578) (lf 8191210140627843072142)) (node (lf 34638576082975) (lf 1008898681950552104) (lf 34638576082975) (lf 34638576082975)) (node (lf 1925283) (lf 122604942196748) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 801717703244398604) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1597575) (lf 3277113) (lf 9002866868873060663308) (lf 1597575)) (node (lf 319523) (lf 1143993478645399568) (lf 8707709972986590625834) (lf 319523)) (node (lf 35738222010417) (lf 900812291967615016) (lf 35738222010417) (lf 35738222010417)) (node (lf 15906676933) (lf 1062965520469164052) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 3342703) (lf 7010510426915794632724) (lf 7379454313395251101828)) (node (lf 792726454291169416) (lf 1116976278525034520) (lf 8560145031993947045938) (lf 792726454291169416)) (node (lf 12175328513094792527882) (lf 13825065006) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1639371844329701420) (lf 1062972119417978928) (lf 1639371844329701420) (lf 1639371844329701420))) (node (node (lf 10035389090457605750792) (lf 107212987826206) (lf 1098975076840013872) (lf 10035389090457605750792)) (node (lf 26941189365777) (lf 7516569628) (lf 26941189365777) (lf 26941189365777)) (node (lf 1745107) (lf 139650862661696) (lf 1745107) (lf 1745107)) (node (lf 17114800375) (lf 7010501413119470108680) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573011789929414664) (lf 900827140743299136) (lf 7674692301558441803812) (lf 10330573011789929414664)) (node (lf 31339772715033) (lf 86865311285278) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 9371900858127027437632) (lf 1827019) (lf 1827019)) (node (lf 3219847) (lf 846764700271607820) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 936836692953399310) (lf 9463472261)) (node (lf 125355601207458) (lf 8265006115321614434320) (lf 9003074050948594499626) (lf 125355601207458)) (node (lf 1614019) (lf 116553870065708) (lf 1614019) (lf 1614019)) (node (lf 16040911015) (lf 1004393987374891044) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624270987) (lf 3441023) (lf 8560136008302017871892) (lf 13624270987)) (node (lf 128654337392778) (lf 1143997876692008984) (lf 7231979464182001549372) (lf 128654337392778)) (node (lf 114362766885004) (lf 139646432919598) (lf 114362766885004) (lf 114362766885004)) (node (lf 1144045712696983758) (lf 1044951124644003900) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114909770817677) (lf 123156241842220) (lf 1071960076145508412) (lf 114909770817677)) (node (lf 91880723694654925561987088) (lf 1116992771199516700) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 729111) (lf 15033303136) (lf 729111) (lf 729111)) (node (lf 1121531563521933528) (lf 6567833598545164107784) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 2080612379) (lf 123158389456992) (lf 7010528451209908797478) (lf 2080612379)) (node (lf 67624193450027) (lf 7084369466302363254814) (lf 67624193450027) (lf 67624193450027)) (node (lf 1843423) (lf 954876378217087054) (lf 1843423) (lf 1843423)) (node (lf 3457297) (lf 8707601870102859120652) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208302727) (lf 3539279) (lf 8707655914397899292686) (lf 11208302727)) (node (lf 1035927981061849222) (lf 10200776728) (lf 1098975073886732336) (lf 1035927981061849222)) (node (lf 98531217785703672605851654) (lf 1008906378532012076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608430249) (lf 122606687027238) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 25840603750407) (lf 89620398571544) (lf 1044925284241702948) (lf 25840603750407)) (node (lf 59926672416781) (lf 1116976278525575192) (lf 8781713131959281877052) (lf 59926672416781)) (node (lf 113813078204559) (lf 1144027563506122798) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722695761) (lf 6936606350433440595976) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403111059) (lf 136352529055790) (lf 6936723459416915230756) (lf 10403111059)) (node (lf 11289920813158002606098) (lf 1117002666804314140) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1630359) (lf 9150593966940080570422) (lf 1630359) (lf 1630359)) (node (lf 16846266557) (lf 7674692286165279014920) (lf 16846266557) (lf 16846266557))) (node (node (lf 10551960982613777367054) (lf 1143993478645252112) (lf 7674692302657953431590) (lf 10551960982613777367054)) (node (lf 35738356244527) (lf 9150512888952648220702) (lf 35738356244527) (lf 35738356244527)) (node (lf 106994141370981130044981282) (lf 950352988990685192) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440927) (lf 8781415867995595816972) (lf 3440927) (lf 3440927)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 738678309751390228) (lf 79791760605864921497911300)) (node (lf 57728185999397) (lf 756688307798474776) (lf 8560226095687728234544) (lf 57728185999397)) (node (lf 128106595147973) (lf 1117005965339246636) (lf 128106595147973) (lf 128106595147973)) (node (lf 16846266603) (lf 1062965521945559082) (lf 16846266603) (lf 16846266603))) (node (node (lf 927828394321764490) (lf 10939105308) (lf 93469226237994) (lf 927828394321764490)) (node (lf 34637770743847) (lf 360476) (lf 34637770743847) (lf 34637770743847)) (node (lf 53331750363153) (lf 136351656640566) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 8781316786604770230280) (lf 2007157) (lf 2007157))) (node (node (lf 3691192343) (lf 917571) (lf 7674638258362913259556) (lf 3691192343)) (node (lf 93696104730989123407757334) (lf 1144050653250650140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16711885013) (lf 1117015860944044090) (lf 16711885013) (lf 16711885013)) (node (lf 1148555359906676926) (lf 6272532573176966791180) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123705863954585) (lf 79167924568080) (lf 6936777505910978658346) (lf 123705863954585)) (node (lf 69823216672815) (lf 100066832859176) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876069) (lf 1004407179904008204) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 8707664920497642422284) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 155655) (lf 3178801) (lf 7010609501709550452748) (lf 155655)) (node (lf 123705863905425) (lf 79172353753104) (lf 846770192461004842) (lf 123705863905425)) (node (lf 140200686117023) (lf 116559507521576) (lf 140200686117023) (lf 140200686117023)) (node (lf 7852630117) (lf 950356287928270862) (lf 7852630117) (lf 7852630117))) (node (node (lf 92918464454791) (lf 3514795) (lf 846764700808478740) (lf 92918464454791)) (node (lf 57728185999369) (lf 927825091356885016) (lf 9003074054247129382960) (lf 57728185999369)) (node (lf 119310502109321) (lf 1144030862041055276) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 116010288349232) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 107214597963804) (lf 1044928582776586282) (lf 26939175854093)) (node (lf 61026049810447) (lf 116553870049308) (lf 61026049810447) (lf 61026049810447)) (node (lf 15101206735) (lf 14227767354) (lf 15101206735) (lf 15101206735)) (node (lf 16712114419) (lf 87970057486344) (lf 16712114419) (lf 16712114419))) (node (node (lf 12282175639) (lf 17046986878) (lf 6936777502612443775012) (lf 12282175639)) (node (lf 135801968418983) (lf 819741997224263710) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885001) (lf 7822320312737077985344) (lf 16711885001) (lf 16711885001)) (node (lf 8523817025) (lf 8781289767206029213708) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1597587) (lf 3473723) (lf 8781587004781436207116) (lf 1597587)) (node (lf 1400995) (lf 123154966773776) (lf 8707718980185845383210) (lf 1400995)) (node (lf 106115691421857) (lf 9150539916047970631720) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074085041038983332) (lf 116010289201200) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1006739467) (lf 3195253) (lf 792714902036152340) (lf 1006739467)) (node (lf 1044931881915941000) (lf 109961363914776) (lf 8781713126461723738162) (lf 1044931881915941000)) (node (lf 14027415749) (lf 17046683694) (lf 14027415749) (lf 14027415749)) (node (lf 69826572574823) (lf 950362887414054962) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 114908697059469) (lf 1008898686447255592) (lf 1062947379332612146) (lf 114908697059469)) (node (lf 62125695688721) (lf 12885426204) (lf 62125695688721) (lf 62125695688721)) (node (lf 64327135043605) (lf 136352864600136) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114783975) (lf 7010510420318724866056) (lf 17114783975) (lf 17114783975))) (node (node (lf 88520954929289) (lf 107215269527616) (lf 8560145024297365651492) (lf 88520954929289)) (node (lf 66524816023577) (lf 1144001175226794014) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056395) (lf 1144019866925006912) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1071944681640542220) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 6936714440123032567822) (lf 11074117765)) (node (lf 56628540203047) (lf 9150485859658302554128) (lf 7231925414389403238448) (lf 56628540203047)) (node (lf 11953940559313576148996) (lf 12885426220) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 116009483042852) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957888523) (lf 3342721) (lf 8707718968091217477652) (lf 24740957888523)) (node (lf 33538124898341) (lf 9150449835259330035736) (lf 9002866895261339729980) (lf 33538124898341)) (node (lf 44535523139655) (lf 105560632983598) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129856946281) (lf 1062972120357503038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114910844690577) (lf 136352529055788) (lf 1098986071956291652) (lf 114910844690577)) (node (lf 106114751733905) (lf 900825483422728220) (lf 106114751733905) (lf 106114751733905)) (node (lf 1827033) (lf 139654620758136) (lf 1827033) (lf 1827033)) (node (lf 136905574121688) (lf 7674638242969750470664) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 86871821664394) (lf 1144050657881211000) (lf 8560081975002093977638) (lf 86871821664394)) (node (lf 94905178115550791936065562) (lf 954849988058759198) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12986944728738600517712) (lf 9150593983432754987092) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424537) (lf 7674593209172499939340) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208417415) (lf 3539285) (lf 1044913185855307790) (lf 11208417415)) (node (lf 57727112241189) (lf 711652306961285144) (lf 8707709976285125509168) (lf 57727112241189)) (node (lf 13893165191) (lf 116553870164012) (lf 13893165191) (lf 13893165191)) (node (lf 1117020816129425576) (lf 1004399485335765034) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 81605370723245044590043142) (lf 878307490654584856) (lf 792724804620124198) (lf 81605370723245044590043142)) (node (lf 90671650296583557193433100) (lf 954849988058529820) (lf 8707800059272789360708) (lf 90671650296583557193433100)) (node (lf 8781650092566125297806) (lf 1117015860944044078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584161873) (lf 720654014831771656) (lf 7584161873) (lf 7584161873))) (node (node (lf 10182981044251920580612) (lf 1335354) (lf 765702100364902436) (lf 10182981044251920580612)) (node (lf 1089971177395601554) (lf 1117005965339246620) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 5973385289) (lf 954873077803057210) (lf 5973385289) (lf 5973385289)) (node (lf 137455329968316) (lf 8707718961494147710984) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 105014166282383) (lf 7084261372214724771856) (lf 6567833617236861780010) (lf 105014166282383)) (node (lf 69823350956087) (lf 1116979577060458526) (lf 69823350956087) (lf 69823350956087)) (node (lf 1876131) (lf 1062965519663857672) (lf 1876131) (lf 1876131)) (node (lf 3195173) (lf 7010555458514021908492) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3195187) (lf 8707709956493916209164) (lf 1138821)) (node (lf 1008894837821472912) (lf 819734300642885648) (lf 1062942977796014122) (lf 1008894837821472912)) (node (lf 1144019871287656606) (lf 139649252048936) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564517) (lf 1071979316391034894) (lf 7852564517) (lf 7852564517))) (node (node (lf 92918464454789) (lf 3228009) (lf 1062937482922655764) (lf 92918464454789)) (node (lf 97318121824393) (lf 1116976278525018136) (lf 1044932977064607794) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 136347495825452) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941613) (lf 846773493344731184) (lf 1941613) (lf 1941613))) (node (node (lf 44533509398543) (lf 13087146012) (lf 96767761121328) (lf 44533509398543)) (node (lf 61027123585039) (lf 139646432804892) (lf 61027123585039) (lf 61027123585039)) (node (lf 123709085573265) (lf 17046683706) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443547861) (lf 1044923083607834632) (lf 16443547861) (lf 16443547861))) (node (node (lf 12282224791) (lf 1116999922186387510) (lf 846766893926121508) (lf 12282224791)) (node (lf 1107989974220161174) (lf 954849988058644510) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007709) (lf 7822347334334842257472) (lf 1007709) (lf 1007709)) (node (lf 8121098337) (lf 6936642381429482881036) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 738678309348737038) (lf 1409359877)) (node (lf 10773096719422698307588) (lf 8264961079325340647440) (lf 8560172049193664806954) (lf 10773096719422698307588)) (node (lf 106115624304800) (lf 1144006672785473576) (lf 106115624304800) (lf 106115624304800)) (node (lf 7449927719) (lf 116011228725310) (lf 7449927719) (lf 7449927719))) (node (node (lf 5033517067) (lf 3449251) (lf 8707655917696434176020) (lf 5033517067)) (node (lf 90068884532267570048622626) (lf 10201464856) (lf 936852081955274808) (lf 90068884532267570048622626)) (node (lf 13624713357) (lf 100063074762798) (lf 13624713357) (lf 13624713357)) (node (lf 69826438094895) (lf 104459175182392) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 97317584773263) (lf 1144006675268616232) (lf 127554087092280) (lf 97317584773263)) (node (lf 35737416605713) (lf 15033171996) (lf 35737416605713) (lf 35737416605713)) (node (lf 134704738771141) (lf 13825343566) (lf 134704738771141) (lf 134704738771141)) (node (lf 66528440295481) (lf 6936741458422261956616) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 119307817394313) (lf 109964249923656) (lf 8707908128071660404772) (lf 119307817394313)) (node (lf 11511308765289750265880) (lf 113260301500446) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510321749) (lf 954873079682203720) (lf 6510321749) (lf 6510321749)) (node (lf 3293449) (lf 6567779557548658819084) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 6936723447322287325198) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1008885488885170192) (lf 846773490995888176) (lf 88859811120682653817520134)) (node (lf 13490495621) (lf 15033172012) (lf 13490495621) (lf 13490495621)) (node (lf 108807751488355205487820840) (lf 950363985986175012) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731940491) (lf 107212047761424) (lf 792723705108496420) (lf 9731940491)) (node (lf 59927477723179) (lf 7822347312344609701912) (lf 8781532987974186729532) (lf 59927477723179)) (node (lf 100949364644900102929465358) (lf 1008916274136809518) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211049) (lf 1062972121565462608) (lf 7584211049) (lf 7584211049))) (node (node (lf 7674638256168252833928) (lf 105564055535662) (lf 1062977066146562152) (lf 7674638256168252833928)) (node (lf 12886352016) (lf 105560632983580) (lf 12886352016) (lf 12886352016)) (node (lf 1728711) (lf 1144014369366425654) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 6936777487219280986120) (lf 2089211) (lf 2089211))) (node (node (lf 10478164998020038606868) (lf 684626315713904656) (lf 6936777503711955402790) (lf 10478164998020038606868)) (node (lf 33539064438813) (lf 7379562407478526738462) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709958062240) (lf 9372062998708729348180) (lf 123709958062240) (lf 123709958062240)) (node (lf 3391773) (lf 765688906225369100) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13745036271623) (lf 3539287) (lf 8560136005003482988558) (lf 13745036271623)) (node (lf 31338833174537) (lf 7600770210677578252312) (lf 8560145030894435418160) (lf 31338833174537)) (node (lf 40136939708425) (lf 139646432919596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925227) (lf 950362886877184042) (lf 1925227) (lf 1925227))) (node (node (lf 87420906365063) (lf 954846689523949592) (lf 882796797167697958) (lf 87420906365063)) (node (lf 61026184060971) (lf 11274616860) (lf 61026184060971) (lf 61026184060971)) (node (lf 53331750412361) (lf 1144050653250650158) (lf 53331750412361) (lf 53331750412361)) (node (lf 111225344864161882050265136) (lf 7010402333927667777544) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 116558434312338) (lf 13826023502) (lf 8560054952304818077732) (lf 116558434312338)) (node (lf 34638441930803) (lf 1117009263874179100) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 1008919572671742010) (lf 8120967257) (lf 8120967257)) (node (lf 8523800687) (lf 8560226073697495678984) (lf 8523800687) (lf 8523800687))) (node (node (lf 8191075032088930599054) (lf 756683905322778640) (lf 7231916403891613597738) (lf 8191075032088930599054)) (node (lf 34638576148527) (lf 1116985074618040360) (lf 34638576148527) (lf 34638576148527)) (node (lf 1892515) (lf 950356287794053132) (lf 1892515) (lf 1892515)) (node (lf 3326245) (lf 8707655913298387664908) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 8560145011103226118156) (lf 1138823)) (node (lf 1008911880453030032) (lf 1008885487811018768) (lf 7231970447087142141994) (lf 1008911880453030032)) (node (lf 1581121) (lf 864783494948585512) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 950352989795991572) (lf 15638241477) (lf 15638241477))) (node (node (lf 110512261243017) (lf 3244397) (lf 6936714443421567451156) (lf 110512261243017)) (node (lf 128104984289445) (lf 927825091356901400) (lf 8707709977384637136946) (lf 128104984289445)) (node (lf 8560262142083443769480) (lf 475182) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13429734148749317144620) (lf 950367285326413872) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 44533509398537) (lf 900827138461597726) (lf 1044931881311469616) (lf 44533509398537)) (node (lf 1450033) (lf 105557411610652) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 123158187999296) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147447) (lf 6272631650169745866760) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759301641) (lf 123158389325882) (lf 1071946878650089508) (lf 31337759301641)) (node (lf 35737953558569) (lf 1144001175226777630) (lf 35737953558569) (lf 35737953558569)) (node (lf 614427) (lf 8265096213702441074752) (lf 614427) (lf 614427)) (node (lf 1729451534196801600) (lf 765699906978791436) (lf 1729451534196801600) (lf 1729451534196801600)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 87970460139534) (lf 2483200005)) (node (lf 10773348923200854310916) (lf 1116971880478621712) (lf 8707908131370195288106) (lf 10773348923200854310916)) (node (lf 565315) (lf 3892690988) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 129756533358700) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624254603) (lf 3359103) (lf 855765297222058004) (lf 13624254603)) (node (lf 15704875170) (lf 7822239225953552613400) (lf 882809985133166648) (lf 15704875170)) (node (lf 15906513037) (lf 123151745237038) (lf 15906513037) (lf 15906513037)) (node (lf 110621361578709332299202606) (lf 129756532932664) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 97316510998665) (lf 100066497314860) (lf 936852087324147772) (lf 97316510998665)) (node (lf 62126769446953) (lf 100059450884124) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098997070630109332) (lf 14227996756) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121032761) (lf 8560054936911655288840) (lf 8121032761) (lf 8121032761))) (node (node (lf 972865490711134344) (lf 1117009268907638868) (lf 6567806593440074252326) (lf 972865490711134344)) (node (lf 34638710399019) (lf 136350046027806) (lf 34638710399019) (lf 34638710399019)) (node (lf 778319) (lf 1117002666804641864) (lf 778319) (lf 778319)) (node (lf 3375377) (lf 7231862344203410636812) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4764803079) (lf 3359055) (lf 6936768483318561112078) (lf 4764803079)) (node (lf 1035927981128999074) (lf 1143993478645940240) (lf 1044931877552980016) (lf 1035927981128999074)) (node (lf 8412670170696942895236) (lf 100059450884140) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108807751488355205353373736) (lf 1062972118612672548) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 25840603766799) (lf 107212048302096) (lf 855774099891798052) (lf 25840603766799)) (node (lf 59926672416805) (lf 9371900836136794882072) (lf 8707908141265799938108) (lf 59926672416805)) (node (lf 131405666967751) (lf 954876376337989678) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584210993) (lf 720652915320127496) (lf 7584210993) (lf 7584210993))) (node (node (lf 10134659219) (lf 123156241842222) (lf 6272640672762163413028) (lf 10134659219)) (node (lf 32439284424723) (lf 954873077803057180) (lf 32439284424723) (lf 32439284424723)) (node (lf 2023647) (lf 8265042165009354391606) (lf 2023647) (lf 2023647)) (node (lf 17114816747) (lf 936823494652919816) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960965571011592206) (lf 927820693310242832) (lf 1062940778772758566) (lf 10551960965571011592206)) (node (lf 1573053) (lf 9371810767442782191646) (lf 1573053) (lf 1573053)) (node (lf 876645) (lf 1144050653250650224) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 7674611223571009454092) (lf 3522845) (lf 3522845)))) (node (node (node (lf 40134926082057) (lf 3490139) (lf 8781505941087655018510) (lf 40134926082057)) (node (lf 26940786647049) (lf 756688303369289752) (lf 7674728336952530599984) (lf 26940786647049)) (node (lf 57729796874249) (lf 1117002666804314156) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449960491) (lf 950367284923760682) (lf 7449960491) (lf 7449960491))) (node (node (lf 711647915559436422) (lf 1116999920173121560) (lf 1098969579281874982) (lf 711647915559436422)) (node (lf 34637904994319) (lf 1116985074618007580) (lf 34637904994319) (lf 34637904994319)) (node (lf 53331750412305) (lf 116560447045686) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577880243) (lf 6936642379230459625480) (lf 16577880243) (lf 16577880243))) (node (node (lf 1237015) (lf 15033983072) (lf 792723698129174564) (lf 1237015)) (node (lf 65424767508519) (lf 1144037459110920220) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901657) (lf 1117009263874179130) (lf 8120901657) (lf 8120901657)) (node (lf 140204310388927) (lf 8707908112678497615880) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 8191210140077751713934) (lf 8264898028930557345808) (lf 8781442906086034505770) (lf 8191210140077751713934)) (node (lf 69823216705583) (lf 92366493302824) (lf 69823216705583) (lf 69823216705583)) (node (lf 1990851) (lf 950362884863918092) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 6936777489418304241676) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204363) (lf 3326265) (lf 7674728317161321299980) (lf 1204363)) (node (lf 352291) (lf 100065222246416) (lf 8781496949281563050026) (lf 352291)) (node (lf 4362575929) (lf 9150485872852442087464) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 116009483894820) (lf 15906676901) (lf 15906676901))) (node (node (lf 7379454317793297612932) (lf 3375473) (lf 6494019607249497178132) (lf 7379454317793297612932)) (node (lf 1044931881915957412) (lf 1143997876691910680) (lf 8707718984583891894322) (lf 1044931881915957412)) (node (lf 1695947) (lf 14227767342) (lf 1695947) (lf 1695947)) (node (lf 1941739) (lf 1071972721602969648) (lf 1941739) (lf 1941739))) (node (node (lf 10035389090457605734408) (lf 1144021518340046878) (lf 97867272749106) (lf 10035389090457605734408)) (node (lf 62125695688749) (lf 136347495284764) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728707) (lf 113263120072776) (lf 1728707) (lf 1728707)) (node (lf 16712130791) (lf 7231862342004387381256) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560988180) (lf 954870336271843392) (lf 8560136017098110894116) (lf 10330573028832560988180)) (node (lf 66524279136297) (lf 864777994169073694) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056415) (lf 1008911877164236864) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 855771899526365196) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 1044923084010487822) (lf 10000343173)) (node (lf 1026913085091496068) (lf 864770300809052176) (lf 9003083058147849257002) (lf 1026913085091496068)) (node (lf 1630403) (lf 123151745138732) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 950352990869733412) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476885643) (lf 3506559) (lf 8707709960891962720276) (lf 11476885643)) (node (lf 26941055131685) (lf 7379562404179991855128) (lf 7674701321951836094524) (lf 26941055131685)) (node (lf 129756332376204) (lf 900825483422728238) (lf 129756332376204) (lf 129756332376204)) (node (lf 139654017663206) (lf 1062965523153518652) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 114910844559501) (lf 123158389325868) (lf 1062953976402378814) (lf 114910844559501)) (node (lf 91882494649641645491191848) (lf 1144014369366392860) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 974919) (lf 136354475212896) (lf 974919) (lf 974919)) (node (lf 136905708437736) (lf 792708304966385672) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 3959660571) (lf 1144037463741677664) (lf 8707628905994274553894) (lf 3959660571)) (node (lf 94902964506261946789871642) (lf 7822239229252087496734) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827023) (lf 9150539936938691559502) (lf 1827023) (lf 1827023)) (node (lf 3522833) (lf 8781388846397831544844) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 801718802756026382) (lf 13355786375)) (node (lf 1384489) (lf 864774695634042904) (lf 7010609521500759752752) (lf 1384489)) (node (lf 13893181639) (lf 100063074762796) (lf 13893181639) (lf 13893181639)) (node (lf 136904835899561) (lf 950362886608748582) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 43433863667727) (lf 107212584615960) (lf 1062939682751217700) (lf 43433863667727)) (node (lf 33538124849165) (lf 86864505847836) (lf 9003074060844199149628) (lf 33538124849165)) (node (lf 131405532717199) (lf 116555749425198) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695729) (lf 7010393326728413020168) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013756563) (lf 139648916504622) (lf 8560036937906308562980) (lf 12013756563)) (node (lf 11289920815357025861650) (lf 1144024264971190300) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2023575) (lf 9372062982216054931510) (lf 2023575) (lf 2023575)) (node (lf 16443613373) (lf 8560136001704948105224) (lf 16443613373) (lf 16443613373))) (node (node (lf 86441664369572064459407374) (lf 711647909048991760) (lf 8560136018197622521894) (lf 86441664369572064459407374)) (node (lf 35738356244511) (lf 954849989938020382) (lf 35738356244511) (lf 35738356244511)) (node (lf 1892581) (lf 1004399483054063624) (lf 1892581) (lf 1892581)) (node (lf 3473695) (lf 9002776796880513089548) (lf 3473695) (lf 3473695)))) (node (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 765699907515662356) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 9371702677753190219800) (lf 8707800048277673082928) (lf 57727112224777)) (node (lf 128107132035271) (lf 1144027563506122796) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726091) (lf 1071972721200316458) (lf 15906726091) (lf 15906726091))) (node (node (lf 927828394321764486) (lf 13086588956) (lf 846770199171924010) (lf 927828394321764486)) (node (lf 25841409253391) (lf 100059182366748) (lf 25841409253391) (lf 25841409253391)) (node (lf 62127843385361) (lf 139650191573046) (lf 62127843385361) (lf 62127843385361)) (node (lf 1675405039932162148) (lf 738678308946083848) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 3691241495) (lf 1597552) (lf 8560081973902582349860) (lf 3691241495)) (node (lf 105015642841255) (lf 756691601904173086) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564368537) (lf 1144037459110920250) (lf 14564368537) (lf 14564368537)) (node (lf 1148553160883421374) (lf 6493893502061884063756) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 106113677910161) (lf 9664036880) (lf 7010564482205951082538) (lf 106113677910161)) (node (lf 69823216672799) (lf 11274764328) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315726437) (lf 950367282910494732) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 846753699786588172) (lf 3195179) (lf 3195179)))))))
set_option maxRecDepth 524288 in
private def p35326 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10dc293844886d300641b542af82b60ab6114836884834bc479a8241055e30cc1568c448e7f1e9c45542bb8e7e152c3a342af85763d1c1578f6525e23cd41759388855f0abc7ae8f5705763d1c210824126a2311a447c8ad111d0abe9788f3504820abc7a9841d87723112157c2bb1e8e3d5c20e92f11e6a087c1208ef11eca0bac1db82ae9de34cd49788f3504820aec7a3822318660dfc17782ed1ee63bc431e938f80c609721e9c61926b50abe1e982aea71b101435f538b8be21afa99ad2f105764cd49c4c24118651e663cc800aa6a3109c78652f184820aec111935105721a0434392f118a14e1e10e837106b54d4600780b526a120b6456882ca6c707b407b424185763d1c120861f1ee20b1479a85e104460b749b1534f8da6193a120c2bb1e8e088c1208f7105ba4d3a3cec79d112a1a4a9c2c8ad112d09061118241269d4e0e3ae80b69ed73dac1a152ed886e1834293844a901b088c976424185763d1c1618f3504461a044068240a61312b42d6480d85763d1c1618f3504464c223e5c8b110191ea63d487caa703169c25f537f80ca15829bec0690ac14dee3188668a6f318c43335377886e112c381937590864dce44d88a890571a2c26143d390560f4a9b6c695067e4db444a470187421c029b8c223008e08ea9b7c06304b14db645988088f43095412b80170f414dae311935f844608f29a9c01902e51fd645887f08f3f1e7c3fa535184460904312861f09854bbe21f806509c218ec234467d8cfa19fc2d64f75817216b27b7c33f1ed71fc445888069e5311042d64efb83220e4a1b3c2230c461bd4120801106cd1ffe11193528d3722cc3ff42bb85760a2434d480f8512088c407823f0bbe17849af480f801a003c12c87a18bd20ae234dc68b1ed6088c11e869b0475126601c84370f410aee9778efb1eae088c794821d09323dd431182bb1eca0dcc11e824104be0a5c00780111ede18b49b5935104961fcc3ce880f26da4d547a9536d82a60d629a8c2fd26a23cd29b5d3551ea60eec15a8f34a6d3188c9b3c223001e09029a8c30b06124d429b2c623267f088c99f482b8ffa20aa9adc22304810aee24c8f750576188c1118241008e013c26142bb89323dd415d875f1eb90aee24c8f750c46088c15d8c391e6a0b349a7cee3267f011c12042bb87924cfc11182bb1e6a30e634082b685770aec794935b1de20bfc61c44999e5212649b28f5306da229e111934e8f3710f4027862508ad12669778efb044612642938f6b009e189412044999e524d9c14b8f6f1eae1cd4300825f043a4da43cd87f109320164778936b10321e744538704a6d73d5c1d6841726b74d6c78645398afa14e29b4c601114a1c129b3d2ef1df61a2c7b5852700724d9a3fec8b10ff94d9e30684371eae1ccc3d0c70511521e84421844aa6cb08749778efb1eae054c378837106ba20343cd88a526ca1a2c7b5860d0a4e1ccc38053659eae0dc410e86f125de3bec0a9835d101e1e743f9880d0f36205c12f82971ede1cd424c83ad00b23c3420b8ef126b704bc1a752ef8446012c9778f710c3e0902977d35b1dc6012c7ab8223048208ec2fe86190c460a247b78f2925de3cd47ba873504be4d94069813b1e194d96316801f01623bc49a587f10f3622940b985250e094bbe11192ef26b64d8e7719361816a0ae29afc25926bb005c15c535b81861a3c0258223048218942615359894612fa9abc8ad10811a6e0258efb008e3b8c015800f086e088c2f085fd0c3e188c7b88f750a4e112c420879f112e0ae479a867305a21a6a345c223009e189411f42bb88523c3211bc60b006e08da060c68b01820aea9aac6f506d14d4e31186f506d2004412053519de23dcc05d86c4a69f0d8c1b280110bc609029a6c5790b994d2e10f805905fe09329a4c7b7268f22e43ec53458c3a1d8207fc5430fba22bc43540fd81fa005c07f534397ce295406c8dc2a6831bd4388533f9eba107c7ab533d80aa18b41264bef97de192c63b4f3b8dce11dc6db4f319e623cec7a183051e993cee17782eb1ed13cc67958f3b05f23cc299dc2a5053a18643324eef818216b2774d33b1dd23cc41768eee9dd30bdc1758ee8a6773d0c77583031e554ce62a38545017202f42d6533781760af634082bc90a3228c42853359e523d1c1748f348cdb16f42c085170b9919ae33685df0cd54cce19d832315354cc62de85830b9d4cbe2de8507093e1392996c0b501a51216242847d0ac14cae34386c0a65337ec6fe8560a64f1ddc36153258d120ae2991d31f0d794c860e28028893318b41274493893215242494a6f81ae29ba98fc6850d0616b2537ca6901b629ba98ec589036d195e45a88628cab195c2ea8654a637219445787d0a63316c40e685c7262f1f3c45a887ea62b129427553138b7e117c24f850509c94c462de85110b951b1634382bc8d871b142f486c2a61f1f6445c87c2a61b162c0db41b98fc2221c45f41b1837215340d8530b817e0aea984c00f05714c1e31586770d654c1630a8664a6071a7c980c6a10bf52d0697f8b4107962c2297fc3cd07a231a297ec5bb037a4be297dc983130217ea97cc3e525e54bde36886cb25ad4bd65588d1b073233f2979c17f03b14bc67b98f710d9a3d1a05bc0b3016e16b2977c5f50bc24bb602582409f6f3edc01a80311dc13ede7db802d1e3d) (ReplayFast.packedGroup 6 0x160c2c383a28a6f516c3a78353286a0d2c1ec8803074a311c5f694430a6e0cdc62283cd28f920c639e87610c8a1a3c3774537991214dc635435390060e946238bed28da51341a9883117161e4464585810af251ea5c5c791151d20c664485810af220c21a9cc4717da2e2c19b8803074a516c2e08791151e322c2e785cb06a6083428b8143028e19ac63b8bef00ee3d221a9c803191608041a98f3ea62316ec0bd81d89e7f200c6458bed188e0e94a3682011e7e2822620c5b302ca4fba5c5cbed188e516c1d28803289a51b42e08c89151a173c2e5946106a63cfc5034831951a320ca3c8c748f8f2a340b28c82874b311c1d2858b0b0a1f1ca1c8c8a874b516c3a785c1074a1c741eb87790e821d1438387090c6224cc49a85fb0cf61d9211ec2230479200e62387d98f2a31421d2d45b0e9e17046238bed0f8e51cc0df8831074a0e5c6478c8b18c20cdc2e7872903fa081c2e5877b0ef22e2c50484ed07b21a8c2dd947f1882076c3ec87df1172228c3db8803023a09bc18a4831988e51cc1e681bf28b61f1c2e08bed26220cdca2f85cf03fa081c5c585bb07be108c41888b90fb2076c3c8947f9412035c620545f8f22322a988cc4728b61f1c2e08c8f1912173c10383532622517aa39cc47289b31b43c88c6a8f8f1e4ca2645378b7a172ca0983cd151a5184a1f8a07084601c441a9477115e320c3e3853702c6066aa30c2010a2e2e4ca398c74a8b7311c628878b18a94c6ea2d9461192531ce3a987510bf5213e457884e8a57146c0b293ef263614aa1d1cc7318d232045458077074651daa3ec3d7249d20eea3384228faf20ec3eb547b98ee3214a3cc07728ef16cc0b2819b27d64fbaa3ac3c90ec551ce2ba807702f6068498793d0a8e31c843a253af8b8610249d7546f8a3614aaa36c3a507462a3aa35c5b328d305949e742bd8dde0af43ec54678f9e20caa32c67b2831518e8568fed03924992a30c7911921517e5f683a5287e19ac3c88c750c9a495aa2dc78728b55176324864d18e9516e3c58c8ea8b3116c23d545790ae1edaa0ad415033e32040b194558afa14da432c5b310c9514e2c58740a8a31c2c626544f8e3a1d02a26c795191d1e8e005887b0f45512e30985faa89305ec0cf52f38b760ffc9795447812606c2a22c5bb07f64bca3dcc7cf0f712e2e5ca8b8b0f222e4a3dfc83b0f7d510e1d18a82a883500c3dd48579172215a79fcbed066a3cfaa1fc337066a281a79fcf3f287b16049884f3f97da028479f807100ea2a1244fc0b7007a034a15ec8b9113d068e11382bc8337068c29e819aa83716f40fe941aa4b71dc492d543ba80620d229bc51d0a6d4fd628e93f4a76f14749db54398f223222450c8a3114114ce2a6855f0e8111462288532a86f02d47f154358b821c743bd45378e1614daa19c56b2829201641d8804a863228c401542f82ca073aa16c6fd0ec550ae323847a871b127c2d6438b8716157c1c654298e524f72a13c5bd0a2a1742a12c4db01f9508e2de941aa843024c98e541f811a0214014541d8b821d3c39484050ef5208e45a8822902722e4409541b8b0a173a434c8b910d2150aa0cc7230e4e17ea41cc83b1071216e451885aa82f01cc0d0541582ca067aa09c5bd0b9d504631b8668a81f1d443b1540d8e421d02a05c073033908f630c823ca81315b427e85c68fc720ec3f154078a2a173240ac8af102950164409403915e1f1aa00c71f0e3617ea9ffc5c1080e07c42d5877aa7fb05f41f893fca7b316d40e085c710fa22e40bd83f527b14f6e9ed87d8a7fb15c42da81c1014607629fdc7570eaa17ea29cc51d0a714fe61839268a7ef147429b53f5889a14ca9f9c509093e12f29f8c51d0a6522164438884a7df06fc1e681cea7db073c9f5c7cf0f894fa60de817b277e0762051d30f033d0286050800d01454f9e31893e58c2619a29f1c6b927814f860b288658a3621929efc71d27bb17043a7877aa7b722e443e53d98fb207629ebc5c30806063c0f853c58b164f129eac1c501d607ba9e7c56b0a364f3a45bc8b9116d4f4e08281cca7a316ec1ef81c103b1218e43188b510994f262c593c8a79f14b40cf93cd90c622d43e253cb90c622d43ed48658a5a219445787d1039d4f260fd818303654f1e3188778a78b061c0d953c381b204729e0c7070e1217ea3f0c8870fc11f3e45a87cea77f073c9dec7d911721f329a6c5bd26994eee2be8740a77307140f84233807608ca9dbc44d0a694ed605a86c48fe301f43f888b10f554ece320863f0ac14ec634386bea75f1ca43bd53ad8c021cc432753ab8bea17a402e82589ddf089c9858eef0571225e30986668fd3185433346958fd222b444b8694a6c3089c9b053a9824a034a9d3c68126c14e9630993a3a62619929c7c637271d4e8639b864ea73f1cdc367864ea73b18f435f539b817e16b2416c82d0fd14e662c38560a72f162c0da535d8c7a1a1c9ae825c870f0fbc619436984521bdc1c3836904b54e5630986370522199a1b5c22906d54e4e31b829126dd4e4637a82aea713056c1b1c22906c54d463a78762a66b18c435f52f1875a1f9c45988189ee7079c2054f6581760ae2225c43708953d5e069800d01ed211643d88449ea71fd43f24ef1896216b2230c461092d30066008bff079a2bba455c04502d522a623180288f4f226c45486fe8e8f)) (q (ReplayFast.packedGroup 6 0x500c43e8bed033a171c98c84fb18f154d69ef842d18c62e5c637834727fa0e745f65533868e10b2a98c40727bd54be49e893f0ed20aec309865b293154b6a688c68aa570c9c08e552987e222b2a93d4b109a150160cf94052a4b16bc2e355238e9e1c749ef8779084e513c3a287650e121c1c3189514aa431e3c3c48c92990b1e3c6424c65971a3164a688c64aa3f1dec3bf944f0e8a1d5c3aa86310c2a17eaa8ec7831919546e1fa81daa9a7534c330c65d0cc217eaa8cc61b0e21545e9a394c0aa2b19ec2fd54cd81b2533426755138cc61d12a69c06d0332534aa65c0d903ad4c66036819929964c62a60c1c1298154460be817b140207fc5c3550faa1e2a242b88c80aa1f15ac2b28a8aaa1b1aec35c85faaa0b1de43bd86a307b25414268550b837a4bcaa84c1bd03b1541e2348560aa0b21743f181da88df146c2dd817f25e61f6c23787dcaa070f5c3b2550189421a32a7fc053001553f605880d2a9f7117c27154f9a60653de6398760a9eb06f40e754f38abe06caa78c04929df188422b54ed81b2076aa75c4570c3a12faa74c06304b922be22d88aea9cf4f6c2e354e5a78e19a2a71c091036153863a794df8e3a1de2a6ec091036d536e32f85faa9b3157c0db54d3a9a651ba441c85b1105535e0c181b6a9ab14b432b887f0b8d534e2218494a9a30fc40e0947ca99f1c6c1b254cd8b2e075aa65c44328dd532602e829ea98f1f3c0e654c582fa0e84a1954c3881207c2a60c3f9262122d645a82a6a97f05ec06c819d297b500ca4d54bb88b60364a5d949a9df73bec29654bb909e11eaa5cc5a709814fa69f4819aa96f016c04d54b582f622be06c88aea96700640b554b190b61f7aa57cc730b5952b69ae8494a95712ec0248456a95351d40e754a7808a034aa52c54310a211eaa51c697294321e4446549f807e026aa4ec01f02d5526e3ee8859115d52666398762a92f05f41d081a0a92b186c3a1549382f606f40eb54918eba16b2a47c579282550ae22d942aa91b062401448bd8f4a22f43b9446f8cae1e94237946ea91719143a15489893e138aa43c6ad09a152162c185d2a907165c266416183120582431c86308f1520631e825ca8f71d3c3be546d8e521deaa1fc5810b953bee9e6819c84a3094477d54098af2172a9dbc57b276d1f063cc87c0a7d31ccc29653e1809e18949ad53d98e9e1de29bbc5b128f54d762ad8744a67b127c27253198b0e198c24a855b0e8530e625485ac918f160c2e548c598e61de245cc663092522d601f80430a69017e02f85609167114c9f848b18c36187439e855b091d22be2db946c82d315fc0b448ad8b764fa2451c5b327c122763069376913716d498c48998ae24f62194c329287d22562da9408846718441194893844a30e23d0c2270f4122261138c38910f1824225487b844e4d721aec273267908de10d823683b716ec0ed4249843a0922110c22106b90d6e110835a86bf08841af435984420d62126c21d0499092e10e824a8563087c15842b3843e0aca223c437088d112621b8448888b10dc2224231843608c2266c5b7099914b628d852c8a53146c29441df8b76077a0ebc5bb03ad07762dd81dc8ee716e43b944d18b6e1342267c5b7099d08d610d8234845f086c117486d910e21b23eac8870fa91176456845c903722b440d483f916620fa3f3c8b30fcd21e645988949003228c40047bd91461ef23d2c8af0f49215645a885490d722e4435482191722082417c82f118d21de417889c90eb20bc4494847905e211a3dac87b0f691ebe43d87ae90e7226c462481d913620722eec8b10bb91e66458879890e322c444c47b391621eca2eec8890bb9166e43c859a90df21d42cd486d90ee166a435c8710b352156439859a8a8721b42a1484990de150a3d2c86b0a85127642a849c88bb212422e400b8f4a002aa3fc62d049f0874127547d82fe07662dd81d8a8f715c42e3c5b50b8d4fd62bd93f4a5f316ec97c53c78b824f1aa03c5bd280d51c62c59470a773170c9dc45cf8b82173a1b4c63f06d14bb601c92eca71f08949c74f65844e3d929b7c22526dd4ed611393b4a66f089c99b53418c464d029aac22926a951e631e932aa64b089c99253158b7e4c52362c2270d89115e21e84568df7148437d530b844e4c2a0b0c52302c108fe111823e8477088c11d425b844a096a12ec22504b90ad611382b48ba316f42e845cb8b7a172a12cc22504b1095e112825684ab089412a453b8a3a14ea29ac51d0a6913962df84e48ba716f42e94469887e11a215bc227056d0ae611382b889cf16fc27344e38b7e138a274c5bf09d113ae2df84ea8f0317043c047798b821de23bec5c10ef90d961148364a8e7061c98641f58b8607d20f7c5c303dd07c62e181f083e7170c0f9477b8b821dea3bfc5c10efd17362c085cca74f089c9d35393844a4e4a060c227018107de2e181f6a8db075c2cb84cca8c300640b8545f893e12faa2dc03d013151360a180a088a314743878450a78f1c9c9e354438e9e4ebaa1cc5bf08be1582a0fc8230fb505a60d981b702d2507a9eac5c327a950d62408560a7db149c75145cd8b7a14442e653858e3a1d12420d38510813cfe30c86689913061c0da4b8b8dfa1d02075c0eb01de00a2401c0b9038d14de9f6819a874b127c1d1c50709750d4e5f68c47074a200c1a985370afa) (q (ReplayFast.packedGroup 6 0x25a449a950f129555ce07986c0aae31e3c4a0556f8c3e4d7aa74c013002a5062519c63d29d1074e63480cb1465072e0e5859103a555b60b58029087a14d2ab5c04d0051559e6298ca51a1a0ad41f795668b1b133c2c685c6aad30c7487c556785564402ab2c77d0efe1c9c9fd41898aba06240c684e501ea00a2ab1c04b0a755586025804f0a691e0612e87270c7a1e022c9c08f0542011c0a744cd8fbe216c3ee85bb01b2116c3d285930999531ea6387daaabb4fc4aae93f68df30d9437c86f70ef5557e0ea820eaabb01340b5555b900e0d0aaacc2ed05f6442aaabc2f321e9555602280490a6903aeaa180eaaaa731cc3b240c981920df2075c0eb2643550c0fa81f3031a4c82aa8c04718b5553e05880faaa9b169c25d554b8a9a157424a55498e464c0a078c46701e21392aa3c2d722d555162f88710aa87070c0c481f082c3070c0b053018cf64c02064c2f50ee5031606480c4aa83194403e953f8f5e2242a9ec78f15a554ee527878314a554e63c18b34aa6f05f40bd8ba8919b05f44665519a7ba1d3c39187632a321d92a46c18d2919028e0b2856b037a028aa9ad4130a9615349ff552f8b02145c24b552d880e1deaa52c5b708b65292a94cd450c8e34a2a34c5b302fa51a2a91c1bd262154862bb8073292d5476a9381de814705fc051947caa23116c245550f87de0aac8ff54d38a9a504aa62c3f117715186a3094d3298a47ac16f8fcaa9a70afc16a82d31fa1531616382c91fc95186a3091791f5a0b348b15461a8c23eac16c9168a9830afc16b82d3243952a616382cb24cd518616182c11f6550566318665280b17ac38853fda4d63fcc16691f8a7b70034a3053d380964f3e311935aa7974f2c20083f717754f2e5cd83f919514c6698c83f307fe2e726afd3cb1a9a357c1fb8cb0a7974c6465d83f117494c661fd83ef07fa2f32987c3f122454bce6518d0b055631426bfc7831afd32360bd80a3262122f622d88bc99172b4c3c18ad6891701cca5f447f891611fc2b046358c6a18cc2b04c858b5e14b2640c17b014531be6318c7298c3318462b8d4718cb1e246a14c638c2a3232630cd411a7a1e0c69f482d94521e0c51643d59a1a343c3c18d0a846308c441683d498b7187c9ad4c5798ae31663c787851a89315e69e87831a8130fe2e185c108292e1e0be819e9403003c15c48cd82f62f02465c33f117f1a6c404489b8ade226a440c7cf03a11a9e0bd94c10fba1ccca01943282eb4f6ca92416f82ea00440b746a587422e1a02bc05718a1166e31b825c80af015c626445da61e5342055c00f0135015e62386a50406082c57e80570b361e0c5418b850ad605940bd86a708721bf422e8c6d287a530463b80ab0fb91a9e0de856b02ca16cc504845d0dfa14b44309347262210044fe459b80ae507462a446f8dfa11762c1940c887305ec0de856b02ca16cc77d852d10c2219c9a387d727a6075a055d4032815015e5418203041622043c18b850ad6059402b8a0118c2160c353405782f606f42dc856b02ca16cc28d871907fe4bcc45687db0fba1f843f183c90f9e195ca0187a5117e0734296819d08721bf423780570ec61d242cd877301561172440c203170a15ac0b285b3041606f40bd88810e5a232c61f8c63119a1d3c62c80731df61bf43998763079214da61fc17b037a05942d983a1298a4f3c3e187c50dfa4d1c3e794d1039e31bc5cbc3c926a1232e0b285b318ca4ff450593cf0f8a1d3c46548cd8b021a9a465c6fd0f9e52a2440c17b0ad60594465888118c250f463b8073033a1f0c9a394d118d922060bd81bd0ad605942d9858311024f7c98c83d90dfa07649e5852c9197082c46588cd1412282c5c8c5832a451a9ea1e85cb18b213b428380730d4e316a440d43d0b9631e4276850700e631fc353c45b297d1a9662386a5190232146408789190e514498c46a5988e2e5c440941d2a425474645445d8d521a9c352845d0939031606284470017211c0054a8b808e034a440cb972a1e2bf44408a8b0f1e2a3a440cc47172207fc61f8c65282a05942d9878f2a4214044a3894518c21d3c20393dd2a4a05f41ce877d0a96156c391887f1102315c5f68657280614b40ce86fd00e61da463b867b29a530fe0b28c4f0f1e3184504817d0a0250125c8cc47041e040ca888b91187e505662e83a1191530fe3c78c52972305942d9819f279e1f0c3e286fd268e1f3ca0a8b9118ba06f4a228c3ea82b1e3ca0a8b95079253d2a0ad3512a414ff650094c51411315e440940310fe1f3c0b285b30792073c0df8c5698cb28041d08a0898af31b4a628c56972f2bf4a878c47172e313ca0e878918a92e5e5cb81ff2a6231946274c8d8c261da2632c5b30f12282c5488c630a0205940be952510fe220432b94030a5a50cc0ce86fd073a01cc15d8bed0cc631e25cbc20f02062e5c37e8709189e2a0c3c485b302ca54442968efb279e218432b934710fe171c27d86ed18aa1d3c38e93df18ca10a42c38745278e198c5f6825726be09bc13d9158972f083c08185b326322e5c5458b9118ba32340b2951107fe22b4a9683c90fba500ca0a839d2a5e2fb25cbd3190f122e5c5485319a7be109c9a84b97820616cc0b2951126320f2421393df18c62e5ca948c6ea63305942d9953507b24d446318b9718de06f40ec93fd0fb61f749a3839d0cae) (ReplayFast.packedGroup 6 0x28ac2e580cb09da072c0cc811e810f074c9ef90b3126a2ac41ce8c0d070e0dbca0e8b33037a51f43ed87cf08560dc48e283c90e9e082c69f85b129ea06647a180870f0124d60e98387283a1be43a7877d27be314c49a842b189a4aa4686493583a60e1ca0e86f927ba15442a5874f0efa4f7c2e08ff5166624d450181ff03f631345c48ae320be05bc8508ab1186f059469c4b8987763432571cfcf05aa0b748b391d72689280e9ee874f0efa24d40e990b327be27966578bb6926b559c90493b515c5074e8598387085650749ee85510abe152c3a7877d0b8224d40fd8205041255d47f081d314062e244f28ae3a0020b5416e8ae293cb27946268fcf057e0b147d891d720052e265c482d505ba2b8c1f88ae101962782571d19123ae4ae2501ca0317122bf45c289ff189e06fc0bf856f0b622b8a5c4d0552001280e5808b89140631a40bf81bd0ade16c4571900107f630da571c107022a075ea7381d683a73f8c928905515c627940e9878f18d5279657180cb13ca0fec5084ae395c60fec58a4fe18df215443a7877d0b8253a4ac1958506de3f8482a8b2501962882ac2cfe70e6649d43af9271251a0b448f65583989e55f63c78c50a9d30f24a748c4515fa2e144ff8c4f037e53442b785b10fb64d1c3e7887d03a204542e34ffd858a0b0cabd91d71ff955d605b80d3007a01140da556d85ba489aa74c7230aa2152c3a7877d27be1704626929120aa1cdc3999223244a48ac3af86150e22489c82f82dd1fa54a46510831d192d41561f883ef173124d6859941d20aa24d41d08a832b020c7c5574935a0aa0e1c9ee874f0efa105c948893529d20bac64b54e995462c944b385510e9e1704ab693450cf64a9494694e8aadb2a8c5928c4505ae31348b3918d29d305bc683816521414d16626920e9feb3fd494691faa3af19ec30f94e926b53f0e8ad91d72aa23f0a948d055070e4f7420b9291126b24d41118227126647368c882bf241124d63a7877d268a4824ab38057126a473433d92f30dc64ae2ab3c2bf058a0b0c8c8950fa572554480053458aa21d3c3be85c125194a4682a90b3070e507437c874f07e20fbc9a2929106f20eec8dc8c3317322c443c081ff001a005c0698a0d01963f3a952c54b0e9e1c3c9525291a3f630cc7fac2bf058a0b0c8c292912aa23fd29a2c74f189a1df282ad0b3070e10aca0e86f90e9e1df482a9345189a4aa29a2d41d27ba0e1c21590b320aa15443a7877d0b8256149a2928d23d94d161f79580a0ab41541d08aa2a0ab1be43a7877d248249441bc91c1146641549a28c4d23d14d161818c96a62f02dca53470f8e1e4d149f852a9a48249441dd91e8a54b4734011956ca5474c5c0e850b3a83a0e1c21593df19fa33ec3a7877d192a33c462182ab063e31348f6878f07ea33e41018ba8870f0e1ca0e90b327ba152ca098cf925271e3c67d528d81824a2e3439205a61616b28c6c54b044655849ad85e10bca4732228c31f23d90e1e1c390b308a24f742a594130abe1d3c3be941d231a10cc6269223240a0dbc87e5205989a48149045223a3ce1e3c9795205989a0dc439b90ed051e0a440db95852449463622893dd0e4e5074902836f23194816a0e93dd0e4e095c22890ed06e244aa8f3cca1055634228d2d223057e46928e6c74f28321c3cabe8760a31b44ac1bc825721d145d6165908e870f3114859941d27ba1144621855f0a9610cc1c3836f06e20e7c1d090ed17da2a0c14781b6870f0e1c89550b3a7be50749ee855f216633f49dc9566a16750749ef84510e9e42cc67e912b06e243b43c080172acd42ce5db8cfd195f0fc41fd8cba98bb0a5411d44518e9e1df42288c4d8d0e0ada228c451283a226e37c93df2a1d1f1e3e3889b24920afc8c6489b858a0b2c8ba47e9803e05ca3e3d20323ce0b5c8b24451a7ba1c9ca0e889b04ae1f1c44d957527ba152ca09941d0df21c9c2af93df036e06cc902911f08a21cdc39992a30fd24aa2228c03f0476114462682cb17da09f413191d0989b1cdc8c54451807e08ec3358667012611440b9801f01a6313416882cb1f5d31365f6839f18b91f1e44d9575283a1be49ee87270e464f7c945816f240a32bc94891cd2166560c3e392a52526186430b9185251a0b2c2938c4c8f8f1854311928f230a1b6c13382cb0f8e2bd2657d41d0e9e1df437c8caf2b01560e3888667254948168fd87370e6648043f49204a517226c9ef941d2aea1be49ee87270e9e1df43b0870f2b1232bc8fd87370cce4802657d583195e4a2aac4d41d0df2447ca0e958091374f742a59413283a1be42af889b223d55b62a594e92aee506400e956ca0bf02dcaaa80d2995f0bf418191cd1466417a44dc433068e43ecac281b70366025c0b1958925e630cc64d8c9719422c4450684fb037e032c44d4c5f995e1e3c6564c5d98ba1e3c62f5589a5e6561c155878f189d561e3c78d08ab0b5604ac1d5830742310c1558cf0ab072a0c1558aa2ab0332541d08a92aa1f314c67e8d0d2a1e3292abad3dd283a55d2abfd3f102e555d63a7877d0cf61be43509574a54b55fc9528733251d55fe39b8731252555f62a5955d27e21874abb557baaf63ebc15f8fe0aaf70b241619174aae324f4ab88944aaf319ec77880d3038e55cc0fa5577804a009ca0c5575aaea50644b189671266543c4a4557592ca)))) (q (q (ReplayFast.packedGroup 6 0xd12764c10500a601e2707c1b90ee538363fa9200929b3d4c90042f785ee383417c894c9c1b383474a42f79c1e3b2417b8ea0a603183c37886fea5cb096400e85fa9cc72bcc3c68af89c1301548e8494d861e0c2c704894d1cb5383617d82f51c1a253473152a98c7a096294ec055049d47f62df85c323f948fe2468518a45718ac328520180b20c348e851fd824203f28e8c62f0499462e2df85c10d852e9e5d38cdd01b2287275ac5d50bb24db274cc1350539394e05d86c4932b1594a92493990ea1fea19ec9390679259631e936e845f00d4117494d8b7e170c05d8063020125064a08eb51d1209e472449438b161d124a0c9411d3209f4722494184ea0a0c729493f927e49d48fc8305251124fe49f92e505de48aa49fc2eb05f248fa04fc5870b16027a49ec06900c6139249dc67b0c7a265249cc8bf05611a5e2ea85d90d2d24de03e8931908e1ec237cc585040e501a1c4c55f0ef21dec31e838904b9179e2be870b27e110c624486170086115a10cc6132929074e7f2917905c6499a043c74f04321be49ee85e50efa259410c86f9002a17949ad808704321be400a802303a610bc069813b0859074e04382190df24f7401381d30e465074218836b1f5d10c62e082190df211049ee85510e9e16b44a182190df24f7c4a3802700464f742a584310f1e24fa218d4130406071a10cc1d3010e4f742a5874f0452088c113821908623ebc3b289370966172a218c4b90ec9086610c8087086254cc4a093df128a074c04393dd0e4e28dc5f68649129910c611380870452088c01280130042074c9ee87270aa2157c3a7877d0b823ebc3b28431027655e210cc08727ba1c9c9ef893b146e24ec11380870452088c10c85e703a64f7439393df04be461c7d7893123124a6c01d861104661fb4422844708d6199249bd3df2ae124c649c941d126e0fbc498493b844e021c114822303a624ec8c59295253a480416383b7127124ee11382230452074c04393df230e3ebc4a289410c8e24eca1e878f1279461e009802101a525361138229044a474494a929d24020edc17e894c9807302c3238c02a2cb459490d919f057e49928b2d16505820b4c8b75165a2fe0b1c8f94ff78d421d925f7cbed28ba2fbc6474fcd89ca1b027d7cfaf1fee47f416f8fcc9fef0b1c1648ff69f5f45948c382cd1f5d4a96952919d0592402a952c2cd058e3ee2912d2191fae0b7c8b6489ba44a226c7e882cb1f65226e168889aa44b403c8d082c92439480e90182cd05be45c2901cfdb058e3ef28ebc2d125a546de092813f09c94636133826d22f142ce0f080b901ed3ff63a7876492cb089c343896505713fd67fa8ffd244e0b3480c4ffd859e0b947e94ff5a586485416890069fc3071c2d64caf83520262635c01b003a5062634cc6918d646a416d919898d70b4c16b92c298d345ec93882e124bd2b8e30f823e93331b9c328499589b61b024c6c6db0bfe1a4a4b2c023283124d62b294d492671cdc7ff470f8e6e481a1dcc3b907760ed490d43b9a5820ee491241758aca05d20e9c08727ba1d3c3be87650cf6152c9ef95190e1e55dc2a885c103a61be49528023088216b40e381fb085d074e499808727ba1c9c2ad85510a961d3c3be93df0b8254643b2870f0cf655dc0e986c10a12127c2d684e52ae6200a218c43128c207fc05b8387838e3bc20e9d3dd0e9e1df404381d30eca475c1c38995131a266490a941d126a1be411291bb06f2258a49ad3dd0e9e1df404381d30eca475c1c38995133250744b28935129526663a7877d010e1d9433d82270572008c37c4995876a0ee44ca82df189a3f4a4cacc4d22d5074e0e9874f0efa4f7404387650a9619ec4cc87270d821e3c4ca899b8a0e172a4cbc209282526564ca89970df126664cc899b0df128de631866694073e5c1638f9293cb28841958bfe931b0eec80382d105924b0c8eb9198926b0fbc155921491370b8c8b441d3a7be50740e9898d131e1be604393dd0a961d3c3be93df2a321d94387946483a74f7c599808727ba1c9c3a7877d283a34341e7842d189a074c51580cb070e3f441dd9006870f021c9ee85510a961d3c9ef85c120be54620e9c347181a329412b824507de0aac8de4087a7ba15443a7877d27be17041e483872166074c49a80870df22ccc1b78c531a1a06fc44d8ab113ca28ac10581ff1a7e2edc2d894d1115a1f6c0b287cf1a7207448c682c305aa4a348b549e5863a329244dcd0d037e07ec1028209176e28ac69f94d1019616c4440c8810fb51be60e993df18a6021c49a81d321660e1c215941d0df24f7439387230aa21d3c3be93df0b82226c1b989e503fe313451b8ffd016e280c00980d2946f1c9c391855f236e089451981f7038a280c7e682d505ba45948eb92029407034c00a804726021f1a44dc5510e9e170444d82bf058a46248eb929e91374a348ff408783a64f7c629893503a642cc1c3842b27ba15442a5874f0efa4f7ca0e85c1010e07fc0fd8c4d11362ccc1b78ab11456032c7f3905f02de34e40b290aa810f074c85983870856507437c93df010e279492247819686032c51b4087926a074c859838708564f742a8855f0a961d3c9ef85c116660dbc04382052aea3f9c0658a2a810f0e1c859893506de4f7c0e98bb7166606f4a3e87df0f7a1f6c3e783c927ba152c5588087041e) (ReplayFast.packedGroup 6 0x1de43bd86a307b216340ed85910b2e171c44184ce8eff1ca4202877e8b1b1f7c9a3885b10fa1632a8dc0d72a35364e27d8d929b0b13d46c2566188ca15820dcc1b903bd53662a594d8acbf0f3c623452d82ca14b2b2ec013004a05aa6c9c4ef1b25596e16590feacb300c43058234acaf012c0b95655a78e594eb1093050ec10f0602683c0aca30b8c88c564f8c4a115a43bc8770ff55936025823a872b08a41128394ac97173c2a593dcac9309ac70453d1a68e4f4212dc06304b5591e022816cac8713c422d80df2c854cf6284933cac8b0fd46654d6b8c8e193460b4d659aca13ec2778d709acb359427a8d6aa6171a04985564387ea1ab4a8e55b98d1e56e416882dd23d1521e22d9486ac83507c1e2563f80b600a2a33d46703a158f60188234a9d753ac25e563b8a2a4d322eec5dd114958e6208838eabbb0c8c08e445388a614ea198c3292bba0cc44fc54ed838253b2a4fc0cb03a14cce03180f693934ccc4e48325139d4f6e9ed949ea953141ca549488ac6f0c941918a28ac6b16142e9563382c62192b18c17703b10e6e1cd83a7154130461ef83e519e119263248647182158be3a7840b0ef52a5e06b80d9152d58b606f9504ac5715443bc53f78af24fda454c43f115158a61d08cf2ac4f1edc08e56258e521de2b11c0952c43184c332561f843a01543f8561d8c7a13aab0dd3b304b558662f285ed0cc9585e31a8664a71f0a749c782a6ab8f17b421f85f30882571ab0ac0b12c21584e14a95f6ac23016c07b560f87260e2c39282acac1b4f1c51b5441a8820472b05c0b101ed582616a9002ac0f095412b80672765581612c8067071d580e2a5854d07215806153829d0c6e4c12affc6491805135626a85acabfb2accafdc3a119fd118e2a5854d071d022e231808b092957e602d8098a8db1014a3655f5abea44c2afbc6232ae157d684781991e2157ce1c5839303160ab21c1c17b29950e061c183810ac157c6394877eabdf151c2d655ed8c4608faa64d4c9054d55e61fa9578a993532404d55eb87b2021aaf4c0d92a09129622f84a4abcf017404e55458bc25512af2c0d703b5578e15583c4abc32abc1d08cfaabbf003400780f6abbb0ca41978bec86630cdc1988becaba746049e591f4a47b10fc28f8560a3f347e416b82bf247947e694382cb23f13fce7f985271f1953ce2a594f2aadb55bc9af86230ec1347e69286a91a3d53d6114822507214b1e2a88521055a0e4295ec1872ba606da935c2c32ad942e6930926b0a4e42a2483c52724d9241685c92bd0a4e4b1a041c907120a00a2040c0810002020aa6ec18729b9534ea6981f4a95315242e94ddf844a377a458c613116132be01f8cae926b16bc49a53cb857e52a298cd3cb0ed64c62a4bc577292d12762d894f4887710ec24e55d58b8257521e0c6210781225e31888968713019c1c44c5d80823172aedc0bb056957662c1944ea987063ca614233843608caaebc5790a69265e2c28996aa6b080ca9a4b9197224cc2a95c0732a55575628f843f0b161c742b055d38a960e42ae8c0910cd10e8e21e84410745573e2bc93f0ab9311042f9843f0bda143cae455cd887a10fc2f685e50b02145c2478491012a199aae5c71d1285572635f84e2ab8f1afc27555c5852a08faae1c5ab0ec9552e35686a912c14a96aa5931ca44b4a949125517aa2e2182ae0c22b11360b8490155bf8e6e45ba907d5bf241e0b5c8f455bf857e0b2c92c55b18e5256c2a76c3f929d956f621e89830bce25caaddc43d087e024c2c48490ab733f8c80182c51f9d56de2d792a3132956d68db84bcab5f0a5cac555a3ab461e542fd95af12d956ce2c5851f087e1c84ad8c1870ac156be220851f004e008cad785c1010e1d3c2038fe0ab5f1e244c455ad880e021aad5c74f0b5905d60ba81d8ab5310f42f355a78b0e544a41dc83b188156962c5944eab4725dc2fd55a1852e0aeaacfc78f0f22268c3c189bf2b27021c20395918e9e17042ccc4410a3e009c0118fe0894b03b425284e4878314c422b43bf878216641df54db8cb6536a451c56b1145547e31886830bf53a762c1871d2a3d30ee2c285ce940b3a7461d80d714093a7606f80d913f9391622b84ba9c83391474e8e7105a6390274ec2c12b2539167488e45058e399a72bd5911cae0b4c1708e9c9caf391416d8e56ab3b0b246fc559b801a003c08052e5a5ca5664673878319c956663c2878919d5565e31b82890c3208fc006825886bb1abc6ca421d843a0d72acac05d0131564e15f8e4cab233b0474882d71c99563e0238ae2ab1b02d415a558b8c3255c6023823e9c73388471c82d71c514ca672885550aae15642a395712651562609780fcab0b18dc12b55838e7e1fbaabcc1c1262155de30c82992aeb010411f54e9852653a2ab9c7ed0f5e01e2ab8c2e31d8d559e2648a4aaa6716fc2de848d025a1462a92c48d013954661ce80a2a9d318dc02e825aa9ab19cc1585495909e5162983c63d04ad4b966778ced0f1e33a272ec06304a9396e09484349ac710046b14cc1998203645094e3d89924c1a6f0c03f0139377e31b92e49bb725046ed8de11d12098c13d8dde9bb7250412f8e451c9209a41408e3d26da376a6f0c25f04c209d413b8e5d26da37826efc25f1282396c9b68ddea8cb017412c545d80ba09529b6c05d268b18dc12c4f53820e)) (q (ReplayFast.packedGroup 6 0x12062aa85490aba153c31a829b090219a2b91d21b23be0bfc837522d849a24e43274f35a45a11d479a4fb780663eda226c44d09754816060868124095c86259876887cb0f941ef8d4cae3f1c5c0bf83f10ae603640e081df899a077ab8ecceb06462952198c331188e5c7460b833313e55c76195832d147d304669886ad19492eee05e80fa97373044b8e8bbb07ba2e6ab8ec3db07c62e72b8dc8470f6201eaad8c5c12b61017e0c2805eae2f5c5c867571985a2458ab8bd0f905923e62b1ec60f2c7932a665a8b9f07e232aa1bcc3bb05fa0de46545715830e060c20544d583d61352b89c583291714542e54efb88b616dc2ba851b02ca16cc77d819d0dfa1f0c3e4886910a21c4ca459458a9bb161410394dcae235a946268778a73319a4333872127315c3eb8792f725a21b1c969570fa5aa4b6436e92dcae1b04ec09281eea7975c34a6093cb23d55c368bc91a1058a45a2b85c57d2dd95c260658880a5b71cdc96d570784f609bc8ae57058c6219ecad15703a3ba098c8ce560d8e9e5832b80c29704794b6e39992daaa3b116c27980d92a395bfe4a186152b494f4629e93d10f995bf62c59512ab13079cac44449805e180423a85270892599432956fb85ea1aca424c45b0aee529442487370f523752b7cc721071d507ea0f95e2adef080c99856f582e606d2af1c1bf079e578ab79d4db053d5bc60348258addf51cc9e281870b161c743a7944f29be51c43838709272218c42fd839105264eaab76c76305761d043198c7281130614044931c833f05f41d0819eadd7154c2a281b4add3184c15d56e7867e202c3cf9200acbf0f34b2f53ad8db64eb2b72c4b90a754dd631b936e9b4318346d04da78c2e115a6d1c473088d3686293874726ea1c12281c6cb0a05204681790d706064332281c4c90a051cfe0a986f12db6181c408873f0dfd16362c68da11b4e1e3c3c18da2929b253411a4a15821e132450a55578f0a32828a9d1532236555c8205153a2a60bec18690e6a2a740d417a9030a29b453436a86e122a545368a686c922955b8e06980b303dd5b8600b800f01395b7e3c28b2eadbb444413090eaa407005c00780989137226c90182e5059e3eaa85dd6dd006e00ec85d56dda12e00e48cd416782a6059ab6dc6f104415b66307803704695b5e3028234adab0dc4b6456d384c608d2158c24d000a0ac2b68c5ab03ed505e1f688ac970f0e645c345178a2e50fa6eac575282d22a62c488a9005202242484a1380b6553a44ec1c303dd10ee40d843a866f149c378889c866b0cdc19a8339198d0cde50c83371425374623b8a448b1b16346e8878b0f2a37526e8cdd10f1a375a6d3cda11b4e1e146cf4da18f0e1e443c98dd28b1b16346d056cf82b2071ab66d59f137915be11182250539075e0de856f0b62075ab65d6c3185a30ac3c48c30ad5b0a9c14f805d04b95aaeb5596acad931fd43e5929d0bb60882b63c60308ea0204b62c931088d1c5638a871719fd5b0e60787851811447e89590fd0776447a9ffc1fb03061c749ff56c18c3208fab5fc1fb08655af60438c0e9f87474c8dc82cf058e0b347e155ffa9c60244406829c9807148c28e81728c9b57fc601864d1a495aee37a8364ad7307040bf83f103bd5ade029802d020a01f2b50c6032d420872b5ac6112d671f9c11a56b182223c22b42c05b0136545e00780fa83a7074cb4245418aea15040cb847a8d4f15ac2d986a72a2e14b2b4bc4f72d2d119e27184e708ce03dab57c05905e609328c9d177232609b48ad56ada19e434c14190dc83a75ab40e982d305aa403a0e9d6ad1fde0b7c0e956ad85c20b8c16b8fe4ad0b5ab4b428fad05ca074ab42c2db2d095ab68c08fbd05b24682b55d6ab04f209d489756aba22e09f488756a9a1c641f429390d8ad4f4ecca83439b882e0e6c97a437d8e320df2b52c689056d5a8e0ac816aaa5713fca9556a18fe65a7e41f8446ad3b00b42ff969b88ea111a51cc1031472362427f8d9eac0b05946464725871617ac3929604ad33059445654cd830e1c84a7a4d838f2a360a4aac857268e5332010c01b004203da459ccdf12aa568a386c70d0afa22ca458c587116132162b28c84a0bf147482f44cd89e61332457c4f3115d3bee2b58efaad2f140427e8dac8a7f14fc3b956958e164fd2b49c57d0e1650329aec54926b95a46520879514a95a3eb47878d0f2a295ab47ca430f1228fab46c0d901ae336ab45c63d27615a261488350899f037c26756878c7a1b02b42c2dd1f655a0e38f8744ad03536c153567f8c322032229d3cf08a64d6a7c1cf830222416ab3ec5230a420daa6d4d4db054917762ee86fe9b2733ac3548cda8b1b36a43c48da483bb13d406f86ad0b1a07726c2cd851b26362a6c2c4fb1b0959ee284814c834301c41ce81a0acf30074011843f01ee1392a41c857268e03640ee81db0a82520ab14d629154959de1d38ab2894b14342524d4987ea3522b3acd2b09ea34dab38c33b064632e2794c51f1e5128e6b388a390a02362ab39c105201958e60c39638ace313f427d8a3eacdf1484388566d893e139ab35c06d03690e362df838cacd312dc25884e2accf12ac2d64d4f8742353ab32c83f1119533606c94ccacc7094caf954cda99a1504268551b81ae54aaa7dc1c12a35220e24f850529f5165e155859183b60c4ca1887de899f) (q (ReplayFast.packedGroup 6 0xf4c9f0910287a71a3c02890cd1c4a0f4c8aa825f052e441c2ff828921ca18b4781847521fa3c44886873522eb194c446883f08a545561e98051219a4554b809106a2ab0144866964d1c4a3c0c02890cd0d16440c23a907f1e0643f40d88199154d0f4e02890cd0d1e5d8cbb0804704760144866868f2ec65d8402390f9279e44347128f0304be0f4c40686190c4a441c88184750dbe114c42288912ede1952229c0332d350f4e02890cd0d1e5d8cbb080471c4a3c0c83f83d32206114cb2743d3805e097c02890cd0d1e5d8cbb0804707a6211c3d890fd03324fdc23a9107224f186499f43d3805e0144866868f2ec65d8402393cf221a181c3a3847507a6441a712c051219a1a3c0209577220e17fc712976321f25d8436f93cf221a3e5c12f828b21ca43f431687350c9e222c3fa96af206643ee09094fc9f2f010411d4e2580a23174866473f81361c0600b80d28a6304dc0adc03d2dc2034a028c2d7059643e41718f9700a23c0c34797872cb6056c09b803d1c4a06920adc68f045643cc8aa868f05960b5c87c82e31f2e0144781815b22ea04dc01e8e252f0e596c069801f016e1d441eb82ad084a440487d873306de1cfa226c0d309461a3c25d41a581a61d6c05b415b85ae0b2c87c82e31f2e01447818137007a389434797872cb6034ca7e801f016605cc0b5857f034a02dc0f7815b096a1d6c9f8415b85960b8c7cb80511e0600f416b90f9026e1a3cb2d80d32f0e389405b94fd2066128c30591050976113429896e122aa097c14d828f2f02439439a86dd0c5a0164916830d0612442c88084250eea1042028c2cb05c63e5c16b90f90c161a3c115803102b6449c879827b00a241fc022931d220a11cc38080d3094612ea98ec045027e034c00f81730a4a112c42287ed046924de1b883ab082e0d3a420c29128211a4e42086928e03040c092813f2066441402989371b45056e34782cb2ee64ea40ad9175033243f20adc2cb05c63e5cbb993a9009200c4036860b045608d43f287eb26e643cc0ad931d2219056e3e5819502de05ac292815102b643ec37887012db54ea616582e31f2e012401882d721f2182cb4e82350fda1ebc9d48078a63b012429883c102e605bc0c0931caee709ec87e569d82060124a7e84b52066043488253a980a640cc297c0b12751014611590f304f659643f687af108a058c03681b1033200dc16582e31f2e1a3c028915525da5e14024852f27ef01fc0408053020653f4819452f85960b8c7cb868f05ae43e401b819904f659643f6884522aa4bb4bc2804914f21ebc0b1846b096a441423b91070522369c87293f700aa2ab427e807880a343cc0cc827b02c601b40d88a792cb21fb43d78845006e0b2c1718f9705ae43e4712860b05c21a3cbc3965b00a2441c30a829121ca015403f807908d614bc8938da3220a2abc22584ab0eb616b436481bb2216297431895b70cca4cc4556452f88d6012422b84b50a5e174c88284fd155901460b1806d036200dc322805108ea11dcbc284b522090146036807f01022a9c0288053020640cca7e954f009214142495127af0a4362879d0d3059643f2788d36b27a6188c9e7933f04be00ac02780412f165d8c788970105125a74884908f228a5dcc8a795f521e6087c05484370c5a015403f87ab0fea1e6494e815306da0d9c893569d85a241fc881910721fa439423a969d03320154bc6c8470f6201fabc5c25f1f125d847d28fa11dae5c0414486091f463e547cd847500aa0664b62807eaedb5db47ce8f97059e3e92bc4d0cd21be0b3c86a5155a21a0b2c8aa57879c460b2c71b5785a28a0b2c8815175a2ea41fabc1c60f08ea09fcb1e87eb0fde4dcc43a86ff0bb6194abc0d1070596453ab2dd78105c2596abc0d109058e44eab5ad6b511195dfe316922c9e233c441688f02ab8b0104ae2577d805a5a6abbdd5832c795de6bbc90cd05be43fabbcc2cd05924352bbbc6532a7e01fabbac9390ca55a7eb4f888caee7453c23a9144aee3441c1669138aedf1cd487e576daeda4424166913aaedb0b9416890fea2675db4899873722a15db63998731225d5daebb58f97057e3e4abb5c2d505864332bb4c2c321fd5d9e7ce82c11f2d5d96b328654aec75d8c16e82d121f15d8e88482c322315d867cc8fa5058a3e5a986c091261950eea1d8422a95b161ca5655138b0e1c84a89575f8f163502baec06301f5558e0279562a987530c2d593aeaeb716cc0b283df079a22b2b9ec7210b165cf4a3857598e3a513c3a794e10e0e1d143b2867b29b505261a380910291077e0bf871907fe077ababc45b09e61342aeec06d2bb90c6e1e8831b084551be0b2946eaeab147438585e726121d82ba9c20b284d5d461009426ae9f1c2c2be944eae9b082c998574b8b6614b2ba4c507097907362d9816503995d1e3319728ae8b1604ba1c203282553de2c285cb0e16179ca2982bb0e3e185c25994f6ae83081c9985635840e58d2b9fc0d72e755cf63a087090cd15cee20081daae7307f461d5737840e30eab9ac2ab21fd5cce9e0944eae630b747b055e587d25792b97c5870e89113e2d48513089e034425e572d87ee1abc3a68772ae57127c989845f097a048424857298b0e125ab93c4db0d855c96114822507155a6e301969a801300240028371044215562ed824e856318bc33b83010561) (ReplayFast.packedGroup 6 0xe640be8efb98823bce9f5943283270074013819324793b5e039845b01b613cc08e945709a13886a1d8dd49b43475413c91c099eb5c1c7924c8d808a4d4a643d1c320ae0bfc8f54c7982fa3752584c1bd0ad658120d0c17d0341255612b93070e4e4f6249cc2571cba09542f6800d264124de37e9350910f31e43c18c74907b321c3c18c82902f55bc408d36b0ed11e661018b848e8f03644aa96268d2716ccb4c460780e63bea2f1c7910f16324a29dcb090f1e2c2a29cc1bd191914c603994411ba9126633e8760889b13bc4ca444580a611d403e953f0ca90f4e17f8059269603843da87f882a3119c07e4051998e33943c9878d19d65384676400b80a20f4c16881511f26002c86c8049058a433c3479789088a10942978811096a436c3708ca2888b01440a8868f07ae5e2210fc5ad0e9e4c8a0d6c29106950696316827100b20bfc916415180160f4c16882c527c2444c7d08151228244b402393cf228e04fc0d2908b2b5e450c39a8c5d1e1606c40cc82bb1561069602393cf0e8d0546162911305a23e84ad79143008e4f3c8a386070dba14bc9b88c5d20760a2478590ef08ee00e203dc199005e01fa01cc62d04e6194449c934a801706b403680391b420f4c16882c500a211148678f9321e64374005907d0362066403d90cb05224e4c817815121b604fc1a6415180a600cc30484731b460434b8d407ba0fa06641688f93058a433c0198609088610dc02a826f00f6436c239978d1b4501ee83e81991c42387c09f807b21a20544b54853b155505460d2801126a901ee137819902a601ec40b893680f705448179393219609bcb6a400b80a211141e982d11f260b1486781ad1b420114297902f00a6002c71080330c12110c226819502e614942bf821f108e1ec49f8875b20be040c09f807b08e6436a10fc033110d054610f80ad00a61e62005c0330c1210dc10f801f02a2034c092813f205e436c05680530016368a226c045006610dc10f816f02d6149400f81510896034c4238125205e02b4a7f4445835a00cc01c860907a60b441628445222e3e8c8978047279e113440685e326e2097c14490f1055e44941b8849902de05ac292815108965b2441e4499a1e244bc892837100da110c95292bd19ea11cc8a4813f01a6007c3498172889b011c9e79151225e01b4221908d0362066429391330a7111161e982d10d1e449cb809760835b00e41e982d1058a06b42228f051dae56bc7874445aaee317488b41ad80a23bfc028803921ba0f4c16290cf05a23e4c0d6848d007a04dc221844c835b0a6c29840399b42110c1e982d1058a014401c846b08ea11c424c8ef31c3e38848678f931dfe111402280d3002e007c04d81ad034a55fa779c04b27a63bcc7cc8f05222a04e40698017003e026c0b981ad27e13bce9e9804b18ba3b5c222874781a6007c0b9816b0d2715fc9f84499807211d41e982c500a2126483e8ef318ba420224cc05107a60b4424c8f93007211d477f803d08e20b14867844521e6388470f8da10886069432290e32d521d1a24cc03908ea182422183d3058a1a3c78886930a4e3c04887873509313c06349864518ba3c1c3a3c7350a760aec69c4539956214e45554693a23a317478a4445826e04fc786403987a60b4416280510072111486793711f31111601c8da107a61114168869326e208ec62e935f001a3b5c2ef825922063e52349c2d126e21a4c7cf842506951a4e17e830506063e547d389651ef111161e9805100720b447c98445205e1a4c08181371dfe00cc029969b108e1ec403e828721a51a4e01c834c888b04941a640398c120f4c168805104be1a4c015803300721d1c780862d20623e4c77f907d026e034ca7e801f205e4d2c3f9883f088a14940b950318e8e3c04316825f0c120b441628295279e3c1c8ba8f1526961cd4bba474784be182416882c5219e3c149e7828b206a4474873910f0e6a18b4bba934a8d270f4c16882c500a24c742ed862d0d26433c7cc90e7008e0a2c9e7910f21f63c12349d31d0c5a176c1e982d100a23c04349828921d23e5402393cf0e8e43da349c05107a60b1433982d1263a1a4c3168f0100a602b412f8609043e3e4c8798447086e20f442387990f62054403f8195033222ac83e46938c5618b430493a91e0240c47c9902f2196438409280632a9e136c86d86dd0d26368a818c62d05123e548aa9030a753176c8678f99206a011c8ba93cf221e43ee3a3911c9e0343ec78082891dfd43ee1478295219540d68678f99206a010487d531d84be182436d969f0ca145d677f8f051dae3b9c8aac0470a5d368630483d3058a0b3c028868f2f1244446d0825f052a0a5c14491291e1244e4875803308ea0154316969b107a211442387f511221ec494e8653074201fa881c47500665a826d0c68f00a2440cbc447a7807236823a3c7350c1200cc22387a710850f4e87e915507a60144866874704764d7c02580410c3241fc78192a5220e0a1c0cc8a78a2074dc4bb6474784be4554881860907a611ac02890cd0d1e1d1c788970118ba0a2488691071e06439439a862d22e91d1e02890cd22aa440c30483d308d6097c347976321f25d8402393cf221a4cfc30c91070dbe1cd432a888d107e1d1c83f84531e06025c9fa816e8e8f00e43a3515580a24f848664e2582a65b521e9c051219a))))) (q (q (q (ReplayFast.packedGroup 6 0x536a426c84d080e329a426c7890bc63282424d7711f45178e2e688490bc6101c668878319a921262f193312e8a334a2f1c5c5080e21242f18407109221344cb8a9e909b100c203884919661c5c6768647109a287427f8a070ace146c0be8073294a337428385d09093281c28d884d080616e445e8cfb14321c649988ceb132e2a6c2e8817d00e613b4283884919b122f6201878314121c6447e874d0b72281c2b3851b07b24cc44cb8a9d0ba205f42838d93117a336a504d3311961281ea47840719be338c3c1933119c123f62038cbd1972504c2c187831975221e006951690c73f8c7d882bf1f9d21364268ca103fe509a426c4071097329c3c48ca2907b56646534799932e3282398c785194d178e677933119d117762778c9c8b373c6c135915c8a5b0a742cd82a68917060c98644798e9e595220ec26324ad0d4eba5946f0c1a1772076c16515010226044835301da1074a1e888686a703b4396841d26360224245819506a603b420e8a870a5a1e0c23c452d86a631ec283808888f3141c63f444380e615cc0bd94bb0e6e22d21a9c45b01da15cc221848b06a613cc039847910964d1c42b94b501da1cb420e80890a5a218c41e948f109a1e64044452d81da107447e435381da10740448353141632443c89753188d0d4e07687870f06122c0ca8353150d122e076841d0e62178a221c089088614b4aeb8163281213b4a47845b01da15cc20e873109162a4428a8c9114161e440398c47297e1e62245c0ed01121e1c3c18c4704061cc4276845b01da15cc546835309162e4a296c0ed083a1cc429688fd961e1e0c5854731811203b4396841d0e620824426d31b188d1cc6a1180888a5b03b420e852d0bc72a443c18a8c8a5b03b420e883d01da1074044852d00e61cc402b85e306a614543c18a0a8e6303b439688fc8a5b03b420e852d09da178c02b878718a9178e2e880888a5b066c076435381121454503419b82ca16cc2b9835328b21cdc398819b279a14b21a9c84d10a6195c3d493e881db107404480ed06a6282410185e3188d218e2d9857510c651ba504c0ed0112506c0768353083a28242f1c5e3191d282661980ed06a62a3c044841d1926323c54385cd18ee145450480730d56141c63e86c301b63c4cb42904086a70d4c54296f7011103b6629835315f603b45c94afb86a603b457d83530b7202242c18a8d02f650f44cd85cb18ea31ec27685150aea116c503859580e60364a5d949b0c8a1d1438984cd0f4a1654a654afb86a602244cb8a85988e1e2c62840ed8f1603b46234a818aea502a502c5b302ca0fb4a0b841f161127fe20495f0916b0364279845b02f652f46ea46a58e6e40fa20ec08913fe311cba98afb011227fc6238997150e30cc043941d2a6a1d3c35288b5083a015ca09854b27b231349068a0524ae10943b2867b0a0e03f4360863d1501281617482ed23aa28cc833441d916a1a9457d89ff188e021ca0e874f0112523c21393510eca4ac4b5d8889251e107490648b5811227fc6238997116a015c04485cd0d4a27fc6238997150e54d43b58353150a141c07e8a05206d22d657d808913fe311c4cb80870ed60d4ca478579084e10a49a88b01011215e457f8bef116a5322580d561279d2bfea1e80888d4b2bec3b5835318a61cdc3524afb811227fc62380870e9e1dac1a993c71512109c9a8943d26092a263a793c70b9a594a352c08913fe311c4cb8a870a0e1dac1a9808913fe311ca9a8997283a1a9407e8a05207e27fc6238087283a1d3c21393510eca41bc44496bb20a610748314a878112502402b85d094cf15d403994ba8d4b2e543528a66950b2e4c5ca864717192a068ea906705fe483252dc515281127fe3b5835311fb23f462849fd81b614c247fcb09083e1a4a47ec79118a50d4e044858301da0d4c4fe95d90e3a1d143a794e1278e23fc47e93c10cf6540a4fecb0f06a73154044858306a6266c04443538112160c38e874501da0d4c32d94e10e9e0f5c3b289478cf61b024a2c1e701f9237e9be96a691bb0e64a3447d9837a228a076c089082e4cc44cb849900ad0226627808901d914ee0de849d277a0762294d3910721126628e85e70e16515415d93bb087a185c026965d0aae1c7c38d96a30bf631cc24c40ed98aa1e2462840a38bd61cac156838e81131f64623941d1886313c54487d9188e3144051853b0f1e2bf40bf808707b216bc2b281bd28fa05d43ed84ed09ea13ec28086570a5225144a38c7d18ee2824989845f012616240768491040a024ca10808903620604ab54529ab4a162c37e85291892312c4ff84432e5514eead68b8481471f6462395ad170a1f64544852500ae313c6288c47283a14ec621941d010e0f6405181bd0f1e1d3c2d7856502fe2c1ca3e81dd09f61f6c32b89fd11be23745478a87150a2c34a7049fdad3214b41e4942c814706f42d78c35150205fc051969902ea0e741e4850117da10d41a389fc8a771f646238a5b0a762bea52dd41d15fd14ee3ec8a8918a2311c04383d9189e16bc2b2817f0a762c0447f88fd14b6538444c81dd09f62c145818b0d8d761ae42c397328fb31f646274b078b6206f4a73944495132a24627957d18a514ee29d8b0c9513313c38e94512776320c38e94512776513c2c38c7128a62a243ca84fb188e54c45c78c3d18ce2c1c2d888989dff) (ReplayFast.packedGroup 6 0x17342769619135e0594845908d08ea066a21cc783087224544894439961e1e0c00a802702da245447c89b902ca10e42e696191362191c846443982ca15dc48a85bd0406082c48888d9087223243998c80922b16f45844911960a247a47dc245063246d247bd21923e20b4c8b648f38f2233ea46ac1f9030650822b9c8f70ae62354041891111d2245428f843f0b021e44479891711ea56c447d4917aeb61e1c48e89c50e522a7a479ccfb0f0e271447988f502fa2e4a48ac791121d244647b88d512221e444da49118ae6235447b8083002a15ec21e8535004e05ac3c389110f222712488c8f311d123de04185f30bee17b42f292fa8ae715cc04188d511d32a744e08793137915ce04188d511d223cc2b987910b7a10f400a8027122223dc3a78599275e263c1cc817d1df62c344db4573ac3226bc4e088f3121e06fc1e68573002a009c47a83a7161e26d40b685b302ca14aca3b853708e611d446b8515219123a604188d511d2270447dc787138923a646a808311d21e2c4e348e98f22235229bc3a700e614da46ac9a711d2020c4b785f3004617b446a846b2c32254415c86c10d5a48e41558c4691cf575c9e995ce91cb0704b2148d5810626ac47288e711a923a647288d5010626ac32388e7933a5734acf48e5810626ac4b78015003a040c4d384f911ca170447488f311ce15dc3a78599275e262c38b817d287a58644ce809b00e6191c6f294a491e717043a7941b0b3123a64d380832b3e26aa472c9a7010626ac3c189ac91b710249d7818f2da1234e0df85b126ee032c1e792a2832703643a684f9032523260e083828107020c2f985f70bf217b42f295a312fd23062f985f70bf217b42f295a312b5226e2f381728fc7568c46b4749ab46243a303c0890a7f570444d44ef884e021a268ca9122f645ac1618fb4881f539ca84421fa30a490415f91fa82ef568c4d34083810625bc0bb821f081e5d0446a440f881e13bc48a440f8b7a56cc4c581d501b25ae4463859909da1d243a789ad0326269a10fc99702ef25bc0418177081e2c3c268821f2dee236a268d6f71231087e4b781770106103c587974d002a009c0b685bd0882147c01185ed003a50f4998809b0406071c47d88c90b32247448b81650e9e01cc10f891f0d523bf2267c20b2825103e2c1891511ce2bec58789091316267c20788d50402501a207c17d134e13e42c188c70a22181c4ce41df84024cc20bbc8c702ee1454469417792de0704a1e817702f6532c3ee940303be28142268a8102ca243a0efc8c709da16f40e0817b29961f74a0180d903aa16643a4874f0326244c58580ed1361064e3f188c10fbe216c35483f90a7e13420bbd43d01b2231c27681d50b7a23d4474845b0b321d3c47c86a92a4e53b2041c08311ca064c0bb85bd11e656cc2cc874f13261e2c67d419392de020c47984cf02ee064c1b685bd0382105cba085990e9e103c4df891b01b211344e28a050ace077a4dfc5bd0b321d3c00e802301f2009c0e383df12de110428f85ed0f16087c46c80d92a9641da0c9c36d0b0616f40c9871d11f21e2c47a417782ee17cc2fb85f90bda1794ad189bc91e705dc04188f311ea13bc4bb491b8df2235a479c1770106246c479878b03ca23e248dc5f30bee17e42f685e509de568a245c1f9091513be0fe9330899f05dc48d85bd123a16643a7878b123d05de4df84cf02ee162c20b851f087e1e3448f871d2b6258ba0bbc9bf099e0f7c0e0878d0f2a13bc0bb8b03161505de0ba81772baa2622277c96f09da13bc27b89af2b76235a581c43f0a3e162cad888f18e3a105cb1744cf810626fc46d896f087a2c0c2f3878d11e223e42b2871d0e9e133c4704b0392de13d447a49bf8f1a1e544e28795010623d44d9c1832ba9020e2fb85f90bca17cc2f689b3137e568c4de89b3137e020c0be85f70bf217942f985ed2b461e344e2944319f5020e04195a912e5113621e85e71369020e2fb85f90bca17cc2f6896f136626fcad18b0306da2bec2c3808318821f3c43f89bd089a26ba041c90d0f1a020c4894b038bee17e42f285f30bda26cc4df95a3172526fe0ca858315f62c3c5c78b03137e2e4e4878b8d19f526fe2e2878b03ca244c5c689be960726d43c589b903cb1c740f28b02971f160c57d85c502ee05f45818cfb0e3a1e2c4df4a05a87a26ba4d9c9b3140a2e3c2de85990e9e2c2cbad8912971f17cc2fb85f90bda1794ad1843d0bce26d4bad890e940b26ccac8891e93671e2c48e878b032a26cc587890f140a26d24d9c78d121a28144d94b0b887a179c4dc49b3887a26ca4dfc9bf1326063c5854b85970a228a4d9c5e71365020e00a802700460074041840927bd2e361cc8efa970b1bf4aec41e5a7be07949984b0f887a00540138b0d82d6575a585c72116052c26a9a8b058e9e1662581c5bd0b0648f257fd65b2f112bee3908a9f8b86063c91e4a9d8bee17e42f285f30bda568a2cfc5a30b3e1582440c1bd0b6210cc21a83d9079222049884a9195220b5416491ec95233f9c15f8fd28d6f0c3c5d346b5879e527a2ecc6b50bb21ada547cc6f0ec9299e0bd8a66951b4bc411a4a87a4ae1ccc9414a8583c202e49994a0b885a10d4094884d83ce5842425c407109a080c4258ca094131e246594a078e62339247ec95f0f12255a426c84d194522f634f834d281e)) (q (ReplayFast.packedGroup 6 0x3b2403c8e17032a05b22aac1050aa917561ac8263008601346ee8e1700aa06647648c910aab04447028e2319a639921dac22f1bda00d41318e79076a010c0268ddd1c2e01540898ec8876b39e46f687ef10ea1fb43d785a10a3a0ed473d862d133211aca7543b58a3a10c46d38ddd08d601544ad422f8fde21d43f687af04c6147402484b51cf208bc73d84311b4e3774235803100aa01fc58481951e0a385a117c51d097239f4024862d0dba1944327846b0e6a53bc740402b8056098c117435984c60d643f987e7076a08be308860b0c1e39dc73e8e81097237b411782df0ebe39ba1dac3590fe61f9c015d6d3005600c401b8ddd1c2e3c5471143599ce60dcc131851d06b21f2c3f283b528fe093c73d85d52da600ec0188e77086237721dac2630a3a000402a96d32dae37743088e7b086239da1adc059061209221acce7306e6098c1ad824b05e239941ac8e2286b70d6c7378e7306e615442a982430726098c2d285a30b42176c1da8e6904424e1c003824905e20fdc1ee83f51cca33cc215877b13722f0a1dac5510aa6090c1c9967c86b30d6c737842b1ce60dcc2a8855304860e4c13185210a46092c127800706b20dac73443599ce60dcc2a8855304860e4c2d1835907ee0f743bd8d5486b739cc1b985510aa6090c1c982630a42148c1b58e69076a0d641ad80070aa93dc601e851f0a4602c4b1f4f158a3a148c789c1a902d93c46b6b87ef10ea4e82786c5510aa608a411294f51cd23964785c37112c53c1628e85232c8d3c0670d81991bc53bf62a295ee9d93099401881992ae65b4a281c10d0a051ace317920110ee1aca071c4c924021fe43da80e29c8b0b048074e0f9c1e39147e582cf1fc9391617282d123d5383e7f791f5059a499a6f2d5b924b1368e6d182d505ba0b0c8b84da39b463ef415f8fda9b470b1416b8faa9b43177c2f086be9b27007401180f699bb156c3bb84e289bb16fc2a784dd0b59336e48e821299b3006400f80f699ab18543884cd383ce04bc214820d042616144cd9588960b102cb12841092c30c04704495d8e421c74209495b822601f242fc28f1609140e640847326ae217c2814953a022468c17192dc92a32544191833b19c9254650b8325149d23867f98fe890c7218c47091770586459a470c2d5059247a2467d76b2e2d2306a8694e08a17009c46085070ba2009c4608507087a110425e843f265e142c2df851f003a048c85995aa8a172304011801d18e231bc07b896112a2080c9988027118210fc22085f30bda1afc271850b12a631bc4678cd311c201cc00e80150136008c63880f712c22544101895b0bca257433286471e1d334e4608961132e25424b0c95b0f162582668c4751ee1046e199811a99670eac3c383ae996302c409384db2eb932a65cd8ca8942b0bec50a4c9380665b1a648c02d1d91067e2bb819e923f15d448f4149840a0522647c56b28dd320e3949710990318246d14c7f8e3a5bfa628c52318a1112e308844a953f0b1454f4c7d84f658f22f1c2030bc531ee0368fb698ef0484b0a4c758ad65d2a627c441189d31c6ae3802698df572401343a38746009a633c323063a311a62cd36f18a717a47b240c5886e0312628c553258d313eb3c80269893012c0b5444b8076112a4a5c9971942328c38e93d9010e101464a93ff173205fc4a4894b07b21c74b7f858b289e1c1c385950d193e2c4464e856509ea103a61fcc3f04ba019c9be4c438e3e18dc4a14c3d8bd20972207c5b1081d30d659a8d0f037e0f241ec8425187a350462c8d47186a162c6218d3b0aca312467f940d278a312e37e96329893162c68781bf079205fc29d817502c653cc3a08d450ebe1bb4370911898875a4ca2a8cff02c605fc29d4c35966a2acc24c8c34987b265ca478ab3186b1a4c69d4c33807a53f25f7c1bf079208140fd8a271766032c0e887cd268e5cfc6504ba79566059459a4b959a761e1469a4b938f061e4468e4b8f83a60222587c2e3059247d2586d09f05923e32584c19900fd2c1602e92a8960710344258414953f0bb405694d4953b057c9aa4a919822350a502c2d705ba3e4a4e3d24523120b547fc49bf85ba3ec24d8c425136110764df841d232609a4138917e937f26fc6d0827504fa471a4dfd15b22b20a0c8af441d84c2099c20e49b98b8616b42a981f09363576c4d849b79a861e1469e49b5ad8630b24d7d5db135e26c60f981c5056926be212884b2bb631348a949ad935a0b5c1718fc11fe20c347bf49ad935a4724942830d20b926b616a8fc905ea40aa4d5c9ab135e26b404449afa2b2460c1869044935b0b747d482f51f7d26ae8c0916105e641324cfc18f2c1d26764ce90f505de43924cec2f505d2442a4c9caef048a2c8a4c7d63b0b9a39124c5c58b03f6535a4c1c173005206140b4497faa860d8c891496f81be0fa40ed491f89e6544248ec5d10b961614106491b8f16244a48cc54b27b10f461e880888237032c08d49178e2e05f44344915837a076a488c3ff0e32383ca8548f982ca3e2247ac1632cd515ce06d952a804f009c4b4408382ca2e1a013c083004e260a21cc20b291d009e2b98439004d23662d8942e887317142f985f70bf217b42f295a303371e14ac989c4804f15cc041896f2d9a265c21c88f5121e10f400a8027161e24540b689b5138a1a9c48e82030ba2) (q (ReplayFast.packedGroup 6 0x1c71f85210a3a15442a2824f1d02188c3a28710849f10c473b804d1c460ed470b85270dfa39ec28e85510a8a39ac3a187351a7101360268e6a82a75994328404d9bba001c71f85530a8a093c70b81b50332155473d804d1bda0ebc0a98aa6809b001c71f93e1009a39946ee81110aaa39ec0038e3f049e385c0cc8281192639da2aacddd000e38fc1278e170aaa37b42ed828d000e08f471f45db9cb20154016804d1cca0444140819900f21eac2ea8e251cd1155600391271c7d125e2d187628893147429185530a8a5bd221bc041051608ea1d7c54f0a8a125425a8496849f14742919656809b001c71f804d26d60ebc6ee80071c7e01349e98e17005e097c14482971cb239ac73d80550c5a10c473b847516121eac3fa824f06da0dc41b38e688863001c9f08e3e809b0ebc0038e3f0aa215147408431009a0a5c7358e7b0e861cd421b8625101910de73d8ddd0a9e151473b849508ea349a026c0071c7e012c7408ddd0a9e15442a2868b047e39dc73586191cf61d0c24a8735050e0132218ce6b075e377470b802f000e38fc28e85530a8a06640da843104be0a2414b8e591cf6015431686010e6a112473b879b08d65dda218c3af1bba06640038e3f0a3a1a2c73b852714f609bc1438e592b2e39ea1d7c0071c7e0a54b268e171cd6001c71f82950a3a15442a295c52aee1a2c2ef86231cf639dc74087430a4e1cd4613827128ca39621d5c62d2d5d0dae30282670c5a19421aec2f52c910d662a285ca849718c400442318a8a04fc09d85d2845f051c2e542219662059469b416d8276085a003c0071cd50026290851f0c265452003c0071cca002473782d30111001e0038e59044a148428f816d1cfe18f442f8ddd044219ec2fd86130c36187473d8e811cee1cd4bc142218012168c3b2416d8d46001c72c85a30b42153c2a8854502da088427593931cf61de43a287370d9e375a110c16d04421a8c0038e590b4615442a28779045e519431b8e7b0e8a09f439b8c30845f1a8c2d185510ef2377413d8c2317f61ab46174221800e396412f828f0522377473d80310c0a18acb6b87ef10ea4e7a0b6c221045e002473780071cb2107c0b682310c6e0a44a328ddd04f62fcc3578c12846315442a28e7b0e8a1cdc1ae8cc882db1a8c2d0854f02da13aa117c7711ce610a471142218ee239ca0a9c47508ee39dc25a8e7880ff1a5c327404d88ea307a004c0071cb214742a885450012385c0268ddd02a601fc7328275044239ec1178e810e861cd469c8165166508be03f8e650ebe39f416b8088844314741498c0702ca2bba0a9c04d1bba002470b8037000e3964290851d00fe399413a8221052610c4a748c071cee0db43088527046a3a043f58615103a054c3884221801201fc73282751c2e00dc73d96d70fd620747328e7b0e6e10841d9407f809a37740048e17006e001c72c885f051e39fc03f8e7b0c0a09f4b6b862b0fde21d4110875f1cfa1b1c9d042219cf615442a28e810e861cd4606407f851e4db2026c0091c2e001c72c851d0aa61514036827b033206d453c8aab009a3a04b6c85270fda39dc3d7807f052239941108ded05aa2a0a110c51d0092369c25a846b1cf2045c040407f9d0215442a28e7b0e861cd4558404d8a8a00242a9806d036a385c0cc827b14f200dc0038e5904561d7c73e96590fda21143d7804d1bda0884702805300fe01e4086810b1cf2399414884b51cf611d473b42219cfa01b411285a30b42147c291854f0a8a018c0588029009239dc6408e7919621a3411093931cf6125423a8aa68443148428f851d054e5a0466a404d8ebe39f4171808880131474291802b02e6013410d875f00123a0210dc5a10981002628e816f032a148c0b9803f1bba09ec0268e770c2200ac6f68035046a1fac40e93730e660ebc980800880570114601400786b2098c28e802b0fda1ebc00386110c16183c3028e771cfa3a0473d84b9086237b46ee803500aa155403e807908d606641e08e1682db334c7114007800e0dc4004ce690a420db4291836a800f00246f6802b02da39dc01d87ed0f5e1f943e587f506b2098c121822b045e39bc1d580071bba015494e82490c5e39fc1108e0505e63994212834f020604fc10d42219bba39dc110824b04623992125c317053a092c21b94248497377473b854f0a8a39e42488473022e27d2110c103024e086e03e84731cf1001e10d8e650f46092c12485db000e01641108e051cd208a47b847a385e6381463b843783ce388a10dc425026e086a1d5c2430aa2154c73d862d28fe4a7402c8ddd1c0a3dc409094f512460a7c118c425069d08be71180091bda00ac3f5881d0fca1fd41ac8263083e0eac0ca8f051c2e3c340cc8ddd026a3dc4702805928fe092473d82f31cca10a410dc29b06a10026131835900561f943fa87cb0fda05b473b803b045e086c00482df086e385c0e4841f046110de01f8c02801339bc0048e2282a71cb41d74009886e109c1da8e170baa090c2a88553072239a400481530f4601647b98e048bab148429182ac876b1474291803f1e2508be015816d1cee00ec3f687af06b2098c28e8ddd00aa155476480791c2e06540b7416d8fda1ebc1178ded0baa1fbc43a82630a3a0ed40b68ddd0862120c73d94ef096618b474093ad1cf905b601a835904c6147429180550aaa) (ReplayFast.packedGroup 6 0x5d43ed87dd09da21543d2849b08b2131c0dc8b2a8ccf0e8452e89972dbd0bde8c489c705ae0afc94f93a723fd08f60c58b2283772c8c1f9925124ea49142428733238a2ccc15d94e91e8606ec577823d04f645ea0ddc25f051a45ecbbd930083172c9421387a31f561d7c3ad838b1f4210ac1e4874d05ee4dac0448adf1f6e199c0dd90311d2a49c416582e3166647b47f396f9018202d40c5818f1fc106ee9b587a322f639448d482c51ff203042d681bb078a20a43f08b332df258c47f95035a62e07fcb6746678e5a1cdc81a8667234d40d6818926f0ccf185431b8666a06309d45774adf87f23fcc56f8b329fe75be40c78ae09e27496c2acc771232e0b5c95d42f7871615645998adf1e2602243c2873705ee3fcc93891ed24de0b2c146917a85ef0bdc7de85bd16353fce7f99365205f3fe48d49017857e489a7fcc2c52a8d3fce9358da3051a405a7e4c00f016e4f3c6d14fbd81820adc15a9545017e3c5256fc3f715be080c3c28b1a9e27494495c808905ba0b14800958d241115661c582532e4a105c38596f90ab2061c0c780570b324f0456f8f129f6f494495c82d723212b7e1fb83f915bd3c4e5888b3105563c4c2284fab884e3e545998fa11f531e0c5984fa7851a08f27d0c4ef16693e5629996f89f1b5034a6787409eeb1a5437b4f7386ca0d8c2f8801f05713d5e9aa801f05690bde06082b52bb60adc62680bf2a8a0bdc78ac51d0b592a7654e85ac9e270304aed8687056a0bdc00f80bf26aa16b42a996f89e1f0c5c08b810b1f053c3680c82d71f693b4e8a7914508e2452a764cec921be0afc16a910926c23e92764c00b26c228120aec01902ba541a740c71d2e5d246648c9412881f05ec2b8840e93ef27e44fd878913ed39fe89781991e1d39f69d994649c4b1e2467d40f581ea4c52618c5eb271525fe8958e2512fd30b6aa1818f03ea267c051936e985739f46168c2b0f12021c6184e7d810e5b0a73dc7832d790236102808d036139e62d3877509d539be3a793c69cd71e5457a4de5840a02441a395ff053a186415241b989c6139435180d503721dca37bc3652d761bdca294d49a72e06c40c1821299cf160c4cd4cc99b4646048fa82c91fdd32fe431956f1bc92ebe06b80db175d32a6a338422977b2ccc1e68d0c87cb0f945e083db17952c0e212808692bb5d8cbb0494f973632a44a783ef07f62f124a7cd49177922f645e894f22d60b447da494f85c60b2c7e948bda03246a41649226910f154498f94008df7536c15d447d80b6136c096847c890b0dcc1b8924488fb02ec07d42bd85920b3472541ed84e60c040f6421d8e0e1bea0f6c02d2c3d0086092954e8013002426d813301fa212c099834e80130084004801b824a0d3a004c63100121b044a38685097d002666993930036185c01081ed001218c4333866901e608744ae847d0b0e1d042df850b27c62c0a10ec631129e256410e8886801307b401086310d46334c18b8297090a19ec4a386bf01e6509c3ba8009071a32840dd868f0c8a03541ec8cc90cc6328c3ca8b9f197e076c27d82bc801318c400448878f2a255a2e9ccc9198a33943c88ce6890b394c044843180163e9488482c921bd07b600d85d30862517c30b86310d864c9c07e85c103da121433292ef0ac215f444384568ba7008400d86170c62334c4a384df09c2087445e80098012174c4ab48bd8c6219ec35f87770eea462c45e8f751cd122f630b84850ac219942be84572bbe07ac98440218036185c318850b084a212c45e8e6f0cce19941a380fd0042394c2df84df1cd6022429f867b00121afca578777017239a424248bd917a39ae0928e6a917b212c2858e7901fa517c01084250cf618c49e088bc9cf318c400d8617084a142c1a386691ca6161c73c867b0d7e513c4a493c09cf31a2c30345d3929e1e544ac401b8ba6137c27095b5003539de734856096072c0c208818f072231441c04e6980c24d8a00dce69003539ce34187649cd339ac1a7401b89860d3c73486310cf61afc3ba85d309be142c212884b097a02c43b180f700364f02734c5d309be39a473584bc9cdf186414b86669cd339a4664ccc9198e1e4c6754cc98f1e1e546644e6b8162212c7ab4e6999a6174465047f18b0e12422e9c5d3024a03f4425834e8ba718c44a384c2843b52142e985810cc900be02a821d08ee00bc3f848bf8c3e20321a0c2c502160bb454f88bf068139661d0838f19f138fe37186c9223537b682a8ded175138961b890ec9c472a4c5f8839d1929385ea7e800d2a9d381653594d1154137b61f883f51929377600694b29aab0fd43494cf3837e4efca7d492392463c9266ac27f21a930fe1298392985f003ca4e4c278c2e18549f84c23840a061ca104c1f8b622252609c3e907ba2eaa5e1d637141a0cec6514b09a76630fa541c0590c5a0bcc91649239246477a0f8c18303fa07c253dc2ff060e478a4fad461011126e69e5808893331e5467d495b9e8209cc932492384fe45723f7c507093e52aca2f46958b16503211bc60b0d2a08da3d1c5510aa60e3a39ac3e307ce33b2300ce1d1da6149c765451f844e148428f86008d2f392c13a8eac8c031a04a2543ab84da0eaa2edc0170d89155614f841d17d910c62d084be876b18ac30082830e6a4d3a1d7c28b28c9093e2d1962a809b001c71f804d2aee)))) (q (q (ReplayFast.packedGroup 6 0x393c2158fb509a2199c263409f81120cac1968bb503fe28a204ccbb503f607fc101849914561e14513400781121d34215842701321d7c0e0809f15de02bc5c083f9000e0afc74992751d2a2154b7290ab180e12e4483400795de06fc9d380c30ebe109c1e483c5000e39d441488550faa5b940e885b3180d027e04c81c1274e1d7404f8275057e09dc736800708763cb204fc099038212dc3af842b09de109c04f925d1d12494492a82f707f2429cb7284b924a6149c5d881ff0406289469a8b9509fa1e9a04fc75f0856109c131827b04fa027c2a385c30aae3a54752874107f20cda04fc75d0ebe10ac21382f7013e3a4c21d8f42813f4e9c1f98adf0776027a17bc02b10a9027eb7284b90ee2027c1aa8897150e42b494182f724f10d5694490b124f61ccc17bc5271a71027e25c82bb013e50347c68cf7249a42942939246813f161c9f38f4d2396017401e809e838302643ae875f0856109c0e082f707f20d54431827504c609ec13e867915be0eec164957b1f823b6c7f68def0c2653a431b8771070a3fc454e889695bf46d479591f3000e1dc430994e90c6e47dc44b8533153b50342a493988cf337c41648e6686ab03049858efd06aa0f1c33c92050b86155c7528741066d19e662687711d3d0f1e7448e8724090d5613a82d51bea37cc90242f789a20bdc13a82d520010bde7498e95240907063ae875f0e9a10ac21383c915de02bc5c083f909a20aa4060930b03763bf45fe940d181a39ec60540af83f607fc1018a7913e230244698501181502662158099015e0fe422881c105ee2bbc5c081fb03fe080c53c89f11812234c27684f728be301217bc275045a33243b88c4d250908b617182cb1f961dc46268ff0838310ac04c80af08a20fe41fb83f316762fc413d822d038204d47a582cb0ee23cac9da8f4c838302bc21584270ec21d443a9936123f20bdc069801f03820ab40fd8ba91f2a0cde3998bb685ef0044022803d00920ab479e8ef5066e3d120e0c01f24060ab479e83bb1e5502be3b0842b084e1d4c05782d515be3c3405a9324815f49c417182cb0f464d848f64099885613bc21383c90eb6070417b835503160f1c54e8099015e09d413d8e9324e23d0c17187a3087704d444f40af8dfa2e040578205041629e460487d90f0a301c3858c0c815f2e040df874d0b7227c406587a3161e301c28d85b3114607443e69347104221aca3e94ed078a32cc33c80af08752c3e82f85790afe083a3d1cf0d1fcd02660df86fd03f607fc101809914f2228cb65870b180d026613a826304f649c48e28f4305c6017404c803d1fcd0f1e1aa818b037e1d6c37e842707920fcc1fc83bb078e09d413d8ea9161e3aac0fd87a315420ea44518b2a8f47170c21584270f46063c05b838f2df2034c2a5803d2aaa3cacaa28eee9d572ea47508a6b132e061c5d996f90f0a2eda587c3c90dfa062c0df83f307f2109c3ad83c71d5209d45874ea9840a07fc5358ba91d430ea44518bb72d262ec2587c3c9084e1bf43ad818b07e60fe41e383f708562c3c5d489e10f46032c7e58df1251a1dc47f84b0f83f6080c5878aa1155a063cb7c8e858f0a2ac2587c1bf0dfa0ea44518b0f165733f43858cf6961f063cb7c8ca4878f06fc5fe8b810b8607ec0ff8203031e29e44f88c09071e228c46984f70a96301c2768c0520be517a17bc1c10eb61d342158427078e0bdc59583f707f22c3c59dc27517e12c3e213842b16564d54008801f03823a145878b3b059642bc66480d3040a07fc09a8a6b03323d2a742d355003e030415c85af0d0e1dc47504b3b9f96034c0ff8135170209ec7954b2b953a16bc0608adf15fb49c416591ec95bf0b5c80b4a9d9d8e0b5c74a42f78f8e2a743b882f724892a7654e82d71d564a9c754928c953b3a14741928d24950f1e21583c902c64e440c587c705520f1a0e0c42b084e11440e043c7837e0f1c41487d503960b54171924888a32a7422889bf85ae58223f4c00f0fd121563ae8854847b45dc8ca823d137d271e3ae89c6953b114492c82e31fc5297652e8761138e37d49d38e6c94bb00ac6f949c7885648144318855a70640d477846678eba48122d7c5d51539114690793b51e2508f68bb9197232a0b149da916683730aac1fb845082eb062c7d0842b084e5aec9c488a706c63dcc00f8011047a3dd47c694550b0605d47128b3a82eb105c02b8b2514ba2cb459783f302fa05d426881b915c108f60c58f73114e3e84215842716462bf45928b3307e6199c8e69250837307fc069418b9f42062c59281b907ee0fcc58941b983721d7c3ad8fa1164a1d340c5842b084e0f240e08089047a49c47498e951646199c2428b33238a16bc8bd82cb05c647b40dd8fe701822b8405a85ad03f607fc81a8a5d01a642ac0cc803d1e8516be9b593e11f4e0a2c936926f295a3d0c23a8b28847b08f43718b30847b109c21581b90ebe070411e875b23523b1c76282bf244e4a3497086d71661131e16a82dd235108f69e993cf26ca003c020823d218e40647b381990222297410289d2847b0b7416282b51fa5070692892b901120b747db9365200106ee0e0964129a106e6592842708563e840c581bb047a0fcc57e874d079206e457081c129a21f6c41183c505562c420dcc1ff13a60ccc59841758aca16bc28d83f30e321d342dc81c129a2) (ReplayFast.packedGroup 6 0xc74065840101ae3f9c82c82e7808e53f211ec3c909de001c1158427013e08b411e8b11194e555c9f0899704062a4c5cc86a711ce327a11ec3c909de001c1158427013e08b415582e7047a0c7418f8a290416315a173c4ef07ee0f1a11ec42b084e49448f68e950e665a947de9274845b32946a38b331a1a0fdc155874d037e0f14413882910021f841168a2b01960c74173422d840a07fc5589579176d027e1168fa707161ffc04f422d8e420aec3a287ff0a9a5be20c5c3f90d2502be2638d08813f1c842998392800f022411e818b045a02bc04f8007085613bc21384172b1a40bc268875f194640bc18e8a2904be04d409182a71dd2151c49f8733075a20643f38c7d22d60bb4824423d831608b405780c309de109c1e4836d02ea08f46878099037e2ee4a6887db0f9e07442c785b103763504154820b09a228b417c818a847b062c11680af084e1c6411e836d02ea06fc2ac82f105f30c7465142f1831608b405783c906da05d411e874d037e1c64213855905f102be05782d505e115663a683c909a20aa41e2882311761b5c3b944d1a05e1bb425b91a485f328a497981ff03762ed2178c22d0856109c2688dfb0f4637f4333423d86da05d4116818b013e0f2411e8d0d252208140ff8aa309322eac3498d06847b0e8455189970f0a34220c5c18b045b0be42ac418b884e10ac04f818b0ebe08b4178800704be3a548bd84d110aa12e411e4571994a0fdc6a3455989de05d417588d28a8f19ec99a42f18a8a15442ea8ea31d06399474987410e662e2211ed275215649b430787332db2149cac18704845b22240c5c09f000e097c2158417047a0bc411691811fde00d42a3836d03163d5c943860f0e662a320c5c547084e10ac1169271047a0bc400384ef03163134aed8571250a0c3c82e4547885608f41168fef084e49c4178809f09de05d47b988d30196151c924433797521e141018cf8845b08f421582f10ab208b421382e31fce13bc6268ff10ee2343c04c8337177108b6213842b05c63f9c1168fa08ab310ac11e842722f60bc42778c4d23061dc43648d448a8f0dbc6788a1f07f207fc5d442f199920bc4171971885e33eb41658fca85d70bc464b83f3192908f621584ef084e563417582f902ea234c11e931903fe0d541b187c705e20eec64b42f9800e13bc17c857116210be627782f91a1e0f1e1fa8bb901323e8217cc3f708022eac10183c6847b5634213842b05d613bc0ba88d30ee208f48fb42f187ee0ff467842eb95fa45ea11ec6a3013e10ac277817511a61db411e83f312220dbc5d587c703fe0d541b1423d99e20fe45d48203043f389467c409f8856022404f9177043e10ac04f91771d123a1c044800704be1d7c3ae89c724ba481485388632db21fb425c884525da494a10fd259241e0b8ca1b82b4813f027c044842b09de087c17882f905d6156411e958d0a8d15664449211237211be33d939c813f02242138eb31d62027a10fcb11011210ac277867911a61dc43d38559276a151c3ae846f043e17541b1918b02bd151e907854688df02243b88559276a1d7c3818e491c8e459c4e383bb2dca4254683846f02ca2a8a381c75d0ebe030c044800704be0afc52e92132142183c37884b92db2482c3f5852726e61c0a2acc559232e4e9c15f92108f4f02242158863047a1a043d348d39a1e33fc04c94c48f4f10ac04482b710c519e6044800709de15c211ec9bf047915c664b8ca707f22e640fd81ff04062a4c5068ca111a613f441e95131935155e1fc8ca682bf057c7784547a2ce0b148ca4451980616b221dc5b1293d07063c48b78813f10ac21391911f6e494415f875d240a4822003c09f000e2ffa04fc007013e07044cb83c79a120ea63c48d0a8383109c2158007013e10ec0e08b25188a2a8c1d48e8924a23a1c228875f0eba0f1c4e38cbf214e5b940b28d0687532a8c5928c45073a0ea413d826319e23434b49816f1a0e05948558ef521321dc402e90b1189a2c3409a945a8877001c5928c45013e0f244f28205041607fc5518d09175606f421d8d070932131e3c28d0c83832c948bd917708de2a8c1ce83a919e23434b49816f0382341a237c1fb1756100464b409f800e13bc687400789de001c04f8c55181e0cb46a2443b8ae205ec0b288d90fa2500c0ce828128910e1637e940c86ab007c00880d2813f001c7d081bf09de0f2462a80991772027c4cb82051a8228b42d880cb03a21f349a394fb194d027e00384ef1f42315404c8bb9181e10ac2138ab3013e082c5168071287a02847a1833787ea329a04fc00709de3e8462a809917720f246a28d4115661e3c6a384991a763554653409983f607fc1018ab3145a350446985011a89001e2158427000e027c8bd83f707f20cdc04c8aef170229e4101838518121e14606433783f62e6204cc007013e109c215917b07ee2a4c003809f084e10ac8bd83f901320fdc1f9917707920ea419b8b3315c21264101816f165e0d548494337a2ee0ea40df8337040632941c2c49902de424c0b28d3506ab1e24110433787522ea41078bb708de3a8204cc42b0206081410581ff14d62ecc570878901322ec40b781c182ca424a04fc09f0382082c17bcc090f12302a0e0c09f011227c418e8bf0813f109c0038089065a0cac04f83f923220a0478e80af026a28a2057c4271ca2)) (q (ReplayFast.packedGroup 6 0x576c09993b903860d34b9381e903de0944a5480fa83df0d8c88f82eb2bf6351a0f4c16f2202422415581ba83872acc0cecab10f062aba0c6c007007e12640c689b1084a550c99895ad00ae06744cf836303860bacaa1899f12fe087a0cec18d084a170c003819d27ae063c61685a90b565be414885af057506761128007007e12640c689b1084a550cad6805706c624e40e1829105d60aec005875f227d0636003819d03d226bc219840301320be43d0818d0a5907a60ce803f093205bc00384331096015c15580071e0643f487c907f063e066455741c382de2cd45598d3b02ca420c83f83bb21110676003819d135e01742198403187a0ada0ddcc9f16220594549419d80ae001c2e18433066e212c155804d033a14cc0f4875b0ebe3ca487c85c31f92368c01e948d0bea3b220cec0070866212c02b82ab21f2001c219884b066e015c15595ad0376070c005819c838700f461996e28377001c467419d824240cc88482f32ab21a7c9ce90e4807f56b402b8007030606749e4898b0b160cdc0dd884b080610941558099045a00fc0c18cff038607bc178809128ba23ec60741c39312261c2e185ab038a070c0b9898320be233a116d3c9131600fc2c58183132e08b40b9889d132e262c0dd884b08060ea4a2e821f11f60bda1d4c33709160bc661988ce845b1cb4292870b277656f415d871f0e36309ca7c822b92ea1e244bd41bba792262c01f81832a8607d4b5f817300b604ac2f3870b05760a6c2448de0833b265cad6819d034356b40cfcc571a8d067662b80ed98ca34fa057ccf919fe1e1467e4099856a576c05f81ee80af001c02b8bab01323424ad68174813356b499883d480af2c940de80070792026451080af00ae1f6c9a387cf10fa509c68485b1093a058c0768d03276e341c46c9447154503b62b680ed0b8d02be00383c9164a02640578a2082eb0ea468740ed89f6342a057ccf1283a343c1d48d092e9a342c3c18d0c813306f406580991a0e523c68485b103a21f349a3805719e25074b49809f898e343a04cc1bd0b6607443e89403013234244cb85cd1546340c0bd80ec813356dc2808d0a80af06f4a85947d2bd6343a003c3c909de027c1b68175015e001c0fd82050112015c6878d07175628842d9950b037a5c2202bc09f000e07ec0448205132e02bc1b68175079206fc02b8bb113c22ecc06595b70a022ed202bc09f06da05d40df84ef000e02241028997079253443ed87cf00ae350421d8a2c80af027ca6887db0f9e0db40ba81bf000e02241028997015e0f2402b8bef0b6634d202bc5b10f1207440658a28800f02bc04f836d02ea105c1e48057013216e438c822b02fa001c1f983ff1a0e2eac28d81650ad607fc1018a211a12032c0e587cd0fa21f3c434940310fe11640cf819d150206844ca8d0d00da340c5ff84ed2e8d001e1158099015e05bc20b8057013e0db40ba80070856109c1e4822d216e0eb40b28d070e9a06fc0dd83c5176220a40ff82030faa289421d8d34845b08ac057816f013e0db40ba8007114e109c1d0822d05e206640b28d39066e3c9c1b88f50866f0104abb93cf05750bc685a8371213908b604f822b07420e74213842b000e0db445380af02de08b49f08fa705e2066486190c500661ba430184752d3e1952178c007086e3e9c04f822b0742109c215836d114e02bc0b7822d082e015c0ba8ef902ca34e415d875f26ca0be49358ede845b494485584850332471421b8f428457026420b80af00ae027c1b68175000e4f84215842707922a8c555874d07e616cc11583c3075a0dc411691c524da3e9c21b926f1e861cdc23a8ab1295a2a9a116c09f0456109c2158007082e02bc02b809915460fcc1e4836d02ea1d3455585b307860eb41b8816f27c208b4161833705e21ccc2938ab123ca3e9c15d43c3837e06ec1e28a6b105207fc3ea949f139508b604f836d02ea02bc55585b301322a8c1f981bf0e9a105c02b800727c2109c1e4875f26ca08b43e68821078a0b0c1629018845b2a8c0df81d124d60304260422b813e0db40ba80af155616cc28d809915460fcc0df874d0b7205bc00388a727c2109c1e490b507864a6c414852710da4a8424d875f26ca130204cc0af082e015c04f836d02ea13bc1e48ab31a1e34ec46980990d262ee2057c09f06da05d400393e109de109c2f388e7047a158c2bf857b015e351c6a08ab31a52343c62a8717074216d40be809911a62ee475792b729a2103c3ee846d0f4902be003809f06da05d421584ef084e0f2411e857b0afe15342a593e111ce179c057836d114e02243a681bf07e608ac5568d231a7e05f472c83ad03760f145d9882503fe500c6ea8a26845708ac3c2822c847b4f8411e43ada4a20b14161950e866f49d41619275203a0b14aa892e285f30adc15a85e126cd0bc68558f91058a5544863423d96024fc204fc00727c210ac27784270792022404f817519e233fc11e8cfd0bce33dc17582f10196287c10281ff15421a4c5d442f1800e0f2421384ef0112027c0ba8cff085633c411e8cfd27c2179c1758cf70b661d340df81d10f9a2084af18c94847b33fc11e83f9066d08f61788a1f019608f47f3925126ca1ccc93a42f184161e1467c423d866633ea04fc007045610ac27784270792027c116823d164a343c64b87851a12082c1018a211756) (q (ReplayFast.packedGroup 6 0x2bc0e18997037e028c69e8bb507f253443c2821f03b2350c29e87212d264f14a298c4b1a6d028e051800700ae00fc07a819f015e070c4cb874d0ed609445d983f90f320aacaf1831f03721aac4138823082a50c445d818718460c4418987730f06090c06f87131a7e31446f28d2d0722162cb9e85bf08ca0e02128c78901e9070e557876b03864cc43c48aac8147067c057803f00ae028c702819181ea028c1758347084a1dac02b8007132e023412881b129b20644ac6804505e2514c2c5870b036e06040b94191932e03d4175803f05f21d7c444945306c2064217cc8bd26520304b5282b5001e02fc2284251868e02344cb80f501460bac2128007026e05140498251189a2224b5282b5056e4ca405f85e10bd219a417c914d136d0be64a197550fd253ca128c99701ea0bac01f88bd0ebe06441b082bb28a6184c319866883232ecc3c48bb481470d1c212819f015e03d43b5803f00ae001cb9282510322177c2f485eb0bda1cac17c863d1bbe0c644a18997030e028c00f81690e220d848998bb686c303d43b58057000e0fe41784191ae4a1dac0c885f70e4a30c41b08319030e583ca3282590362003400b8982863329ac5498aaf07f20aac355922883230be4a3282590032064415696f9071e53640e142f9871657cc157872129e6070a128c2b5056e005c00f85e90be20964156838a833f03d40038b310f121e0c5979331166503d602b8007033e2c0c07a8b110556094487c831f16610946a0e95db056e2224626958d056a0be42f4801704ba09420a4c087283a1d3c2e0800729c602446f294d907124f645848a33290215fc646814881eb067c581874f00ae001c20b80af01da1cb4a6f8c4d01ea252c54940f5855643e487e831f06320ecc3cb882f103d03b6581803f00ae001c0768bb701ea2e62076c057015e001c076899712322ac45498c4d05560712076c0af1606015c00383ad01da2ac407a8a92875b2c0ca0e8057000e33f464a80f5855603d21d4c019001a05ca17bd41d2bb62224626958d05f205244aa8251935a26aa076c17f00ae06fc04383d91606001c1e494d10fb61f3c0768d3f23ce03d607a81c481db16c429d81d102c6030c0d880ed1112233c116c04118b5067e01f8057000e0f245dc8c35166a02bc55989971a822ee40cf81f519fe1bdc0bf83f1261e14ec895816306e206c4a7990ed29d2250a0fac58b281a061c9e293912df103b6076895c83730fdc0dc831f0d56313493941ef816e2a2a0f4c57f0479023611d964d01190326a008740815f02bc0ca8007019207a40f784251606313424c8c9f02de059484490910ee2329a0f7c1e9019202bc0ca803f000e07bc0b78c9f02ca42040fa82f920f907d616a82d71f124e9c84741ef818214742f3945527c230bcb6781a3264a38e42d641e9800e0324057819503d207bc467895d27c222fc2f381bb20fe42041618f8883df07a400380c9015e065402b81bf079212640b78c9f02ca228c83f8f890dfa0b2415d970120f907a6003800b019202bc0ca849902de07a40dd908e83d30654064849902de030c0039331007e015c3af9551097207a42128b0303de34d40f9cd3b0f1234da0f7c75d018606fc003851b0b6605940e68e111c26422483f8e150f9a4e0c1de83bb10d6420c24d815f038e52420f4c1e902ca5aa484082bf20fd07a65d888811a69068600581e9034244620f4c00b2211068615f90de819302bc0ca803f00ae001c0648b99194a07a4ac0941d0342329a0f4c577015e00fc5cc80070552002c02b83c922621d7c0d08ca7283a2c0c6f6910f0d2614e41618c9f02c65b947cd41a18d4e1e14650948f193d063669e948f1a6d032605780070192071465240c9815e00fc02b8007019210945818b990aae0632064c889000e03b2057c0c9000e02bc581805705560654a708499189a05bc87c907f063e0882064c057055602bc003803f01925074a9b8ded0e9e17041e481a1038a22247de8760838b002c87e91090e661d7c88641a19a7e2edc207853b0d26058c69c93b71a4e13ec6a140c98e9e17040ca8007291e4cc4a09891902de1514544928d220e43f483f8737186d02be02b82ab007e001c06480af084a0636880888905f2563489f90d705c63e7a057c007015e03d644480ed85f256340768a0521be0b547d240eda19e59447cc40af80ae00fc06482ab000e02bc88040c987ea0fdc5dc40af80ae0aac01f800707b243e418f8bb51a8a55e43a6941e807f015c00395ad007e06340e2884b084a0aac0e181e9015e5d0c2bc854d02de02640649569284e20b2064cd3902ca427c18f8d42815f56b40c680af01da351a057c05703d2001cad6803f031a07140e1884b0556109420183d90e2a06843a680c92bc61e140578823074222ec8f4972d01320ad46268d2d0aba03d2064c7150e9a578c0578825104605f41d08815117603220f4c18d166656b47d48b34838b001c219818d007e56b402b800703d207145568e85156507160038057007e06340f495432b5a08b40f981f5038a063c15a81ef05e108b602b803f031a576c00381e92a8656b400582f103de09449eb818f2c1e5a8c6248045272608b421842f1a2020aac41e91e684a3576c00395432b5a07bc0c78c2d2c1e4e4c14795f5045b1d7c899857083d3550cad697430af2534c2e8854b0a9a) (ReplayFast.packedGroup 6 0x50a4a21962507b2330c6b08bd301ba046c0bd86a30a2e361c4728d8f0a1e172c2a4932f188e035418f8596823703345618a2503aa08342e68d87098e330a08cc57700e650aa076c7df0f7a046206ec1bd037e2f1a066c0cd01ba265c69a40dd8a0250f406e9331284e2894a09854b0ba2141c0a484ed01da046a0a4cad515961074ad6874f0aaa29c208dcb6d16de2d5c3c1864716e256b40a440ed8a0203742e885072826158ca138a25266250f406680ed0236059c0c68d3b0f0636c46df80730d520d5c06a80db0bc6534a0b3d33102ce07ca08dc5d10a0e504c2b19427144a50f4ad6891903e62f6c5ec8ba10d4601cc06d835681db03742809427144a174428394130a964cc4a1e81d5037a07cc08d83a101da35dc6df8dcf032623221d0c74f0a760e8208dcd67023636aa0f9c1f31ae903b622180ec81bb1404a1e820b0406289406e8b571ace2b2c6d78bd902360efc6d5411b81b2232427c87df0f7a046c04440dd8a02080c105943d01ba0efe283849f133615241df932e82cf059c5f0441d99162b521dfd5df29fa53aa06ec5010406037446384ed1762082c51283bf083a2ae45698ad7159e13460c994ec883b160c695817b0aea16ec22d8594877f009c1058a251722242c1df88ec81bb14041058a25040603746e58ad517c236fc27f857500e603642688a6681bb14041058a250406037464580ed08862f7c0b3c78317c503b66de87831b8103760138501041628940038203287a03340438ffd283a1d3c23c84290d421a7c4448089083a50642aa8bc701ba03b45df8ba1079e059a2aac3a1088614ec0de8a6087432d846de83a1159d14ee06c845b09e65412280c0cd1a6913463678356877f1c742c187450c8a299c6de83a1898e335a1abc4ff08b65d5c42c885d109e1efc23d86e902390bde201842c83e750f499894130ba2509c2b184ed0a0e28945698bdf1b5e372c6de817b14ce232445a872f099907160e587b9023d0686b5294de829329845738b5714ce2d82076cad1040629c206ecb6b04062b9a066c08d1659031e12291ba811b023426840af8b4e12f2046c0af1a0e16c40f9808d2b5a0d5c04482ab079e033406e8a25018e4ef4a7d40dd840a03b458182f7038a037487c40ed839a43fa066cbdf0f1e2f82046c1f30a7a0232049c0932ba10236ae5864527fe16c42e294e10112313435183cf011a289406387cd0fa64d1c45080cd06661404377868f0016001c7fe408d840a538462680892b961d3c9e395a50e0e31fc046869f0ebe5cd4459408d840a002c7fe8e371606052404681a0819b33eca688bde818f06fc35a40af89a202bca0e81f2815f341c26880af018e0224066835701da4a4c6ac40ed879e021c07681cd02cd0d5e670878f19bd059e15590ff0852481c8f583a101bb0c7c6e540cdaa7a2b52063c0c70f1e1e246e740c79b9a1e146e540af818e2adc67d8789015e356a063c1f3018e02be38e85b10e9e25cc4b88c9f29be54b45d888992cea022435d86b9015e4f043b140c7837e16c447788eb15322b4c1f795ad29c229c4351817f29a21f6c3e7882301120f3c155831f0a7607441df8591019a031c1ab80dd0f82059a29fc0df290d14f620293de89bb137429cc7930f2a372a299c4eb004d13be0bd83e92a1113766cc878f1b35134669b87951a29110e2798442898f13fc06b951b2692524a24dc49b098e467c1728fba898f0b84171900c893740a48d782df25ad1226032854f0b5a13745dd441d844e088c112855522ca107414f819f0e6e24b2242d5d7096a5022236d46117d911460208ae2888b4ed4273443b86c21d92219cf8f217e0b4485144318112205c29f4427a7821da2212d20705fe4192078c49f01e10d8602b83d6863323dc1b082c706310d861b0919c87eb0814a7143f198b64f3c3b443c780aa18b4aa043c5826a10d21e1d21f05f641421dec03308890eee8f98fed059a49921d6d2611fd20b348f7438985860b6490d43879e5e487c1ae91ba87033b74808835d1f890d8647b82c122f90c6690c82bf24c50c4e1888313058e0b4c87c4313a19e0b048664311a1aa43fc15f911085f310fc22084e3004d0bc609e843485d70224154d3cb05520bac16082db22e10bae8c082cf22c50aa69e594c105c2574a0b9c1730111094605a93a704874c943b2421f82860a920fad4010e890766500823e839b22240e1d6a50ec906e6308894c833f067c8c79207057e493a0cfc19f23d20b4c8b3419f858e0b048bb419d837a05ec77981cc83234ff40c89013058648820c8c2d905823f7a0b9ce0f02e606441618e44832305cc90e82d91fb505ce16d82dd058a3f4207ac2f32375028e21a8057807e0222012c013004a05ca01fc19f015e03d4003803f132e4cc40ce403f807e067c0518057037e0f240c88d3d14522ed42d880cb03a21f349a394fb194506460cf80af014603d43c48aad007e067c02b80f50e9a001c5d98a2707f2032c19987831a7e06e42128e2f1c623e7c0fa835519f2064448886c9227d06e60038f991c52389c1aa81912232002c9da8e3e83231d749c183868147015c0cf80af01ea1d3401f80070386265c05181910fb61f3c41181b904a22ecc1fc95e3194106e60df874d079234f45da85b107f212740e883c502c6030c15494e3011a233a051c3c9000e015c01f80f5033e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5122042c185010a06da1afc56709990d4e283948883b715849d996f0832752543dd41558de215ac2dc85b30a360d4c37f874b114a1dcc3e5867506be055443740838ad6020a012c02509de28ac68684dd032616cc6a1833b2e722edc2638cfd030e076a263c4dd004a13bc51581932e722edc68681bf0b0a1d3c97c817f133650f469884c71a4d13be0c9973709bb009469f83df8f2a350a04cc089055602620e5d43d1336291c0e58a4c83b70f7c0df85850b96266c276968d03b61f6c3ef87cf0f7a4fbc47a811c898f159c29d8713099911fe87582ff21fd107620e971c8133026487f441d864a0cec50d4193804a064c55841cb81be116c27895048327064c0128bbd2886072c3e69347176e5d6c2778cba839705942d98c41039e06f45e54193804a2ac420e802519fa0094292816f0736059484281cb040215ac0be8b871df61f143e78bbd03261e04636447b89e214fa20ec025119a0f9423d8693083911ee01283c9079a35341cc893728d110765e08b8d1795072e23d8025039610741ec88ff08fd1076a14841c88ff2f943ca8be688f7510c20ec025083911662d99433279a323a20ec41d08b23bfc0e544599332357220ecd810f2a35f21dfd05727f247aa1d0d5012831064e2d9819283972b6c3ca8adc8327072c0c9816515750e5e894842122210dd64cd8d2e81df506c5da402581de0094a0d871d0b82105c3a793df0ef2166420594cd28e21a5473793c10cf60f5c7fe43158dc2498a0d9c47f11bd03ce15b89b8812717ac079402581de170420b8093004a0c540d9821327be0dd42054395a7f6537a1bbc323174506ce1ca8a2917864f7c38e8417036620dc4428995183e13dc0c1858b1a4a34bcb7e943926260d440f38e26836715945148bc327be102467d83d929c226cc0c1858b0e3a108c4bd8d0b19460ddc0df944f270a5bf437e87070e123494432950d09fa058c6978519036606d406d81e70536416a18ac795004b34f404980ef0b82105c0128213062a0dd6a6695b32ddd0c564788025a88633e438e818325fe53849ef8951082e1d3c2e0852507ae162c3a087090e0e1bdc3a2831506a20a6c6a480252e0a1d9218ad2431d1a493c1b88b09238507461cb8c08812703bc2c585c10b660dd40e8874f062a53844788187299a56cca388695278e1bf43838709012654340da8163190a218443393470fae4fbc5e48d71197206f44b74395879a342a1bbc39718150dd63ca81d181de162c20b874f27be5c5497f8315081651c434a93c70dfa1c2404981b502c6074218ac74f2b4a1c2418a431ba3be1b6c8f043158916162c38e874511aa53920e8cbb303a234220fbcb8b10c907460de85b3039e4f44432418d828a130a077c0ef031a160c20b831b03ee07444e481e5062a0f345514315a9c24f7c1ec95d90e0e1c2455086a30a36272c54988e32a1a2aa42db80db287a2a9c2b3975708b6217442d8839100a108c18a837506ee150a0fbc583082e07dc18dc20d0b9d07de0b2856b03a207dc67d817d07322e1ca358efb28061bf465c8a35106a0f8cb388b97084507de0e885830e3a1d3ca7088c70d4613b418d81f7079a33c20fbc1f703a233c218dc1650ad605f41cc8b8728d23bec3e486fd114220c4b388325142107de0df8b8483a3160c38e818f08122bec1ca8e9c831b063407781f70f2a0744bad88ff07d232e20e8c0ef03a21d3c1d041f783a22eccbad88ff07d232da0e8c1650ad6105c10b94c303a207dc67d41d182ca15ac3ca895127be0f640e88c41037e0f343e887cf1146213ca0188330dfa2e1c2118a2f289e0aec2c386451aae2a0427f854083a3352c1cc8b87280620d45a0842282cf35946bd8d651ad235942788d6e81df07440ef81d101de059c0778aac81e717c436040ef8e3a03bc3ca831b01e633ea18dc79502ca15ac0fbc17d07322e1c77d9403197220d41f1831b011103be0b2856b0e3a0efc4dd8d7b137a31040df83cd0fa2228ca0186fd170e33ec0c7840913fe4ebc2d5875503ee0e4c15d80ef0c7a096432f951e877f1c741df80f3831e10244ff93af0b561d5c0fb839301e65a1a1dfc74f27be53841ec841d1a9606fc1e688a30dfa513c15d8549278e1d841df8946883b05942b5817d07322e1ca348efb28061bf465b8835064a51d421143bf81e64cf20e8d71303a21d3c1d08a750f2a29ca1d0c41717661e545e481bf079a228c37e820787ae1d8a0e8d3df07b223fc0c6caad02cf1e54557411b879a0e9ca9083db2875037669b80dd019a046c6cd816703a25ce40c641f381b65d5a0e8cce117c2366c0de85850b9613b437c8a252bca1f7ca1e899b10b636c429f8dbe82cf033408d81671b35046e3c8811a832706fc1e681d0823703340c980dd019a046c2c28c3b03fa081c5e981bd17a6289466180d70b961d3c288899b1b0e11e46c780fd0c8e1ab429d907b0e521ddc4a7907483271e0c6ce40dd9a6e037469c418d8f16373a06ec79101b9059e26e87911b8d03760668d9b1b321e0c6ce811b01ba2b0ca1e84791b3650f46c386470e9e16f46a885771ac2059c512952100e613fc3e187c9268e2144a68811908f62f4c6c784590a0e127c99785d11d9a07842d641678a2a509c2e582010a9658ba0a4c6a31231046e0668d9b1b321e3c6cb40dd819a36646cd8ac309ba1e0c6cb8d9d0e9e) (ReplayFast.packedGroup 6 0x1be08d808301ba16cc01285691a1e073c5598985194e28b45d39677037e51dc1c285371df60f74191886500de18340bc80c51951135625194ea82bb0e9c41d411b804a1e1c0128791287a046c37c8a290af200940ae81bd1a16131e4cd8d251a8a34bc3a7971f0a761ca467d40ef8f2203ba0aec15d01de046e2bc948b023600943c88a2883bf1e444e7411ba87a15e420b810303be046c01294430f2207e46a241b3893e06cca57411b804a040c253879119f6342c6928bc30235129e0ae8aae80eb01cc03a8a7e893318bcb7d448b8066140a1c7c6d1071d0e162d98384843b1c6c10e447b824230ca234c033190111660668b4a88ab1e4c01240838e5a020a226c1332849108e385970a883f15bcb40441d8a2a263a206c0bb141500de01b96b487cf16fc26a43e58c265c121f1c2f32dcd0f7e2bb891687a702b41e9438f860e38f21c2c56b0a550df6286972a86f713cc5334377a39e41841869298855f0cec1bb420789920c3435941f98f0e00920aec791004904769f088e6804b0474012808301b9047608e8579133650f40418207055e523c0fc81fd06f605741f28bb71a4e34c40bf8a912a3907e6157811d0af2081ca0484ed010650f44cd837d079a107c0fc437d82ba020c20b92f5023a15e44cd943d055e040c103940909da07e41ed841d084620d4a018ab118f2349a0fccabb1b0235b40be833b03f214c2157c11d2812020c28a8a2a840f020c0ae8cfc83f335cc06d8cba83ef5a345d280db17b907ce03984f3023d072e0398f5c82bb020c01280dd02ba04742bc81cb023a522c08e841703bf0834a0941cb8396020ca218d468397020c1c7415d823a15e4041941b03e61be40e5811d0af2077c9db81f30106506caeb85cb1336129c0fc85790a3a16f43a787292b6258942d6863b02ba11a400b81c683e7020c08e81df283615e49db81f3023a1be408e80830f16266c6758be71b6e4d0c6e181bd2e761abca58975683e71e2c0fb41df83e604742bc808303be1be410381cb94b227ac52a8a1b0e9e1ca40de81ca840f077c0f98187023a15e428e85bd0106105ca1e899b040e07e60fc8cee840f1d3c394820711be14a20fcc0831bae2fac6dd8dc5037a5794a58847a83bf07cc08e85790df2020c1c2811d0f1633ac5f38a5501ae24543ef943d1336216c6db81df1b8507de37c8a5483e7506c08e41df8d5e07ca0d9c5bf0e5659820b4c43f088214ca08ec11d01060f7a08ec0831a7d023695a9207060e4192041c08d023a00940418169089a25eca7b4169ae9e179c21e94f70f16261a041c08d023a020c2c1841703ee523a08ec08d010600940b48d370b064cc4463872106fa2ec420b9741144a0cec0d981df0d2a13b43c5811d1336370208ec417290603643db811d00da32249c8963883bf0fa41f68ce283671a5438387092e822894a3885bd2b6653340c38721118e160ca70874f278e2304a1293c10d0a16bc1c896890366381c06b8c9e82d3020c0128d3711e207e2046c025011a5d3c0b481d18f1a1e546a24169ae9e07446a04083804a020c0b481df283612620efc1df288634dc0fcc78b1a75077e463941b03be4f7c1ec83e3144a2aac67b8bc3073205f42118835280637542888d2083bf289446381df0f1634da0efcdcd1ab62b5c6bc833b07b60e640be83cd084620d4a018dd50a2236ca0b4c1690f1a07463c58d3c8307419418692b482d3020c012808d2e9e05a42d8945502c61e545168d8327de1f3c43f88952d2a36e20b4c08d2e9e3502041c1df0106009415784550f1a07442e183e7030607e49ea816919f10f9e3c58ad883a31e341b683e70ed6105c24c848b03f20744206912a88ab009404182af032a12621f1c3cd1a0d0abe3c68d3482d35334ad9816882af013c24940eb89ca009a041c02503be170c20b82af010614742be870d0e16179c5858455040e055c24581f90d2a03aa0abc75328aa1c2c2be851d2aba59740ab8c73280218d439e42afae9e077c046c08d1a6903ae2e18417081a0abcb0380eb21da26444af8245125d0e4e6788c97048a2ffa041c08d1b9100960418025071f1e2c6a14025810600946a3438587c20fb45e5437b837a06fc5e5435fa4be1084955418582ca0612157cd0f07b633fa123c1051ffd05561718f9c81031954a9f80808107009420b81550b7a160c463824701060decba084111a8a0d7c1578cfa86f7020c1bd815486fb105c0fbd48b0419020e0128155048e07dc2c1941b19462abc6858083037e0f3467d83851145020e557897912fa020a0fbc1df19da295c19181f6848f055401282470f160decba088c7194e105c2088bb9145a304c06b85070d8603f469986ad20ed0abe39081870d2a51c41c783930e0e175415781db052606d21bdd331082e5c4c106424782aa009412383250f1607de0ef941b0b060dec0e78ba71566343c67f856b037e1c840fb437b974e14940b7841706da0f8c206834f2155091e3c58ca682ab00942638d450f1a131c69e408387d61c64041839911ba05f477f87c30f8a500c22c8813116e195c306837d06f6091c0aa44cd8f16133226ec01704b913363ca8ce8898f009420dc78b0f2a35021afca290e322ed468592fd02fe1d3448885070a2234bc1af8d1e8833059455741cf879a343a0c2c8ff083206f42d981cf0fa2500c2b588ad0836)) (q (ReplayFast.packedGroup 6 0xb8c96e830d20e11fa6b5287788fc3334c0aa47df8f8e47823eec79923c11f5e8cf82cb24351f363e6826704e63c6a3ead0710fa7411c16590508fa33cbc7b183071dd91f368cf8f5f04ca477a0dac1b521d50c163e6830523c60bf490f47cda42a4b1418091d88f97477c8ae827d23a50c16185830523751f268d1830d208d1f1e7e282e322b91f16808830d1f011f06969919d05c6402a3dec42909a91ee68ee8f25021a413a3d3c7a723c646ec183904e8f4f1e9c53d830120e51e9e90f830d20a11e968cd82cb242d1e8e90c82cb23391e7696a830d20d91e668ae82cb23751e163a88c632a3d1cbe13d82631e8251948e143a39ffa1cbc93383a324ca1b6c598477dab8652ba3b9cffd0b191db61328f408ec31b6c93241bf837e3f923aec6312aa51d6e08690568e5f1cbc3868b308eaf398c578475592261e344844561835e069c2b0474d8446089c4dc472f9ffa0e8e39783a28e971e245a947418c62562cb608173002a1c9239fcaf715e21e4c5794733a76a2e3a397c6311ce61afa392c2270d0e109a192c63127610c8e19283228e330bdca38820e81e703cc4dc460d8c52183238bc2a5085a213421a427984f20984136919e84f3457413c91de865318c431c8744818b03141948335064228fa062c9f9018a305a38ad21905d24772079c68701e51c1611182bb0e0a1d12389c6e30dda4b4a386c6e30dd24b5a382c623110d1c0e26a80888d63320c43d46af8c7a0eba07ac0f520a20ba482740f585da03d2314c1170222402a2e1c5af1e11159e2b38f5d021e3bb2221c29f0c7a5ab21e6c3cd054d0e8e2a082230d62499c93486c90b860e8c1a98b650ed21d94311874f0ea631cc5bd87710d5e497c22185832802204432d8744888750f45ad85c716f2265cba9884b0886298a2e1c6b124ce49a433886c90a82088c2e1872d121e1da438487070eca20443a98c7304be536c31492650bfe1bfe32794a11319170e358926724d21b245bc85c316e51bc64d389c50f1a26f2377c0412b2905e631781788d6b22d457446b18aae2cc2355c71f2aa5110e4ec844315d10d4e1a985491335170e3c285c28d53212c0f383c28d4f03e4030937e8d1f4c943be457b817615ea342c02d00f919e680882f51f89190e32188c48ceb02ec99945c7969e171c5bc456f8ade478c17990728ccf4f642c64657817639a231ad60d0b19183e21089f28c1b3b7408a82408be317c476e81071dd917d6b988edc8be3042c0888f808bc704447b1458b940e33aa04ed3c128021d142a4864280bf0274050858b00bd173e3c28b7a8b8f1e1c2e1cffd16f516ee3388206850b0a1413591de80c3018407c45b984d23d522dac28123a516c65278a550f0a295a2d7c117226d08560f382148b573b0c75c85271c350ac67978f631e4a0ba419f880b100e1e7c3fe82b08b370d7417a8f6e8b3316647af82812561166614282831ea9165e0cc902c87870f0c17782ed20e506060c08e7c8b2b499413e924e8b230b5c96b458f8b1e3c6c142919e8b1f09e413b8f5e8b0b166c13b82611e4915ee0f393328aef1cdc95a436b8c2200ec223966506d515c617a91d08adf0bd417d904e8adb1de42b5c63f04b915a63ce87f28acf045c085906c8ab3048c21a45438a8645722abc6e30dae4b72191c9d9163a0c8c5a74555827a44ea2a1d1c305ae47822a0c1c31371054e0a984528003222c44687f5107e093400084468a63016c298452b891a14aa29fc1e718ed14ee02e8293027300f409c952489330d7443b84988a6f1b1c91545338c3e5712298c12d013914ae31882991e7d0d6e1b9835a8a53136c9954525807a57e21eec52507ba0fac5a24525962a0f845904325864a2c5c19d89d0864b0c9c19289d489df13bc35486ab1631140e3448f6481b7036c66080d701be28ea06dc9e717a2036c5cf45018a02275c06f89d08a03035c06c8b1889df2dec59086ad16d11356005913a898f3ffc253d18f0592481a0aad13b02aa435222acfff231e0b8c95943d1807a1cfa1e6c03d29910e1661794a684773e5c11d804b0361076e6ed81da855f468c80882c9243d07e6b588f9c83bf100c0ff8c2c839f1cac61f41b5a27a0c0487f402588aa0092037cf4124c611cc930402580de06d401241bf9e82041482b41b58f2234f20c2c67700aa18bc1808179849a21dc358411b92664032077c47b01622a2c14e4083801e1352037c0250f22046c041806f01de1be406e8185155d03be0128787004a1e44077415d9b421fba077c06f037a075420b80ef1a8a1d3c48e81790e522864276850702ba58b4525417980de075420b891d0236289401285690a3616ec67d871725fa05fc3ee87a502bb50f42838a4508b6292a077c0ef1a8a0f4403781d5082e2474276942907b201bc08d808301ba1a4c2d981bd1946342c55780d72bca33cc2c281870fbe058c0da87bd2bb903be03781d5173601bc01281bd0236020c06e8d0b11fe50f45578585098d01be0fc806e818b0c8c5fb406f804a01bc3c88bb480df5d4403780c501de0092062c0c502ba0094a21879113d105760ae80c5004a046c04180dd02f2077a0aec0c5004a1e4451a40c5818a0f3408d808301ba00940df942928860f64157815d0f2229d20dfc11b0106037401284a702f33bfc47940c5804a1e44685406f804a01bc3c8941b17d1) (q (ReplayFast.packedGroup 6 0xe1609d90ea84871fbc121829701121f7c12887dc848702243f78297070a090c3be83470f9221ae097913a8f93181c3e48c4d10d620f60a3913a8f930c2c3decc4d0f911df63f78297070a181c1138243201e0a6c7b08ebf1d821ef47b280c10bc217a42f9877c900310a489d47e1942e1e2450e477d9d7e3b043be47bd852e181c1138805020a0304451850b143221f432d865f0ef90e1604487ef0536090c7b08297234200c4959825f070a14bc02492cd0c225b4c3f287ed0fea2114223847325a6576c47b921d12c24b721c2c243070a1cc609d913a870b090c83887ef05363d8414b91a100624acc12f87310fc248741a782ff082e1ef41c247e1a76a4cb496e804924024b343f986110fce5b4a398c24320e21fbc959829b1ec20a5c12f834f04a2105c90e82ff19ca2bfc214873104e1090e12180888fab3e7408290388f971f2c805810520d91f2e089810d1f011c4e3e58cd31e111b8683682ff24310c2e58e8025198d090e3f782970486181c18586c912a61a1c15b860686170a5c3038c4d0615182e8c782e31ffd0c2e14b829b0e26015412f8953061620043f082970f9223d458e8051019610a47ce42438fde0a5c30586e10d92090caed882f11ee2182121c7d5016a090a3eac7ef052e0a6c30586c90ec21b8412f887f105e04fc1a784170f7a0c0c1c2c27106e60e1462f87830f1e50746744761906a4ed47b1460b8fde0a6c14b8761027e182c29780450faa23dcaed8297107a21fa47bc13f09b6385a41ec2cb03320d3caef84d519a607ec1828a9a8fab576c41a460b8ec204fc25a87ef05360a5c12f860b0faa4ed443f834f082e1354214830304e23394398c373070a317ca0e87308fab1fbc12f829705361d8409f84b50c16094402a87ef052e097c57f834f085209c418588608c173c6c41a8f5b1dda182c9da803b129a3d8a3b0c7ef05360a5c12f876100aa1f542978049008a576c43f882f0f4a0b2c2398469126201ea3eac7ef052e0a6c3b088f7276a20bc3ea810d11fe0d1c41e8a1891ff2bfc09d881091ef1fbc14b829b0ec2094447b48fb821a23d4186834f027644f247bc82f0faa1e9c08688f580a20d1c50c481193b2009451f476184a220d2389cf1b05c63b722cdc6cd0b350c56389831524cd03d607a8c86834b17fc0d245b99d223a342dc470d8e1a1d8493347ef90221fba2abc55711ee499a185c6710ee20c2c0bc47ef8fde150202fc7390e76017a136c8f522f1017ea1a805e84d7256c136826b1ebd23de36492688b6b470c2da8f248b731584888426f84de09ac2dc426f9e8209bc92748f584c60984927476d8b0a1db48bc468580aa1a12479d5a3125523c6311876891df57b43b448ed828e5db2475c26f25651fbe40887ee91bf52e43b248bb89d614623f7c0891176237c3f7834c91cf3c247ce8113226d237e45d882b11bd23963b88cec91bf22ec30384bf818212fa46ed0d521d6098c894457d8afa161c3cd48d5a2721b6c89d48cf919e009460b48d399961e2466248cf95e239ac57948cd825e5db2464cfc51e4a044c8ee48bb84a222ea45ecc17004a2bd245dc703069922de6cf802516e51cfe39f8025182e30543c78c188eaf1d5c0128c17182a1e2460d438580aa0dcc12487f7103a0ec40ca8199070a0b2a45ad5f70ed122ce10984d482a711eca7e87cd106a01240a948ad80ce4e62451cc4d1145137631f84dd0569229e31e85db04b1229662187450b0e0282451d5db0f912246448831a913b01cc0cc8ccd126a333a443c887113922867808eac913b4b5c36492d891331c2463887a712b2027244acc710f4e2564a6d4891ae461b6c90e82ff20e1221e36786db25b91a0e31e8965260e0964202872900d21dec2d386831f992216b8192ae91033cbc7928f5906f23d3a165d0a3212e0b2c85f487fa40e4acc165918e90fb286c3c78a1690ef250ca5b82a28f1b26ec4d2878d138521be4378cf523a521be43782652e0e463a437cf1b04c63d52436c86d25a61b6c968486d8dc21b9c96b486b90d64b5436492d290d71b5437092dc90d304ec57f483d907a0c0a432c49f1279218e3de8302907b10a457f4833a6ba5d1a3e5cf2f05fa3d6232ac83d106515de41c87a5107611d422988451122194432a862b0aed054e41c87dd0f4a20ec316847502a5099e3e582672562098c8cf4861a3460b2c90f485da59e476c186906a90b7177c12c48599eba3b740848eec834b1cdc0d2402180c600823d2c7a525992156181885188525db2427d2d724360b44806484d907a4b2c419c4771eb50c0e1818832907b11c42398f5e884b10948e9483b8bfe18148d048398fae4b5a23fc47f20711c0e09d8702906f013470582ff1cbd0c2677682ff1e5d0c0e181904f05fa4142181c309060646ea41acf1b1ec20b2c7974833a0d2476417f9214906345a48ae82ff208d099e13387ca905f1e8c969482d905a467c78d8287231d20b6416827b04fa3d7a416d2b104fe3d52414d2d924360c1c8374271a42a466416592c284cf09c4133918e8f8b1f147e2482784ae09542ef800d047d20968088fc506023f42411c7a710430c1466981b4903f4b3480482d1242d20667af967320dd1f363e68922902b4b64186906e902720042148154900b41c47c082e3208d20068cc92c30ffb0b8c80347ef828e05523e4c7c50f92) (ReplayFast.packedGroup 6 0xa6421a842d084e06fc4a2865703ce083caef81ab0c1a1414629933a835716fc5c784350c320a647468f411fca044c93185052c2e15fc0d580cd282a369c85c41bf8be206fa0d4c0b10e2d03be07781a9066e00e2079c0f30aad06a6077803d070a00b421a8135265a26e20d2c0f30add03be3f7802d053a449c1524039870a00e407781a9005a10d409a83a10e1a11ec07a8ffd0b1503be01c8385005a1fbc14c89b9016a00f421a813501a500e601687ef054a03bc1c2802d05e203bc1c2802d0e9a0c5401c8619086a048c128843301ea1d9421e878503490d7617a8f6b06b903be01687ef054a00e41d0802d0c321d3454580ef00461d742ab4433aa9a1d92213cffd0b6103be01687ef0c321d3454580ef004603d43ae81a58b161d3c0d243a1816a2a2a1c2c02d07461fbc1c28b8f07420a6438683b887430e143b9802d02e61d343f784270aae1c3434386310cbe0e82213c773005a0e8c3a687ef054a00944d3865b0cbe554a1c2c02d0e9a1fbc3b98385084e155c38682990cb6197c4dc86872b4617dc3924427805a0f4e1d183b9804a34621d0d5a30bee109a1c2c773005a1fbc14e82a506cf197c99f431b81ea0c2a184c2dd06124b743fa82f52ab5092633c8f6b049108de11b92dc861309242fa82dd06ba4b72124cedd06ba4042121d00d201e3e0449985ff150508de75a824c83eb00b415287ee835300b414f87ee834b0e843bc40e98eb6498a01cc7ef053a00b63f78243005a478418d91df00720d1c04480e91f8a1f1c168829523763c948e98737034a032c08290eb209e10a405d8e5323b21a3c8f1877116f506968e98f2514aa0aec9e9909b0332273c9cb855f128503a63f7803901120d1c121802d23be0c6c8f0825f034a1e6414a804715163c948e994fd004602cc39b80e90f7212d48ed818388ea5d9422940e9a09e477c7308a1914aa0ef43d391db0afa1c1201cc243005a477c8f087ef04be060c074810301121f1c14a8f250ed2474c9e9909b0332324c01c40e9848600b418d91df0ed2474c8758737042e03a44a1871d0e3e1bc43c687092aa5060e0168385048600b418d91e10fde43ac10b876926ca4574151803d03524cb484d8799237619cc11b4039a7c2476a016c243007200b4436814711a900b612487ef00720c240168133097d00b63f7803904920c241a3830b044e040c121825f06ce0a5401692d720e23d84959830d0e6e4b7407483bd0d0e1b1415d92cd0046188c2be81f4805b1fbc121803902060d1c124830906ce0a5401686c5001e0fc2016c30b0fde097c40a87c5030623dc2ff802d0e6e0f1c074846b08ea0aec42e870b0f350d9e044825f09361ef422a4309868e0c2c09b8125027e04ec9da879d1e1223ec81c424980720224121824910da04fc47642498fde00e404483470206090c12f830b0e06181c14a88cd04910ace90c91d720150926044884f0c0e0c24212873701d20aec9e984330332020423a93e1103d00e612180390492313444342498072576c3f782430072069404482b3201e41c447f824885671fbc1218039034a097c1598295077231342ff862d011223dc02a83d303061cdc327888b0fea0d9ca3f43d3849224ccbbf43b9811240341248c4d10290ace4518088834b02d49968a8b007a0a8a074c5c7004a369201cc24301d200e44368887089a136c36195ad069d00e63f780390c0e0a54121825f069e02240d2921d201e092417e88012585092658e80cb14310696427862d0fbe1f743e485ff0c9e222c3fa929d06e621447fa415382a60bf47e881132431054e95f8113200d03a63f780390c0e0a54121825f0112213c31680e911221b6c90e900f20e23d84082887d0fc20f4c26a95cb2abd03a63f780390c0e0a54074921d201e41c47b0810505fe2862074c03904861fbc1a78089109e181c14a825f034a1f742ff805510aa5dfa052c2ff1fa100e6121803901622a2c70b80a510da136c44340ad8c9e223443c869c814b054c044403984861fbc12f803925ae4874838862d05fe4d2c3f9883f014a02b414a8f6108a64b3425a886d25a6043450c40ad8112487496b862d20e24d2c3f987e7234202b443684b5259a00ecb6b40ad907641c448392b2814b097c90e92d70c5a4d2c3f9883f014a0a547b08453259a12d443692d3021a2042052c25f243a4b5c316934b0ff621d43fc87b50fe61f9c17f8059234220ec185886d014a11ac329872d0ba5029690e80ad0a32131425a80e9259a075445982328073090c3f7825f069e02244858295034a015405286db0bfe218c2ff9065084a481c3be8039096a11dc95740a584861fbc1a7890b052a069402a8a8b014a022420b825f243641bcb9192b10ce615a44368691096a4b2c0198911227210a4960837304921fcc3fb869b107e20741598447077201cc94a83b10ffe4b6a488cffd0fc115a602a8a19021a44e49688429096a4b0496583730c1215a4124490b8112097c41c87d30db617fc43f890780b2218e39b88632efd06967af86db034923fe18686ff989a4b721bbc7370dfd0d9e1b6837106ee0d9c3b448f79ebe3bb47aa8f630bfe016439b88f5861a5dfa451c25f0936182c3dec089100a016441d87370f7a5dfa3e4c7c91ffd1f7e76e82d11e5d1f7639b89330f930b4490341a59ebe3cbc77681a51ea91df695891032559)))) (q (q (ReplayFast.packedGroup 6 0xee2070c01f01c218f40168259001a229c47789b8868b1d0431a40e1916a0382190c58b136a16c419083be867f018c0f3960a82c31664932924f050e3d02070c02d003e26e40b080e1067e00b42ab801f086a06bc605871928ba069a19fc77f0f4106be2c589b50b620c842ca917881c3007c112863726ea03820d3c58f22f23d0413f926482c300b42ab83a3004a269c60b89b9016a007c112833f105a5aac4a0805d007a516c0d38caf042600a40d7852302c2586c1b494710ccd0cfe01685570746009460b801f0c6e03148bc872f249d0bc631e82f083b7076c34b8e8c861f3d0482b924f24c2499439b83bc85e301fc12e4237a802250a074c56701d23d020fac7d51e1100b600f802d03ea18f435893b083eb007c0fa828f0522097c016880f110e022411b8953093618ac41d82f1003e00b440781f501120a444438237093620ec4a9862b04be182c338837686130894aa942f1a3424acc7b080311e210b2e3e58858848f18dc9a28069115907d600f802d114e07d2121c637146d07d600f802d101e3164044834b0f421dfc0fa8887046e20144a98813061e239211bc251005907d69a28017056906ae14392b2834b57142ef83ae80f7091c832402d803e00b43038289086100b6016873100f503be25a92cc815b1ca44aa407b805a007c04480ad10be3d841a7834d01de097c144887f25ae1cdc03d9071196214bc436804903064b3203dc02d003e02b41a780ef25ae0d34144808900fe18f412e887f0e6e097c20b836d10be3d841aa8053034a12d4966845308ea210c423881d0f620ec403d819511560b2a0d2d2d710da4b4c23b810d084e544c52240ad811200b490e801f25ba0d3412f829105120a3c96b888710fe3d84315883b0e6e15dc32784b50092222c969852f10e20e3c838405f80be1a52016c01f034a02b40168347027e07d2016c01f005a0a240d541f58c7a096434188650d8500b600f80ad10be1a8c0168089069a1d843eb825f0db621fc39b81830f4a12d402481f50a5e1f4a0fac7d70db61e8c0868477084e20cc52240ad8e06007c0568289116902b600f802d011202b441a81ad851e0d32056c089110e0d3412f8577096a012429780ac83572a2cab8801710b50696381834e807300e47844197a8e2310c12e40ff826e0d4201cccd5227100b600f802d007203be1489393260e50746d086c326264dea070c169151d02b643087d30f4659b4086956680ff00343804039803e4e4c0b48637044a2a3a016c1ad003f1fbc12f802d0746009400f91e123861b8c01c872d070a02b48ef82a501c205cc7e2840d05ba413c03f8f5281c30a7c152843523861b8c12f80e0815b00b401c87ef003e02b41b387ef005a007c1c280ad0072198c216843523a61cb48f091c30dc60e8c012825f13720a742a1803d081a04d40d281f5067e083c405819510360eca03fc5ff00fd00e600f91e1005a470c37183a3004a1fbc12f8773007205cc7e282dd015a477c2ff80ef23a6103439b904f1ea601fe4058809111e21e403f40ef803e1fbc0168039054a02b68f091c31f8a0b745c786e30746009412f82991e4a044405640e1826a0e840d491c323760b1482780f511962a7a056c345101221e4121401f805a03bc1c280ad046e007a056c02d01de05cc0568e530fde00b43a6801f03560e1421a82a5015a04c432f865b05f2554a056c1ab0fde0e1401682a50cb610b400f810301de05cc1d1825f01fe155c05680e081ff196c36280230e4902b601280ac81c305341ec810302e63a3c74592671e82493c7f2905701c249a4284932a81c3029c02a830d240219c43fc86b302f21ebc3da84cb0ede1a1464880e10aea065c07f95228357007c01680ef070a06ac11bc435028608da0d5c02d0fde06ac15242498a061d920d5c02d070a03bc00f8435035604c411b42438d32175c34e4237a7021d920d5c02d01de1fbc00f8173029a090c2ab87ef005a03bc0b9801f029a090c08183a3004a097c0d580ad849215bc184834310161e7c056805907c608da0d5d2671e82415c0d59268848718c499d850d265506ae02a825f061a19c40bc876b0b1502b68388eed0b3641ca00fc02d01de2e3c0b983850fde02b421a842d003e155c38683150c621a1c14c85290d7e06fc2028407041e1bdc0d586e3256641c494b82f306e2283a0d5d24f24860dc450f401f870a00b43f780ad086a03bc5c7817304be06ac14c840d0e320aec00f824319f60bc4083906506e25aec83042f18fde00b43a6838501de05cc05681ab171e010414c842d081a007c15d8623086a235c17881f5041e1aac4a141f5909607d42b742f18fde00b41c280ef02e602b40d58b8f053210b4206801f11ae10d4ad380970e3e083c392856f109507d60fd85db013506ae1c2802d0fde02b4216843501de1d34152865b0cbe06ac0f38d932aa506ae3a681bf11ae554a056c02d01de2e3c0b9874d015a155c38686310d0e1864ad185f72aa502b601680ef02e60e14056840d03e902b60d5802d01de0e8c3f7825f084e007c0568242803f097c933924f24ca415c00f87370bfe016447a9268803f05cc12f9267249e499482b862d0e6e17fc02c864f11161fd4a3f836d06e2490c362801f06c507d60d581f4815b041c065906f20e2419431687370bfe02b20d5c02d01de2e3c0b983850fde) (ReplayFast.packedGroup 6 0x1c8c2ab82b10dae568c8f1921f20224ad4282866f05d202a4161842106790ac61c2848d02223cbc7aa82c308420ac22b3d3d90e46088c2afc2f92605155e1d9869f2b45150e2948065003e150425b82f88a83187c111833e8a530d8c03284cd05ce022422392e48a0b178c808450385863cba27bc36306ee4b9226ec3632c1a0ebc13796c3136a2fe4193837689b3050c21a4285850a3c921c3cf8f2012149c8094381888e0d0c405879f07020b0c1c3426f84de16d225fc60d1e823f940899262891b40447e28fd1030a3b721d9c3b32385111e1bb8825058612fa1b1c01f00ca187c111848d09ba04cc17c8363068e08fc006800f088e55942038101093e13da1b1c36309b91236032801f0c3e088c1a784dd088e123421488210a165592246c065069a0a5c1a7801f09ba111c12785c10c3e088c217840701fa33646c9849f09ee136424688030cf913de2718cdd08ca231226ec065003e187c11181690f4e4b9419fd3d90d3e5062188c065036b55bc00f415189020cfa032c065062206d44fa815109ab3a6421a44cd81ea4b9225fd1bb05ea487a188c151036a27d4032838f02420a72182c12304cf0c44044415184ce06d44fa801f097e12c425b84cd01ea0c14058840702a1133600f89f5096e0be49ec869f0d420224a0c831909022562265c87d143112fe133824f0b8206d44fa801f071e02c4a3d874f27b2156c34f86a11de259a463581eb01f11236a0c8642876747ac93481851e81085610a85c32221099e0da89f500ca007c24683b304ce10ca1d9c48d036a27d4032826725c90ebe1d983ae88ab120422a448d8b1a06d44fa8065003e12dc34f808907a60be418c84810f1a5bca240c6d50dda49a222ad263067f1b5c96a426781ea0c141bb899d0d5231dc14e41b580ca06d41a3833e836b0cfc13381b5011251ec1dfc42905b9099e00f834f036a099c05884b1096e56b40a84267803e0d3c0da84b728f6019412f842904cd06d6032801f036a0efc223882108670f8c28583d30d3e027447e8958813b1beca6d809c877f1e9c9728089055e019400f83d30d3e10cc1df845488671e9c9728169112a23f4a6d41b580ca007c2198447036a12dc00f84470cb60be4128c3d304a1111e41092e48867007c25b806504be007c25c966d08661e9c972801f07a61a7c223843108ab226415d44478f4e4b940b488950cc6536c3f0969712ad10ce8ee919d25aa41b4964803b037110c637386d525b10af602682bd1bed109eb478a4e84cf44f487590ff04ce44da1e9c707281d0e1651f8a550f26293a128d187260506d6151935d2cd2284a032c25107a627d403281b5078501961e989f504a20e1400f83c301ea0c141bb806529c227dc18e808880cb0f0c21384072c1603f40329668884f27dc19389b48833392c74682bf00990f8e30d96e887a7094441183c397ea2fdc3c7878917f253845fd43bf8d9e0e8e8cf900d0592486a187d199242a0b2480342678cee1b54103903884a309444fa836707460e1412889f506ce10d4216830f04da1aa436b8c7701ea2864195808884a3099c12843bd826e0b76bbc8f9c84cf21bc0a088dc84a3099c1c283bf10de53843968417003e23742148305077a098c187877104a2221436a83c31ba50946309848105ba1234a99825127ca18cc2b043c38ee20f0a131ce5f1c96098c75643c394ae1e5c46188710bb2131427b923f11090efe133960d10464b921ded2ab23b2098c8cc43b38b621e243c78a5887634f04b7643afaa7629421d1c1352dba43521c2c3850eae538439f4385867e27d41c7836702420e121c7c0f500a10e16198826d84da470a0dac0f5024606d21bbd1c323d60c04934427984f2470c8c6926486cf1db42c291c2867f0cfc1b1c82100a10d069e09498867f1e9c028c0510ba6538418ac4cd11a50b76309848105b90c3e8f191a304c64ad216ec48d095222ea128c48d289903ce091833e81c31864016c2472b09007e00f802d01c20d9c07985570e1a0c54146861926f61434ac5947902e5092626e87e881e73ff41b380f301c200b41d1801f04920c3cb45834104be0a3415d8435040a0944396870b019a05bc20c90bd217e42a47c790c10ce217fc16e862b29464d3a128c251061d0d061b18c0a861f09241b380f301c2040c01683a3003e05cc1bb825f051a0a2c15d8435040a048c09e88330e1603340b7879b08320c3c85190bf1dee0d04816437786ce00b41a2c8b502e509261b380f301c200b400f82250ed2188c1a2968b06ee10d421681ff082a094c124876502d231ca1bbc9b506c7007c1b387690c4600b4178c2f1047d0d161b387690c4603cc070802d003e08940b984350246162c638836d0c7a554a184c3c5034d03ce016801f0612155c38680f3051a0d12079c02d01e60c2601683d283f307e488840e19ffa00b40708b8f02e60e8c00f968b0aae0ee4184828b086a10b42bd81bf14510c26016801f01c205ccb45855718162e3c47782f1801a01049a2816081c300b400f836306ee0384216840505e1038601680e1003e0e14146870d074600943b48623134e0d8c31e8308870b0d8c01693b513710dde00f83630c7a08946d086bf0be6554a1b1c363005a155c00f8367074210d4216833f19460db61e183be86d318dc31f8c432b4e0f321b3c02d0a810d8e01683a30aae)) (q (ReplayFast.packedGroup 6 0x54403295cb0e3a13b42e0801f085a10d43a283d9080e1dd409881430a8a075c90280f517ea29dc5bf840f15d9056e02181512b9610b421a82a5080e050c107415180ca007c33d86310d82135c26984db008617042168e79096e05444fa851f25150546021801f00ca19ec31886130b82088c125920501ea142c1a04043803e01942a3804302b605441528337053d09462fd94010e0e514c10741a98c620942064c78d0de20d0203dd3c10191010e0a8815b003e019433d807b0a8e1b0c35f8639008604ac09293f303131d142be82a28087019400f867b00f61afc31c85ef0bda1b0c26f97271862151c0a8815b0df6569c3858153097a0614a7580430545054eaa882a3007a21da03dc15102b6007c032867b0a8e1b0c35f8c3118e217bc31d863902a61becad389430e8a1bf4385854d093e0adc27284ed096e12cc0c48533035207d42148303039e0d94219888100f6041444e904f20d20dcc54a41a980ca007c33d815b02a60adc1a3842702b6054c1a3801f00ca19ec15b8429145211fc3f041898cf61afc361863b093e139425b80891862131c13583bf039e0c3c1b28faf06de33ec5048cac82a7019400f867b0d7e18ec361933d069d05460ad801f00ca16340a981890a8e0c440a84185a7c212f20a8c01f02b616340a9818900ca151c36184e10cf61afc31c81512e4e4b941d78185085a10d40f3858d086a0ebc044831d0b72083a0a8c1a9024205441504189803e062411683b302a60a7c0ad42e78eb23bf20c4c15302b6019400f82a50cf618c49d286bc82a716340ad801f00ca19ec1a380890d861afc97283af0c760d8c99b9727031214cc17388c911ce1c4c2148152831301940ad858d003e022436192e5068e0ebc33d86bf0c760d8cb939337093e18e42f785ed23160e0402d847b097a0af402182dd0ac242cc04d9309090e167c0c4820e870301940ad801f0a8e0a8a1b1c49f09ca12dc1b1853303ea10a4444830286c72224135c3bf060502967e28f81111202920adc01f2ade056c223836300ca007c2a3827904d6394c4fa426b88f6007c1c08127024608dc494913904d6307425c8655226d0e0600f89f7096e007c11b8c29125209ac60e84b909fa0c569688f5d08ea4b22135c67b0b0e22c4b94863b04d5056e00f956f062a1d5c1d9815b088e0e0426c823718150e0618a83b302b6111c03280890702142436143818702053211bc2370dda1b9c9324381803e4e9c8b283190dce302a18ac3b3088e0e0400f42d5862a0c2a11bd2630dd24b420adc447003e056cac7823713ee11440df4237803e056c30f83b3088e0e3a0adc3b3088e0d8c00f806504f227dc266823702b509ae135873d0e0e23cc9e042378cf612dc4fa82271b420b520adc363088e0ecc4fb84cd00ca007c158867b02b622c411b44cd803e12760df848d896e03a2223c01f088e4cdc1a6812f024a55bc240c2dd0111111e00f80650cf60d3436186bf08ca4cf221fcf2f05923c6a219cfc5201a3b748819008884f0c0c3f08a188767007c2a3806486c7007c03288972d960d8c1c0c2790c3e0e021b1d6cb112e19ec1a686c30d7e1194284849f09ca46dc09593f30d161f32188c43502520a92158c31105620d8a1c7c279070355d40eb4237807a461c11b80d286ef0b0c80540eb887e1104075431186223e021b1d0570212498a188cfe5021e402a174c4272d1e28f43c58a5283b3187c0ec40ab802e02aa16ac2b9046f008c11b920283b31a040ec4065803e222403242b1822a041c83642859c963a3416a8df684df1154614818513ee053c0a6820503fe035453e8af5170606f4a4987db0f9e127446c816328aa30920c2c18504de498c3148f5c84df044c08a8f40830b3f943148edc81530a140c2409d88aa2c7454d86931745019605494e10152007c032861f04460c4413782bb26b61c1c00a869f013909be18880a90cb6019414b801f01120f4c1588447086509ae38d88f32801075e135826f238502a60eb836300ca02a4111801f27b20ba439187270a164c0a054c36303ae0ddc0548065003e10b42038c7702d215021bbc1d700ca0d8c00f93d90e461c9c1588089088e014219ed5a311d2269a158c223096e157a0ebc0a906c616342668e5b0a51061693486cf24c90546152958e815302a41b182a506c60544054876b030a09bc032801f2b1e0ba41e14185a38647ac9348f4124ca09ac367818482a302a41b181d704de0542142c6d70dd24b62137c26b0509075e8e1826b02a30a94b6540a986c602a408181d704de054420b82b100ca554400f415180ca0d8c054815104de075c081801f071e1d3c9e38567024e04c41cb82b181120e0436b921f058640420ebc1510152040c1b1801f238649a41bb8f4103ae3f94b06825f1c121fe43d7868508d6588431993d883af05443b580a906c6019400f958f04be0ecc2409263024e04f421a838e82a302a408183630b1a13342ac84f703ae10d409881510b1a105c1c0808883af0d8c13740a9856202a4294806509ba0d8c21684070efe150c3b5825f003e1d3c9e3856709da0ba426585050dae12340eb8cfa85d3111c04441d794322e8c6758ce5020e05fc0eb8b1c85630d8c294876b09ba097c00f80650c3e088c3a793d9278e1c8c2ab40a98a8614a43b5806509ba097c1b1801f0c3e088c3a793d9278e) (q (ReplayFast.packedGroup 6 0x4c00d8009011e004c0b38137069d059e004808f069e007c032808f00264ed409d84b903ae010c0478013003e12c4350813b00ca002404c80eb0c62251c98991b72c4215742ad83d3118253d411490eb22523c2c8904099827e0d3a009c08f00120d3c04c808f042a04cc09780130012029689b913922521b9c39b82a08133010c38e808f042a04ac099812f002600241518833270a06242a693f307e2566c05291370132059a10ac08f00120d3c047801f01120854299814111120b7210ac065189a002414285d3042a004cb91829f0dce0a8439b8424854336940128b78850b007c444821500861c740098009106606240529723053e1b9c32a8d24814b0c2c0528c98842b007c4448013011e05140a3801f0966075e81c913921fe43ac784913502a70bfc8814013811e00241a7808f003e004c99b8297025e1202009c08f003e0194318894700861d3c004834f0c62184c33d849f262614243b1962101d61c2c1a0801329d504a64d489a50f1e2682047c0430012007c032808f0252054c31886bb046e4e9c18580f5054a06a60908a1282a704a4047801f2aa24e9c0d48237054211ec0a941a9811e010c2e0874f003e0224032867b001255449d38419016e3bc409486c10ec606a4270830503ae58842e9806d18ce470c8f582fd24be1ddc73481eb287258442c4821483af170438e93df0e7639da0d4c01f00ca19ec36086a101d64c4c07a962112920d020c2c13504cd054e004831a825b00943c8879516e904a60478095896e007a047c08f003e019433d815a811f025404780430e9e002400f80650cf6088c30f8129004e1b04a0c86310ef608dc0968945061620446339110825b0ac44084129812a127c0c24095803e019433d815b011e010c3a780090b82007c032867b0446187c2548095004e1b0428c94190c621dec0d48e810ba601b407a8c6701fa3a340f585ac812b010c032801f001219ec26d82b701ea174c28583d31181023e032808f003e054c0a8408f825a00240a985d3003e019433d81d70d8218c411b808f1ca60a141528095025222dc1cb8d84850b1c54931408f829a023c62d41d7825a00240a985d300ca0c4462680f4825b007c032867b02b6010c032801f0cf6142436086310012054c2e981a901ea04b415241a98e9e19ec15c93690ec5054e00f80650cf6054c0adc2b713e9054e0a9804327be007c032867b02b61b0431881a907e2164c0f3959a8353053404783f082b7007c30f82230086019433d86bb27e610f41a0415380861d3c2e0801f00ca054c4fa84a925160a140444153803e019433d8509004e1b042f581d6814b00943ca8b1a80db0e14036878f2d2101b651e879114a100260ad806d069a01b400f8043010e2224ad6874f02b6170405283630972054c00482a318ee12dc0d4883704d506a621484cb194244e489b90eb21aa44d427e83648013054c0368089003e010c043888900ca10a431889472c424c4c00490ff24460aac6864153803e01b40ad804306c612e4052825f010e22240328777082e1dac39695a70bce12dc25881a905464d74ae5815327b6139485d836f10625c8cb6b87eb10e60cdc3cb436f8852328489c913721d6435489a85dd06cb1b9c1b541a9808656b40ad801f06c6019425b8c4f03510d8e052806d0112007c021808711120efa052c01f2aa201b4021801f0c3e0a5c2998089010e222421495ad02b60d8c05295df26b502960fa84cb2272029421287372e6a1e021b1c06500da007c30f8043010e564c2998297044622243bb95ad02b6569c1e988c10a3203f41658a29141a5c8c19bc6e7053f1b848ee415b803e0194021806d053e0d1c33d8087056e10a419b8125026e21bc1b1847f02b50d8e00f829f026e21bcad6874f068e12e43b185e7019a1bf41b195cb14f22e043ec8aee86c718c49f3873b06fa251a19bc06d0086021c214801f00ca0a7c044867b056e0b7214fc3472add028633d863127ce1b0427087f080db01b402185c1003e019433d874f2b5a0adc04480a12ade27d420c826b9de202dc10fc355038d0286021801f0112019433d82b7283a56b403680a1043e27d421a819f040a048c07a8e22843f1a84ac7868b047e4fcc020959b0299054614f829d0c62588a036c0430b82007c032867b0e9e0adc044806d04d6028402195ad00da019400f867b056e087caa8815101fa0c4626f818480db007c04480650cf60adc03684d528c101b6021874f0ec6007c9e983f500ca19ec15b941d2b5a087c0508337046e0a941888cfb078a01b219bc2230cf618c4b10824b0d820e342278c5a843f0284021801f00ca19ec2168775085a101c2e082b701120f4c10f8c4f03ae09ae14e89f50832227a10fd59303ae13544fa41d784460cdc6d4415181ea0ac4265406d81ea05346758cb915362e8c036845d292d0286021801f00ca028410f826b085a12dc0a8867b080e50940eb8279056e11b20ebc61f056e08fc07a804103ae056a181c5c10eea4a2a135c01f00ca02840a882a5053e08b400f421f843e019400f867b0142054421a81310286075c181815a843f019400f80a102a2087c21a415b97f22fdc3c78bf482a319ec31896210d82136c98940a18086007c03281512b96056c13580a11d021462050c4b70cf6136c98980a103ae06fc4f78303856e03d2135c15b0086) (ReplayFast.packedGroup 6 0xe41b6848d099501a600f80650012019e33d863d0d821afca0e9481096e2192032c03900ca0d3c004806505120a4412f801b003e02240338069059607d440c84290966021c9728893011a1f4415782630e6e1b3c0c1406980ce022400d803900120ebca0e808704920efa033c0890012007c33d863d0d7e021c15b83be80cb006c01c801f037e132c062801f0012006c01c81bf00da0ebca0e948110f6003462d89f480870614932401d834627d200dc0390012007c00d804306a2007463882d505d201940df93a706d9007611293df015a25543a7867b0c7a1b041bf825907c6087400e88c08087006c01c834f00ce006c0348043007203a40474067812a01a2021c009044a007c31b861300ce12dc33d804280d3006c01c834f003600e40048225003e06fc17494e10cf618f436083d30d6227d430f87e31181010e0758340803700e4021834d003e002401c801b0086069425b958f034e133411b89f88087006c39680390012007c12f83e300860aec9ae87070972059c45c80eb00d213a40ed8431109a0944b4b8db483b74b247ae81db25a10946218884d148901a6112867b0c7a251ca8686be8087007c1f193a7007200241128637052210b421a84b701d601a4021867b04a101a6203884b0a8e0db200dc01f003600e400481a504fa0d34165823700d109f600f80090072006c0b381a58c264d1400e869f0349006e01c8009003e09f400d82890112059c165883311260e8c91281890dce37420b3c013096652b2009d35d044a146434f84a909d618f435f801327be10140b3401b803e002401c827d037e006c11b8a2880370a9c9ae82250d3e12a42598c5b295a005428c961d003509f6148828d04f322244fa426d844a0f8c0099401114902060df958f034d01a60b089f880cf05a400482930522007c3098637007208941ca849d05d1010e0b48009003e184c31b8039044a1a7c1284039803e0024021808100ce04fc09b80692b1e0d2c17e80ad0072095e41696ca8073007c004804300ce02041a582fd027e04dc034813b0e5a4e9cac784b900720f0c41487d104c6076e142818280d318dc30993450cd24e5403484b90fe1075e13682ba80cf010c0048067015a007c02180812b1e002433d863d0d82519412c801d03b6069c12b873f03ae30aa12bc67b0c7a089400941db8cf6184c12b40678102007c9d380432b1e0024638806506da01441e192e5061218dc30993452b0a19a403387210b0e076a12bc63d044a225c13c93e6848f140c76e408185ce010c00480ad0101069611286370cd2161c03d408185e20b9c0218009003e022404093952d964b944498829011a0a1c13e87d1034a0abc823830722d10206004801f1126002402182f1102e0b9c00f83e30112020415e82af04ae091c1d186cf066a05041de4335905a302a12bce4d2b3a39c2040c08905ce010c0818009003e095cac2945d104e18fc41687450786161c04040ad815a4f62178c2e70086007c34f82b70012007c1b689f50786187c178431b82c25b2a173c009003e010c173834b05fb18f433d86bf283a4c1a173c0090086007c33d863d0d825194b3d42798a1a161c07583b083af18f49c693068087002400f825f00860a44147834703ae04fc9d3827900a20a7e3e88829011a1cdc14284b90306098a142c4310d9e4b52131c263259d09e602181d7027e03ac1a380090522002431e801f0cf604ec09f8225002602920ebc04301120d1c004828f05220a2412f8103044a007c0eb816900a222240408513092620cc30e833f0b1909b6173874481031f4426382af07461cdc367818304c612cc256922509ce3cec23b8dad0576020426483c10b2d098e8358307242d085682882c9208d075e021808900120a3c1488289003e19ec31e86c10d7e1ac426383a30e6e1424989849f244a13949ae8f3b031310fc76e4185a0de0bb490d409d8ba609741b680170345010e00f8009008602749ec863f044a05a4aa44167803a520204ec00900861ac404e801f0cf6002431e80430d821d3c0b389f526261d8c0c2960082cf0a2caa8967a813b007c33d80090c7a1b0404e850901d5027600f83e30cf6002431e82250681010e00f800918e201941128043274e0db402892e507c610b421a842307b2212c09e8205013a0332021c01f001231c40328043018a0b52021c01f001231c4032804325ca0316444836c8143003c62d4043803e00246388065014217a402140a1801210d40ff815b18e20894216828d0026094c20a4065844a19ec31e8da1186217ea021c22502d20f4c981401b87a64f0437d4013a7820aea004c0130012007c00d958f008618d439f827901fe1f32021c01f0026006cac78009069602840218279096e08dc06289f91852470c8bc926324ca13f41b584b924c1010e050801f00860024009801b06964f7c38e958f00ca19ec31893e70b0e1b040c480b11cd250e4125826302cd06269d3958f031203d419a826c8143007c004801300360d2cac780a104f206240938237119d06269d380f517ee2fd43ca8bf28143007c004801300360d2c03284b70312048425c80a08313019400f80130c62184c00d958f001219ec25b80eb07a617ec1138167030a0d9a00dc01b002600241a54167924a24a43ca8926811f08dc408401b8026019400f867b102e056a009c009011e))))) (q (q (q (ReplayFast.packedGroup 6 0x510c59e839902fa0f6c71040bd80e6017ca21879116ca2db467d85b708b6146c1ef87c3292d02b6a1e809a815329943c88a62814b27643c889da813b1e2c150405f8f22017a04dcb5b0f222d7204ac2a10f162df2047ca411b1a365448f8bd480db2d1c52f89d516a22d245a7806d15c9023628a84c2810313e49e1406fac524bd2036c64706f501961fc83f7173d017e012878716f5017608781151da901460898f7e8073037422c402180ea308200fc01f1f0e044c83c401f821a0414813401b828e1462009c6130c624e8c4a340098012004c00d801f025606b200fc01b004200e4009801f266e02241a78125025e0b72010c0390026006c00493930042259405682570012006c009802126de18fc32089651cba007c9c980630e8a0aec3ac9339069a04cc0ef94890201008601c8013003e006c99b80092726018c11283470112017ca0e846f00a20174010960b096e16fcb34818f08061a8417c85490a9e10bc85981b280bb131c1d182af0e6e1b3c6eb877100b90146a0e846f27261c849ae805080bf006c04480090072004c00f93372726018c519825d0c8218fc9ec805125ca017cb34802080bf131c1d182af0e6e1b3c6eb8cfb07fa01761df830e80a30d1c9c980630e8a0aec2a2875926724ccc07d838d29120f9c542842e8073002400d801f051255ba00dc0090036004c4b280ad003e00e402f80650b1a014402e4065a6de177caba405f88a201ba028c1210a4a08947b8803d23fa01440c3805f28e1014609085251886096a01cc0090036004c03193450072259400f80ad00a2563c0d3875680a3004c00f805d003606d201cc0390012004c00d896500c6007c9b78e5d268a02b431f831b05760bdc3a28759267203da01cc013086a048c0048013003625940319345015a0c6c0048013003625940b08435026209ba00dc0090026007c00d8039051601bc031858d0e9e4cdc4fa806d18ed00e600d80090026018c02880652c1600e42c6874f00db4ebc036403980a20024009806300ca582c01c82f7271d01b6519856c80cb004c0288123003e4e9c01c826680a3004c00f805d007300e400980b100120a3400d8a8b0026049c0918435014900e6040801b0012004c031801f00721634036874f097e24ec04740398102007c0048013266e0a3400d8063085a0144054806525ca16c425f84b30b62097c0448039063a499492792610e6e060a040c01b0012004c03180810b1a1d3c046808fa7b258942b5408d8012007c009867b0c7a24ec18886c0810300240098063086a04c40ff93e127e612f405e810080cb10142b593d880a319ec31e86bf080a28ca021c84d062900e61238f40803700240098043051601bc00d80630526065c15d8225003e0194a7080a90de201448fe803d016231dc7b883cd291a00e42c393b280a300240218051003d01be216840d086a03cc4fa401b803e00240218013266e006a021c013011a4e3ca89800904a60a9c00f804301020f8c0318225011e4f7c2a382d505d24cdc4fa8f312a9e12dc22a82f918e612e404a83970b5e01bc6c5409587c642cc2df8489019219fc271408f802602349c780430012007c1bf808f29c21d3c204867b043a364c20f408f802602349c7951300120a9c00f80430102151c174933713ea03cc25b9473072e115451c8d8b03962b12046c0090026018c1468197003e010c0409551042e004c004801f03f20e5c1748a3f29c224ec11b408180c610b421a857b01e6079c4fa828d032e083a021c01f0026010c99b830513e9010e004828d00861c743a2857d0012007caa894e10cf618f4034d3f30d81010e004828d0086007c23780a9010201a41298cfb1a321cd41af40698de20a3403482ba8103007c004828d0576010caa88013010218fc129841303ce07ac0a784a903ad0206004828d003e11bc05486f100d31c1c112930280cf00945ad40438026002400f842d086a03cc021805da66e27d2021c013003e002402194e1283a28ca021c43502620a3441982bb0e161e6c3ac935d085a079c0798063044a11bc021863f0e8a4ce49f9810080870be49e0867f07e2138cacd40398de21c1c981401b82420a2c4fa40138012006c009828f00720d32009c0090036017401c801f0026010ca3293450c7a02b4054832103b206ba021c0130012007c02180670b1a1d3c9ec96250c7e0272033c04300360024145829300ce4f643bf863f2d59019e00d800900860a2c009801f25ca0db434093a702b5010e00d800905160a4c0098039003e19ec31e84430d7e507446d806d0ba601449d380430112319c0cf905723d61cdc06b82ab1795014614582788027002400d805d0072007c009946527564d142f6826c8027002400d801f0072019400980c500a1004e004801b00ba0a4c0cb828b0072004c1b483cd2a260972009c01b00120a4c00f803900ca02a4033816907c60a2c11289f505621a0400994012b4d019e01c8a2880cb0174149819705760a2c112867b0c7a110c9e09513002a026a00dc03900ca0d3400f803900360194004824300ce01a40468081260e5b2ca0e873e80d30d340df406780da0ebca0e895480cb006c01c8009044a007c12f806500d20a440338169096e023c9ec863f2a91023e9d3829f25c9019e033834e80d3007c032801b00720234034848d00d9023600f93a70036) (ReplayFast.packedGroup 6 0xb84163900311123f3a0c7c0c9031e34f20bbc0c91a7a05dc5da818faa6a031a0bbc0c7019234f410581b1019234f421c8d3701120f6468580c916620f3c3498177155d03ae00a80c91a7a25ec598802517223462064c0c71a1602242e280a91661031e68c80bf804a2cc2048cb11004a3262042d56f0689008e0758177043a0814048857f047a02fc1a38023010a0952011c089007e087406385c503362cc40118b2316222c94577818f20aa0aac064419b811217140cd80a90725066e04490cb21ca0b1c87540c7844a240449089631292259c1e782ab018d02460758177043a08140908901012204845778089164a2c44155821d13262c8c0118ae107f62404598803f0b8a032412a945d0359032604491bd2376105411d8fc322ae076c17086f701925384ae583e5237d063e4c98b1081d75a94044803f11121d9205fc20501450246102834707ea024405f80eb0a5a09742ef880c82ef1be40c78177165d063e37c8d17004a2cba0bbc089007e00241e78d0882c30b7c8b740bf802a005c05f40eb854a59fc14e409d8852061a013c0150ed20f8c2c196ec804717140d0818f27fe2cd200ac09d0be617dc2fc85ed0bca008c00a95a31381008e0118015802a15e44cd8026804702742f985f70bf217b42f295a304c6066c4de401581d60054011890f004a269c0909593137a31bc0b040eb804e00542f985f70bf2008c2f685e52b4609cc28380d301d617420b0c0d304e503ae09e812301d502760b0809d05090586137809d813a009c28788c6813b05840bb890f0be617dc2fc85ed0bca568c0b08177121e242404e9331041a079448d4177804a25b20b0c43d0bce564c0b096f704f9027604e9331050a027499885f30bee17e42f685e502ee027499881ca813b099c4d981fd03f60274095875484cf099c1048285887a179c13ec9770242240a133c21304ce09ce013843d08825d22137c5f30bee17e42f685e5039605de0128176839717dc0e5426da5564644163920884cf005401180d284c717cc2fb85f90bda179419e425b896e172a12bc257173a32f41f68cb484af095c1f48d6284af2f341f58bc484a35d3c090424992d600944804247819e4d62121d3650ed108de1299602845708ac7bd82e5209908ae17082df1f09087e10f82e105be3e9210fcf9305ca437a10ed41d0b8a3184b498121032d07e61608f8b0a4e3f520fac2d9059a427c29391ee83d743f483f81991e05079e0f382d305c244620f3d0cf05b6437a0efc00b1da5074e0e9958d055107760e9932d0551061ebbc8a0305b9008601089fa830b061c0c28b3683b72c8c1cf8b3283b306f4a63952283af08ac4c341cb8bca17b42fc85f30e91065e0cb8b348383493c39b9264836750f4335416982d206ca0dac6dd24c9069632d968282d306944ef83fd02d106ce51889ed07f628720d8c007085d06be0038434835b0ea40d841a587fe05a204fc09f1af635fc6be41a1ab5a059a0cbcb2f031f1e245984187830a2c4c1fb8b3e830b06141f783fd1689061658a83f31641060e27284e708ca4ec20bfcb3102d754e45994169941e10044f1416782ce2df40e08b7482cf059c5bb878316e5059e3c785ce82c3364c638415b8c9a30346a1864b1a4d049e25d93a70979048609081271a1a1e3c68541278242049c066815b1a164f7c1ec871d0e9e51b42b281612b4a31fc4b3896919e2325c0bf870703ba230468241618aca33c464b8aa3160e546427d8bff2b4e340a0adc121175604ae0ad812b02bb0094680415b8b8a04ac1eb965f001105263248d6b1b1504862e28120817f003400c80be825756b4093c5c502ea048604480a9807e02a208cc7891a3903de2e2800881c30a3407040f38166087a037c39b00dd03c601283dc81b717fc29b407f81e201fa06bc28b0ddd03263a8821c818b001c9a840bf930605aa05ec273078d00be139802e815b51840d181d281530f3c00440a58182222415b82b52b1a02fc26085e1001e3c5422b409d921a00944d1406587c2019204dc31f065a2fca04acc4d0341023e2ef940480bf003402094810549001e003899707ad001e003942704160f5a003c05f0b06504c00383d680db0c9c3568ed680bf015ca1e85bd00be0d4c283849f13361744a048cdb0a8a15242a5932f03ce07849ee949102b9017ea1e805f004a01b448e820d09da504c2a5808f139a2b145638abf158229b404d845b037a1d3caf4408f80be0094036820d291e00e4a1e8165011e017c012806d041a523c01c94130ac650f41e483b9012a592c48c83d90d461a4c4f38bd1179e01cc06d835680db017c012806d1549026e0128783159101b602f80251446017c03680251a3501b602f802500da510c04d83b91a2613fc012811910a61ea43df95210ae632aa04dc05f004a50f4688406d80be01b404ac0250f063472036c3b900bf50f402f8b49168e297c4ea8b51169e01b4279811900e61e0c4298b530f52510ca4b8b3880bf02a402f943d014a2474276820d012a2d741508b6715d601cc19d878b0e8e05245be4095874e02543c886b516c902563c88b5a80bf02a4052809d281213b4a1e809b00be0a845b3833b012a510c59e8b1f073205f44fe405fa87a502404d84ed074e017ca21879116ca33ec0be832313fa0c2a04ec0a9014a0f2405680bd05422d0c19d809d16fa)) (q (ReplayFast.packedGroup 6 0x485a19bc3ad05823f52115cfd904564032184cfd7202a3f1c1bc8ffa85970b2c808901b076e0c2219ac30f1fa60b1c7da432d96660f3c6864327a4320ddc93142af81be3de20bbc177055d0c8e7ee86cf1fb106464fa80892ac6013c0258191019905de0bb82cd058e3efa190c3190dce4592143cc5b050d0b7616e9138863f38dc70f82e11c5905ee0bd8ffe863746a480c82df25850c5636e86d105790c4623b847320410c2698c8d5f1a9e2af2183d12921fa0b347cd4305801657d217ec0c101420a8217cce331c22149c71d4271a20a44dc16390da80d7154c2a7852300d503de07b827085ef20bc17b82cf05c245b217bd233058e46b2178cf17059e3c8a174d025059a48ca10ac21504a90b9e1638e1e85bb5dc48838fa3058e563c86e4285850a3f641729236850b0b3c1669028823f0e8c08f82cd05090b568b38fcf05be481a165d2b5059a401215fd23b25ba0b1c8d942bda0564b7416f91b2856b16f428e816284ab3df47bd82c71f0106ee04481bb0e6e0e8a0ddc08904aa06ea142c2c71f75095604482df059a56fa0e1c0070385072e0e58838838b3bf42e541c18382071416c82cd04aa1cdc8f441c18382046c161870f243507160e28fe305823f3a0e2c1c50e6e08ae1608fec838b1cdc7ec41bb8e6e3eec1638fd882f73f3c1638fb082c70304b52939b056905860e88b26823f05847ec40fb8456201207bc0f7059e0b1c8d440f7a2d60b8491340c3810237b45d583fb19e1028605081a281230b7c82281051e31021604289f48103020450682bd19420744ba98c98810302241b082bf01022e64048884b040610ba040c0bf0666074464c82bf01ee030ca1e899719362a4c27f807302f6047c04087bb193a500c4cd8a810af206ea07bcc9702060d8407d834d050a03dc62e970127c20a2421980cb162103de14280f71942024405f8333039a0d843038b110196265ca1e8a93193613fc039900b038a12cc0b195d7037503ee07b8ca1039a0d840b989f518b60104006800f01f60a161e78b1081f7040c25f81bf0a0e03ea07bc28519320f2c1b080f6857f0af465041cd86c2073215ec091050b325c04485c501522c420e8c02503a22cbc142874f018e0d8401280bf0f222ccc06294e10b061d9433d832903c90a160128b3504531e2c05f403380660a120ebc2290dea075a0afc52302bd0aee27780be83ef07ec3b240df83ee29344f580df14350ac6a1e94b68557011c02084be848336340128b5c821329bc54b8a6880d701ac014405d80ba390c72a82db1c95017602e82d305c23a6a02ecebf05ae3a32028c051048201740848eea84af0aac93f405184ae0142154c2b105760aa478c42bb85ae0b6c78d42b19e963c8c1698f6085570b848be42a985c23d0202ec05d1e1e090202ecf0f00b90a7e0ae83cf07962c9a040c0810f6e4d1c42b88ae8213043c0848eda84af043414f40519f06045c028406580ca095a096c12d017d0a4e0ce802505250a9e044958d00150a869f084c082bb0574592429f9e1e3e0c0828fea83ff1864b80933f02e507d60ff81f524e20b0491341f585b607d20ffd2c3242a0b1492f41d18f2a02fa095d751017e07fc14f812b03a10a7e0ff80bf2ebe345a0e8c1d10e9507fe14f81ff01450a7e1a3805685270a4c5b184f116b10a4e27d84f516a90a1e9f084ba850b180c23a80bc84fb001c0134273a812001c38597210bcd09be026826f05820afc725426f9d1a0b1c7214267819628b4131ca2b04bb1e0c05f41f983f20b641608ed884ab3fb416691f283f33b6c1668f2a82cf022404fc009013e0f3c0b341f5859e47b202bc057102d06460c881f521720e1c16190a30a4e485a0fac1f503f2238201fc03f0ed1079e969919d05ae498a03dc1e72276435416b9110802b005403d4249802a5002122c0150df508ee00a88c0844b0054bac4221802a108a10fc0151151087600a94da841b0054a574205802a19820fec0152a1907ee00a8c7283cb00549e041db802a50620ecc0152605075e00a85fa8053005401441b78a8a154c0db41d38c3e23c20e5c1cb235e0b1c91b41cb85c20b3c8b741558f82055417082e51f7106f6260813f0975063609b818c836306c48cf859124c906c60d882d305c24a020d8d1af05b645fa0d6c1d301110686362860680cb0194b228bd6833b36146c48d9109e2367a0cdce9727da38620c7c2892ae105de8b982df1fb905568d682df204903b610f815481d70a4401640d9800e1d8a064c00b2295031e1248057017e0224113894912ce0c7c15580c723d60f3c48040c78192261ca0e89631292031c01188e30112089c1128347124209141ce8fc28193031c3b580bf03ae1e0c10593311301031e4a4896701120aac4688089044e24048c383cf01963f4205fc0c701b22abc05f8bb5019234f400380890406523c6858b3102de08841e7908681b302fc5da80c9283634f205fc0c7019234f405f943d1a4902fe05f80c91a7a2cc4a0484ed0af202240de80eb155e05dc51480cb00e60dd406c80ed070502fe598808901d62abc0bb8a29019602fc6a28d37044216cc0ec8401194505de06497531a7903ae06489971a7902fe0648d3d017e34644cb8177145202fc68c80891662032c0648d3d283a1d3c0c78bb501d6350c00385bd155e57840ce80cd0af208f482f8fb11ffe) (q (ReplayFast.packedGroup 6 0x224003858319ce02ac42080bb0cb61b0c0ab838b01fa222406181e681fb020407e818f01f62ebc0b4415781ba031c37a81d703b21d4c25081c30d1902ee0489753069902ae063874507a61c7c0ab4091800e02ac13c80ab017e50f40488089000e096c25b8583282a4e9c19040ab800e06b2048c0070ed208240b780cd01ba046cba98089000e50f405f81b3096612dc4fa81a3017602ac1028333037e024447041b3817e50f410497530112001c46381d313ea0c841e881b30cca18dc14e41d3a74e020c0d140dd800e074c35080dc824f030409340dd800e318c06e4205805628b206ec5e10236022411785df0456081435e80bf000e0372117c5df045d08ae2ef8089000e189c11597530112001c024932d096a0bdc0e586e7017d08be04480070457126c00386070236022405f93b10d9e1b6c15e40dda6c203740e540e78af2001c2de874f14b608f482f834f13e9039615982e905ca0b3c7eb400581ca001407341b584561b940da422ba5a21b7c9314227a4ce4b5c36992dc843708ac1c483ba8433086410d82d9059a43e210dd76922210866bb38f98842f17343cd420f9e660b4477041ef801607ba105c51d2cdd01ae295863100d61af20c5c18b05ae0b6c8d1418ba5ba0b4c8d9415d86c24d940b94119817e106c08c8b4d004a046403680251a2d01b60fe8583004a01b4a0d86f9031634745d680251336344c268815c83e7031c13e406d83fa07cc012818b287a160c6888aa51336344c0368c9883e75c4c0fe419391561212039c57500e6064c0f94205a87a0e94283940929e107f65c98d470f16346a0f3c2df061d0726111822705d506de0f3825705b60b4c8d6415783f607643b2407586760cda038c04102ad00860108075149201c4566419b857e066c16782e122e501de41a82f105c20b1c79c4075804201d403b89ca8337218415f418f8636063c17282e11f69063e3fe919882f705ec263418b8056290a0b8c02b148600944ee4167800e059c25b8ffc81bb1b6c06e41678236174409d834e823754d40448015000e059c2a587230e4e05c4045825b287a266cb1088890236088c0ec40f78112001c07b8429282505c60b3854b099d059ea9a8089002a001c7fe93dd27b22224a1e975308f2059c21485d10a0e12dc2268171055e062c7d141098212272a0b8c171011221240c5c737060d05c604480df20720b348194167802a001c7fe943d08f25d4c9ec8089111250744cb874f2a6a17040b380ad00ae017c1f840ad815a05b6137826a82cf022400b80ab29020a9402b826f016e27d206ec6cf057d0056045874f018e160c38e87450432537c9e3867b0029028e9308f4124ca440c8e1408b800e3ff2035c6870cf60baa026c05b005100ae01580bf0f16288a015c9d3017e1e0c515804d2dee09cc512802b1442272c04483cf03162782026c0bf0f12289a015c02b132e289a015c789017d006e10580088017147400580cd18ba00ac023806b0276006c0038449042d006e00d85a3009a05c4b75404d805601ac09d80892b5e011c78280a301160b3c996804c811700ac78295af0036002c28e808b0f363b2c75b8ed11bce387423a81991595028e005851d01161e6c75c8de311423af423a8aca80d7006c28e808b0f36168425d81b700561474291813f2c8e00ac04480470036002c0db851d03924cb4182402b8a3a022c3cd821b0037006c2a2834f280e1514117401b803616342a885450409006e005851d044615442a2824f04961d1406e84590a722daa005c00b005655bcaa8861f26b6028c21585510a8a5c043af8743000e1474045879b04461684290858d049e07f400d84bc801700ac299819b00d6011cac795af096e002c1a3852f0a8a15443a2825b2b1e097cb75851d01161e6c2d0854f09ca059c36195ad041e38cc7088dd91c56380c71a81990212324a0b3c54504b6168c2a88166801701ac015861f031e02242d285510aa6125c3ff839106b205b4005970d0816253c717416d805614cc0cd96eb02d902860a3834e80d700ac050819b0056022430f851d01161e6c29085510a8a01340358711040b5c043a2406b8b560b346ff806b1bd1059e3bc8166833722fc015c5d5005501ae2938e008057168428e808b0f361304015806a82e34f4c3b3406b80d60134023851d01161e6c0b893cf0c0105c6044819b059e05c2035c0470446203c05a93612bb61784ae2806a8337001c62e82a72dd610ac0b64171ab5e1474045879b0aa2154c75685ab1d723a9c75e86232c26063cb758de311420e4472f847506e22ad2045d3e10115025e146958a8117088c28e85230a9e151416a85130a22022410280472aa24d949b8933f0c3212540458c5d012e00a40b880b5009a066c06682170015066e30082c50335081611185a10a42153c2a284c118b655bc02084950d3e081216ac54f0a8a1244abb848e83930334561802514c1028e28e8239009e012c0e480cd05f2147429085510a8a1c443a282970145072602580471bd638441eb8e2d03920582005c2d52aa2002a16ac3d705aa0b9c9d3804c85cf0b9c71642d5863e002e1d0800b1c6d046e08f80fd05aa085406f811b0e6e129a16ac0fd02f61cdc06f8255059a0cfa0bdc17b059a0b5216fc33d22d60b7c19a433f85be410a0bac1751a110cf618782cd06690cee1d682c305b2) (ReplayFast.packedGroup 6 0x59b4525405986c2020401e801b24ce41c48d0809123c2016413085710fe61f9c050823301dd02861b0801b002e0772048c3610102006c351853b0077089c05f401b86c21a8c0488f6100fe020401e9071002e03fc00d825f051e0a6c969970f23c2081c33b932d2439006e1b080911ec2020483891a100fe12d407f92cd04be0a3c01d8611003502461b0808120e2468400b803100fe0d2412f80a1012212d496b92cd08a621143f696d681430d8483886a3002e4b4cb36810d099228ec01289d681230d8412f8291096a47840dc92cc810b01fc1a8408186c22e3c01ac01700fe0d3a016c07f002e0d2200dc94d23c1005e1b080d920e2005c016900f0036468401a92d70c0a02040428f610142051c96984772d6e1ec443a809125ba5c3c915409186c2006c0168c4d0c0d02061b0803525ae006c8d0801704fe030a01ac361003646840538f61006a09ec959403586c2024400b80d9005a006c0538f610c2e4b342fe900f234200d4838808101bb11ccb6296b6814f024430b818d002d02461b0802d0036181c00b8ebf1d8203ac8f080dd04be029c96e83250c62068499584a501221992053c36101b241c4016900f014e005c08180e081bb0d8400b80c306c203648388ec11d7e005c07591e100364684016900f014e040c13280dd25ba0386017808081bb0d8400d802d0c0e0c949bc8091802a002200dc0910c32006a048c36125ae006c1b080d920e202147b08091005a403c31292cd08ea5adc3d6883f2ef9006e1b0801b01b900be02c830d01c5006e1b08017005e0a24050801b069500be1b0801701020d848f080851ec2005c06c802d09da052c00d907102060d2c14b92d7005e0bfc18686ff243902161b08085002d02461b080170122030e0428f6081230d8404892d7018623ac8f040c38c32088c073409186c206aa040c83d25a500b61b08731002f0d8400b825f005a02448f0402d86c200b406c907124ce020496e82fb00fe0c2a016c361002e499c04092dd0db2089c969828d0185005e1b080d920e2499c04092dd05f6005c96b822701da2fda00bc36124ce03dc1b08ebf1d8218dc12c802d01c2005c2f082b905d503de8f0809104d24aca048c36124ce020496e86d706c20364838808125ba48043fa880724ce0bec081834306c20242076c2832565039e31b80f281030d840e4808123c218f407380ed0c3203ce1b080fd001103b61b080e70102478493380d925ae028435780ed029a05cca3c850f001103b61b0807f01b241c49da813d243a4b4c17686eb0615039e1b0873305d5037640690be81030d8493380d920e20bcc04040d986c203641b080dd24ce4b4c37680be81bb0d8443540d9826244ea066c2812565030e2aa8b8e81770d84a04800881430d8489d4091a4ce10849594085828244ea03fc361003a0022022c3611ffa2224073402386c24f4c13c875927a6008ca53802986c202d40598e4104de3bc2011c75927a64e9c1b080cf096e12e4720826f06323bc40ac88ab00461be4022889b025a04a4014821f00fe067203dc21300f5000631680010ca101ee1b0831280ef0d84076407386c201ea028c361001101361b081ff0c0d00fe1b0976c804f0d843b44021894206f200fc03d01620132003c00703862224003c01f118e001c01084b704860baa010c8c7003e007404c401f803e007499880a1118d007e00383d3018e160c0428173034a076200ec01d266202fc08d816b003a009c010801f062e174428384ed291e265c0b785cd019a046cba9808904ce00fc47c8ab0807f046cba9820504ba2acc6948d332a5201ca013c089007e0074a4780dd018e1c442f580fc804312dc2e8401f835e00760288007004e082400f85790b9612cc29a8c2f0042047400e40518406082400f85790b96009c25985351bba046cba9899b185e03e40108089023a001c21481a30d86079c0bb877100a21adc12a4051803e15e4013899b0236001c0108089023a08242e584b30a6a30bc0d186c302ee0aec139975304cd009e00f8021023a001c15a86068043007c104975306aa064a00fc021003e037499f82fc803f0374044802126be4d6c99f93e1041205bc066811b2ea6001c46f801f0eb20644ad0817f04ce0e1c1e783d4803f0374044802126be4cfc00393e111be1a7ca1e811b017e4d6c020800f001a0824101975301b2009c2e48583097a1c449a09415093e17ac07c86bd00a210a4144846300ee024406581850576007c7b4409186460c2436a82ca80ef046cba9820480a3046cba98089000e0704028826314b1009e06c80dd00424d7c99f800727c2237c34f935b0022003c10180c70b7a172c254802704163f82013c1a503c900860488021000e10a410180dd018e1da406c940f004e07eca1e8077111202240f380bb0cd6056c08f40bb81861cacb314077800e00843b480c70122009c044820902de503c08d80bf08520334101975306aa096c25c93a7055a118c061826d120a0cb43c195fc8043080cba980bb00421d6425b84b101e60712010c0910176022408d9753287a53c410483d101ba031c003876501fa1bcc3a9954d26c21c442e480f700ee0ca40d280210ee2066a05dd43d017503f600381f68177037400380bb2a8a1c44a0a811b017e02240038c31056e0d4c0bd81770376304205dc0910852080c06e811b2ea6)))) (q (q (ReplayFast.packedGroup 6 0x561c686401980122c9401a82511a1100261b0800901120f3c00c8196806b0d8401a40298d3e0adc00b401986c2002404483cf0032015c01480bf165e1e3c5994029812a005a00cc361001202241e78019010e065a00cc0310d3e0adc1b08031001202241e78019032e14f4014403186c21da40448ffd006100a61b0800901120f3c00b869f0d42088c00c83d3048a0924ad38029006202fc59783f1165210a41a38407047613ecaef8ae10a02146481e402986c2088c350869f01120f4c1228249043a1d6401883f100be1de200cc01706c202240148087080e1d3c1f8800f0022071c3b2836101120fc402080570472012c007800d27c200a40438407283a1d3c2e080c70d3e1d8c0ed820b0ef20e3461c94810d82040404793c703d24edc152834708520a5c1448295003200ec08481eb00b639fc846405b8e6e3c1c896815321d100ee35290368033037c81f8ee71e7640f200bc019007602fc00b811880b3161c32c8460809f0d8489b403b803a00640448197015205d201ac0890ed200c600e8c61032e1c2c054802f82423422014c361013d00661b080890b821d3c0178ffd010e101c00c802902da27d2014c36100321d3c0178ffd0d3e031c7fb81db0ef21d8c04384070b820224014826b0a8a082c12580aa80530d8404e401986c200bc04380190112046c21483470e9e3ff434f80c71fee076c3bc80bf030e12dc09282710dce0b7400983d307c900661b0874f005e3ff434f80c71fee076c3bc8763010e101ca0e85c1011227d4014826f096e3bc40e3801929020d8406380bf064218c40f28151146d00be1b08089005e27d417584b7006200d40168361000e58d4037819e806b0d8401a802f05d627d425b8089123a01ea018c035005e00c41b089f501120bac3a780290b8202b2018c361005e0bac35089f5096e1d3c044803b000e0314a13940929160a7c09187110a9200c201dc089005b0d84016403586c20224017826f05d617043a789f51de20a7c34f80c70d42076c25b80350ba2014201ac1e327b900be1b0802f005a0222017c361005e02240038167069e1be4037817a805f0d841a78089005e522c016402f86c202241a7802f10d2181a017c3610a9202241a780c7005e076414f80350066059c00440358e9e04bc018c3610e524ebc3bd8b0500124cbc049402f8a9a00c4017808906960d3c3a785c10bd6073c129823708120ab40af803302820844151943d08f100ce1b0818680630d84044834b069e1d3c0638ffd044a1a7c3b1873b03ca094c15181370282061a017c36101120d2c1a794dd005b0a7c004401f81e2019200dc1fd017d005e036816080070d841b3400180a2000400b807f000600540b8400386c2005c03f800110223ff40fe400186c200241b0803524ce000c7b08111201e005c085907100024b74a7e800586c2011c72982ea8007000c2838361000a006c0d4907080370d840028003006a499c00092dd1d7e12d425592cd017e0ccc19c86e925ae14ac29d806b23420bac8f0823306061f9496187f506b64aca002c361000600d4933800125ba403c0b9810708fa41c2001c36100a200d493392d3022a403c0879071022e3d8489d8c770a7e00f400b81e103e20ac2000c017000a000c000801f003500060018005002e000400fc289010900061b0926700020bec177803320e100061b0800125a6499c36c801e80070d8400092d323c2000c93386d900360bd400fc0171431006e1b0926700024b4c0028017022a043c155900f29fa41c2001c017010a0d84016801f1ec20004969801b000a0a5c96b92f708ee00c48388207005e175c00180bc80630d8400092d3003e3d84002829725ae11dc0168031201e07b4019d5db243900c61b08005005a007c7b0800125a60a5c97b92d700664b34027852e805b0d8400f8f6100024b4c0028113021a403c8aa9070803f001400b802c80030d840008f61006a499c00f8111201e042c8388005008e005ca7e401f86c201fc01a92670036005c959860f06c201fc0008f61006a499c00d80050d46007c018828d23c21b5c1ae403186c2005c1138a3e803f0d8495980350842499a000c07f06c2001401a86a300020a6401d400186c2007c8f0805900b600d49338031243a0bbc0b980050082006c3518531027211ac24192d7044e4b343018000803f0d840028223006a00c40b98059003e010400b8ebf1d820a2c06b95e70b12060202cc361006a00c40028059086e478202cc36120e2499c00d80050c5e5abc3fd957710ea4b5c95983b502ba4b7a018c361000a010401a92672aee4b5c018828b2566478402c95db20e101661b0800507561fec43a83b5279e4b7a018c361006a005c1989266805b0a54042401b8036097c016401b86c2499c12f801b1ec24acc141826925ae4db48f0401b86c20334933400586c2001401a9266800b0d8400283172bb60baa002c3612342020400d926705d601647b0803104ee02841b0926720e202d4048836125a61324085805305f61a8c00b80790f561ecc00281d5142a030423340a186c241c400d926700b23d8408591a104ee00c402980810142065403c87ad0fce12d49668611046902861b090710036499c02c8f610216020417580b5002e272c048d2b306c2005c0cc94a7217d01661b0801b24ce41c4351801700b24b4c08784c90db2) (q (ReplayFast.packedGroup 6 0x436d80be801b000c0068164805f0434089805a801b003400180bf005e012409f813b00a2049c01b8617008312bc20e4037800205049da816d0dba05ba017d3e1017e003400080c7189a1b240174033828e01da017c0e105c60362007c0330259003625980bb0c3a00343cd8457001e008e0d18016801b018c002c1650007003400184b900a20014001818f00190016001800d096e0034001958f0086001432e865b003311e400d40058086000c2e585810b065882001c023000a00340018019012e01ec0208066800b001425a800c804700340018019012e00140178015096a011200cc00d0006011c01783a129fa003400284b5005e005400180f5224e003402280a28007001401780150002003402e813102e202b4001831d06660cac16b810b00e6017c729817f0ce2006408d8055093205e426289450ee204a200cc6751eca07843449666800702b400693b501ce001401784b501fa025405a8001294e02ac001807b02c2057c01b80da80070064002800d005e000c31b8171015a02d4a538001012a12d407e81812cb21fb4422844b02b21854079400380060a740114041800a14440284005805e005400680e9008253f400288831c2d01862ce828680830034017801501d202c40338041151605a2020c02f0082005400680e90162045c545817080830054074800d00820124a7e402f8002003400e80bf005e062c89393b5015900ee05f808b000e0662006c00d003a00ec0a88001001a0534729802f017d00ee0328061001a053c01d806b011e0804028408f82421e6c0f49409011d00ee0068061007601be0318066807705ec020806f08e6021c161803a80df041c16180fe80d7018c0064065803a0032031c51700a101860069337029a007628a8050801b00540ad8093266e00540ad806500d6024c03784a900a216f42888507024206242e480a90c3e007405c81e101f21a9c030800d00c608fc15287392c2d02a602880c503e6006a04ed32501dd024e00a815100ca01ac02885bd02c501ae0548111021d01960358087065e0ccc0658148808b040c0218045096e00040b882c5074200ea022c1030086014402280b1096e50f4000806705ae2a2c0cf404580a2042c080806508ea011203dc06b033a0272037c07b017a024c089806e817b045c088809080f701ac03f8115010d00d603d80e300fe16ec01a402f805e1b9436580e6805f024c36680ec80330064017806b04f60252017c28104ea030a00cc019017a09dc017419f82e2058423a80cc833b11d407e40438926010c033419ba90a19b43354127a69a085a015c47500cd00964448120802b049c012802d017e00ac4ee80150f2201b200fc04301ca0a142388477041e3db2004c009003d066600481fc8133002404c419780120d220bec00906950596004834e829300245a741278012288a091c0090821047e004891c814b169c21d406d83a2002468d4045a87a019a00dc009003500e6016800900ce0054a2180c528361bf40e88045007201b46a98ac716a205f463a816510ce1ea45409751144501b6ba88009002a022c23c874f0b820224052834f002e55440bb404580120112033c06d00ce00240918241023e01b40128b5f002a00b2091c79100d9047e114806c81371454093406d80123442011c0090046300402840238012008c0cb876b00da22f2011d43d0012065c0128c1b001200543358197004a30640a488bd001200943a780c501160224091809b0696008c08f88892ae2005a0cbc00915e2065c57b801504522be20cbc00915e21e4445e4041812601ac23980fc807b00f40208138832b04e49b080ac83274c9421d4033828e00ca0c8c009052602fa047c00904220622034d3d9011e4f84034402d81120024016418fa74e005a00ec7590b59002600e800880870d84021418b86c206d20c4c3610431061e1b08214830b0d8410d418186c2072202ec36100b905fe1b0818a81cb0d84072417b86c20c9a051c361014501d61b0807482ef0d840e040fb86c203ea0bac361062903a61b080e882e70d840c4417186c20aa20b7c361039505b61b082f682d70d841f8416986c206da0b3c36103e905861b081b082ab0d840aa415f86c2069a0adc361037d05661b090b882af0d8424d415386c23ff20a8c36102e503d61b080f482970d84bbc414186c25c3a09cc361171d04c61b08e56825b0d84912412986c231a2091c3611fed04861b089f4823f0d84a31411d86c23f1208dc36122b904661b08df8821f0d846fb410986c21d8a083c361201104061b0906a81ff0d8490b40fd86c2498207bc36123b503c61b092c881df0d843b340ed86c24b52073c36124d1038e1b08f6281c30d8480840df86c244f206cc3612345035e1b08fb2819b0d848cd40c786c2181a061c3611e3502f61b0918e815b0d8417540ab86c242a2054c3611d19029e1b08eba81430d84968409f86c23d7a04ec36124c902561b0917881270d84931409186c2402a043c3611db902161b08f9c81030d848ce407f86c23d7203dc3611e4901e61b08f0880df0d847f2406b86c23d02032c36120dd017e1b0904680b70d847c0405786c23f42025c361240d00ee1b08f2e806b0d84776403186c240e2017c361249d00661b08f54801300245928019044600c401a83610d4208840174019801200a400c8035817e) (ReplayFast.packedGroup 5 0x562c0264005806613b400882470046001404e86c5003e00340ab8175017d003603384ed027604dc09280d1000259b400681910c42010200fc4ed002200149f084c300424d82002c02309da00440198067002e001414a801f02764f840ef401f802e019c9f0801e800b005c3459371031a0012011c4ed0022091c0c98017052e56bc4154011805a00443a784ed0b96509c2a4812f265e010a008c03309da008c2d4802d284e5d44a04813b29d6020c00881c6804713b4011849f038a00b2011c03302121a7c27681910b7a231c2e581c5006e50242a584a3008601a401140438066064427688c7003500de1188ef0806b08343a78059003500ce01684ed287d00c60cb8295052e124a017c145052a065a015c13b0191007680f8ee32046124c015401399a24b9a006c00d08ee11c478f82e11ed9003600682e1235646c4790848b209500367bb847325d10016249801f00cd000e93b847524f900060018005001a0004ad780128003001400093b5002d00060018005001a0004009c0990085000600181650006001409d8125027e005c009825f05224e9c000801d006a038c365807e803b005c0018005027e04ec00993610cde4e9c000829104be0494006801d005e03c408080f70d96081a017c0010276049409f804f091600c200ec003000a04ec06f401383360142002c013006e00bc00e800500be041400a80030092004c01b802f003a001402f8105002a0034066808108e601ba002c033000a003404d80508067004c1648037006609ec0254033802600dc017801d030e041400a82c9001a03fc3088c7b000603740968147029500be0178003266e004c00e8165025e052a009c00d0006004c02d803327260112019c0030026016c0068033008b010c0998164806700dc00e80d7023a099402a802f0006004c02d933700ae0034083861118f600cc070862f06020934b5987f28067059431893f3128d004e001801302060592009c003002a018c01b801d001a041c0178c7b0006010c048847300ce184c02980d5021e04640be80eb04be198c08e807d00261eac70680e0805f00dc006801d18f6000c00080450066010c0aa846908e6211c3d8806500d600bc07d805300ba01f2035d39302fa059408e825f0206015403e4065800211a442387b108e60b8c089806501f64e4c0be811b04be1a12032c60900ba0372019c01d000600cc0b24063828e021202ec25f02f9011608382e3019900760068003000a007402e4037800a00dc0b9800d0006011402ed701008500de44480368093051ca138050808b051c03c40378006021c00082e3018600340288037052e02340cb4037813e))) (q (ReplayFast.packedGroup 4 0x29400282a102710026002800b015a0574002800b015a03bc3a7812b0011002e06781928013048c0048166800b073400b8011000a0084005800f014e000409b802a801700140e68015001a008401180110016019c767802b026e4f84009400f800a073400a800d0042008c00782cf017e1b1c91a81530d8500ae00a8021002207bc9f0954c804748c497582cf0141008604c8011802a073400280e50016003c01d80210a31003600a81cd0c8a0044063829700190046ad7801680170734011819700160a5c00b400b8022008c0cb8015039a0014072816d006201c48c380d300160a543128061095e02dc0598034804700540e68005004600ac0724023802a073409f8021828e00fa00ac015287a00b200ac165002a007ea13802c802b073400b853302ca051c09d8015052e1a2c057956c802b019c00293e100290046288802c801f05942848165001e004400f933728bd007e060818309ce1ae415b40118182049409f8444801f0594007813f093e03441438016801f05940be800500220a5c007401182ca0044287802c8023059405f817d000a04b414a801108be54bc01640118022019c323806d118e00b200ac001002200741668f348023028481182cd2461003600280e5018e00bc0068285000100160198067000a005427f80be801b) (q (ReplayFast.packedGroup 3 0xe8417e8001805a001c0028009005a00040fc8151287a019c00584b300ea11d400c8184801700b4a1e8003003600e408f4009808e05aa001c003005a145c00380188007002400684b9003e003409a8001027a0024002849300ce000c160800b274e3cd423884771e65002e000800500060b042498067274e48c491784731e6d000e24980670016003c0018f46801f11c423b8f448017124c0058066801b00240028025005a145c007802d017e14540338005118e5024036879b0c8e0032007c02d0012001400f8143118e01b44448176801b000400682d9001749f40058f48801b00741888ee4801711cc93c40098012) (ReplayFast.packedGroup 1 0x448001000a000c01e843b004e1d4c9e781948007000411680288003000c000958d002d000e0028001004a04e2000c0030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35326 : (runProg 6 (evenMask 217) (s35326,get4 s35326 0) p35326).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4097 := (m.poolC true [11, 41] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  intro h16 h26 h64 h78 h86 h87 h90 h92 h93 h102 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u102 Z2363 102) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s35326 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3531,(R Z6993 u92 92),(R u1 Z3 1)⟩,⟨Z812,(R Z4801 u86 86),Z7583,Z812⟩,⟨Z1592,(R (R Z5342 u26 26) u90 90),Z1592,Z1592⟩,⟨(R u49 Z2524 49),Z6094,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z166,Z3760,(R Z7176 u16 16),Z166⟩,⟨Z1006,(R (R Z4952 u86 86) u87 87),Z7678,Z1006⟩,⟨Z1873,(R Z5494 u86 86),Z1873,Z1873⟩,⟨(R u113 Z2714 113),Z6442,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4138 u26 26) u78 78) u90 90),(R Z7324 u16 16),(R Z352 u87 87)⟩,⟨Z1161,(R (R (R Z5091 u78 78) u86 86) u93 93),Z1161,Z1161⟩,⟨Z2069,(R (R (R Z5598 u26 26) u90 90) u93 93),Z2069,Z2069⟩,⟨(R Z2970 u26 26),(R Z6765 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4458 u26 26) u90 90),Z7430,(R u107 Z542 107)⟩,⟨Z1398,(R (R Z5195 u26 26) u90 90),Z1398,Z1398⟩,⟨(R u107 Z2273 107),(R (R Z5747 u93 93) u120 120),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3263,Z6892,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,Z7017,(R u65 Z29 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4827 u26 26) u90 90) u93 93),Z7603,(R u49 (R u1 Z850 1) 49)⟩,⟨(R u64 Z1643 64),Z5389,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2556 113),(R Z6236 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z192,Z3829,(R Z7217 u92 92),Z192⟩,⟨Z1038,(R (R Z4979 u26 26) u90 90),Z7710,Z1038⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R (R Z5516 u26 26) u87 87) u90 90),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨(R u126 (R u102 Z2777 102) 126),Z6484,(R u126 (R u102 Z2777 102) 126),(R u126 (R u102 Z2777 102) 126)⟩⟩,⟨⟨Z380,(R (R Z4262 u26 26) u90 90),(R Z7344 u16 16),Z380⟩,⟨Z1207,(R (R Z5114 u78 78) u87 87),Z1207,Z1207⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5619 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3035 107),Z6788,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4570,Z7457,(R Z590 u16 16)⟩,⟨Z1423,(R Z5229 u87 87),Z1423,Z1423⟩,⟨(R u109 Z2322 109),Z5780,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3324,(R Z6925 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7065 u16 16),(R u65 Z64 65)⟩,⟨(R (R Z934 u86 86) u90 90),Z4865,(R Z7633 u92 92),(R (R Z934 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5428 u86 86) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2617 113),Z6300,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,Z7262,(R u65 Z239 65)⟩,⟨Z1097,Z5014,Z7771,Z1097⟩,⟨(R (R u102 Z1994 102) u110 110),(R Z5544 u87 87),(R (R u102 Z1994 102) u110 110),(R (R u102 Z1994 102) u110 110)⟩,⟨(R (R Z2836 u87 87) u120 120),Z6588,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z396,(R (R Z4354 u86 86) u120 120),(R Z7377 u16 16),Z396⟩,⟨Z1224,(R (R Z5143 u78 78) u93 93),Z1224,Z1224⟩,⟨(R u43 Z2223 43),(R (R Z5646 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z3101 u92 92) u128 128),Z6820,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4712 u120 120),(R Z7502 u92 92),(R u45 Z634 45)⟩,⟨Z1488,Z5255,Z1488,Z1488⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5842,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3412,Z6947,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,Z7119,(R u65 Z125 65)⟩,⟨Z990,(R Z4915 u78 78),Z7653,Z990⟩,⟨(R u107 Z1818 107),(R Z5451 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2670,Z6368,Z2670,Z2670⟩⟩,⟨⟨Z321,(R Z4068 u87 87),(R Z7304 u16 16),Z321⟩,⟨Z1113,(R (R (R Z5060 u26 26) u78 78) u90 90),Z7812,Z1113⟩,⟨Z2041,(R Z5574 u87 87),Z2041,Z2041⟩,⟨(R u64 Z2854 64),Z6724,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z455,(R Z4420 u87 87),Z7407,Z455⟩,⟨Z1296,(R Z5172 u78 78),Z1296,Z1296⟩,⟨(R u107 Z2241 107),(R Z5711 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u126 (R Z3205 u110 110) 126) u128 128),Z6852,(R (R u126 (R Z3205 u110 110) 126) u128 128),(R (R u126 (R Z3205 u110 110) 126) u128 128)⟩⟩,⟨⟨Z752,(R (R Z4771 u26 26) u90 90),Z7535,Z752⟩,⟨Z1576,Z5300,Z1576,Z1576⟩,⟨(R u113 Z2507 113),(R Z5992 u92 92),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3465,Z6971,Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,Z7002,(R u1 Z12 1)⟩,⟨Z822,(R Z4810 u86 86),(R Z7589 u92 92),Z822⟩,⟨Z1617,(R (R Z5347 u26 26) u90 90),Z1617,Z1617⟩,⟨(R u49 Z2528 49),Z6124,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z176,Z3765,(R Z7180 u16 16),Z176⟩,⟨Z1016,(R Z4960 u86 86),Z7685,Z1016⟩,⟨Z1879,(R (R Z5499 u86 86) u120 120),Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R Z6456 u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z357,(R Z4152 u78 78),(R Z7328 u16 16),Z357⟩,⟨Z1165,(R (R Z5097 u78 78) u86 86),Z1165,Z1165⟩,⟨(R u102 Z2079 102),(R (R (R Z5603 u26 26) u90 90) u93 93),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨(R u126 Z2983 126),(R Z6770 u16 16),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4468 u26 26) u90 90),Z7436,(R u107 Z551 107)⟩,⟨Z1403,(R (R Z5211 u86 86) u93 93),Z1403,Z1403⟩,⟨(R u107 Z2277 107),Z5756,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u64 Z3272 64),(R Z6901 u16 16),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3595,Z7027,(R u65 Z34 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4834 u26 26) u90 90) u120 120),Z7609,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1659,(R Z5408 u120 120),Z1659,Z1659⟩,⟨Z2575,(R Z6248 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z200 1),Z3847,Z7229,(R u1 Z200 1)⟩,⟨Z1042,(R (R Z4984 u26 26) u90 90),Z7728,Z1042⟩,⟨(R u102 Z1972 102),(R (R Z5521 u87 87) u93 93),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2795,Z6518,Z2795,Z2795⟩⟩,⟨⟨Z384,(R Z4298 u120 120),(R (R Z7353 u16 16) u92 92),Z384⟩,⟨Z1212,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1212,Z1212⟩,⟨Z2176,(R (R Z5624 u26 26) u90 90),Z2176,Z2176⟩,⟨(R u107 Z3044 107),Z6800,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z602,Z4578,Z7464,Z602⟩,⟨Z1433,(R (R Z5235 u26 26) u90 90),Z1433,Z1433⟩,⟨(R u109 Z2326 109),Z5787,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3339,Z6932,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3645,Z7074,(R u65 Z68 65)⟩,⟨Z957,Z4875,Z7639,Z957⟩,⟨Z1755,(R (R (R Z5434 u26 26) u86 86) u90 90),Z1755,Z1755⟩,⟨Z2646,(R Z6312 u92 92),Z2646,Z2646⟩⟩,⟨⟨Z258,Z3984,Z7278,Z258⟩,⟨Z1101,Z5020,Z7776,Z1101⟩,⟨Z2006,(R Z5548 u87 87),Z2006,Z2006⟩,⟨(R u64 Z2842 64),Z6620,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z400,(R (R (R Z4370 u26 26) u87 87) u90 90),(R Z7383 u16 16),Z400⟩,⟨(R (R Z1248 u86 86) u87 87),(R Z5150 u78 78),(R (R Z1248 u86 86) u87 87),(R (R Z1248 u86 86) u87 87)⟩,⟨(R u107 Z2228 107),(R Z5653 u93 93),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3105,Z6824,Z3105,Z3105⟩⟩,⟨⟨Z688,(R Z4737 u87 87),Z7508,Z688⟩,⟨Z1519,(R (R Z5264 u93 93) u120 120),Z1519,Z1519⟩,⟨Z2479,Z5856,Z2479,Z2479⟩,⟨Z3436,Z6955,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,Z7137,(R u65 Z130 65)⟩,⟨Z994,(R Z4923 u87 87),Z7657,Z994⟩,⟨Z1833,(R (R Z5459 u86 86) u93 93),Z1833,Z1833⟩,⟨(R Z2677 u120 120),Z6406,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z326,Z4088,(R (R Z7310 u16 16) u92 92),Z326⟩,⟨Z1149,(R (R Z5069 u78 78) u120 120),Z7823,Z1149⟩,⟨Z2047,(R Z5580 u87 87),Z2047,Z2047⟩,⟨(R u64 Z2858 64),Z6735,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨Z489,(R (R (R Z4428 u26 26) u90 90) u93 93),Z7414,Z489⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5177 u78 78),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u43 Z2245 43),(R Z5720 u93 93),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R (R u126 (R Z3210 u110 110) 126) u128 128),Z6860,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R u126 (R Z3210 u110 110) 126) u128 128)⟩⟩,⟨⟨Z762,(R Z4780 u120 120),(R Z7568 u92 92),Z762⟩,⟨Z1580,(R Z5309 u120 120),Z1580,Z1580⟩,⟨(R u113 Z2511 113),Z6034,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3491,Z6975,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3561,Z7006,(R u65 Z21 65)⟩,⟨(R Z826 u78 78),(R (R Z4815 u87 87) u93 93),(R Z7594 u92 92),(R Z826 u78 78)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5373,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u49 Z2532 49),(R Z6170 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z184,Z3799,(R Z7185 u16 16),Z184⟩,⟨Z1022,(R Z4965 u86 86),(R Z7693 u92 92),Z1022⟩,⟨Z1885,(R (R Z5505 u86 86) u120 120),Z1885,Z1885⟩,⟨Z2747,Z6460,Z2747,Z2747⟩⟩,⟨⟨Z365,(R Z4180 u78 78),(R Z7334 u16 16),Z365⟩,⟨Z1170,(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),Z1170,Z1170⟩,⟨(R u102 Z2086 102),(R (R Z5608 u26 26) u90 90),(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨(R Z2996 u90 90),(R Z6775 u16 16),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u107 Z558 107),Z4510,(R Z7445 u92 92),(R u107 Z558 107)⟩,⟨(R Z1410 u92 92),(R Z5217 u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2301 45),Z5769,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3282 64),Z6909,(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7054 u16 16),(R u1 Z38 1)⟩,⟨(R Z905 u26 26),Z4848,Z7618,(R Z905 u26 26)⟩,⟨(R Z1675 u128 128),Z5416,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2602 113),(R Z6264 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3866,Z7235,(R u65 Z221 65)⟩,⟨Z1065,(R (R Z4988 u26 26) u90 90),(R Z7736 u92 92),Z1065⟩,⟨(R u102 Z1979 102),(R Z5529 u87 87),(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨Z2809,(R Z6538 u92 92),Z2809,Z2809⟩⟩,⟨⟨Z388,(R (R Z4314 u86 86) u87 87),(R (R Z7358 u16 16) u92 92),Z388⟩,⟨Z1216,(R (R (R (R Z5123 u26 26) u78 78) u90 90) u120 120),Z1216,Z1216⟩,⟨Z2201,(R (R Z5635 u26 26) u90 90),Z2201,Z2201⟩,⟨(R u64 Z3063 64),Z6810,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z612 u92 92),Z4620,Z7480,(R Z612 u92 92)⟩,⟨Z1438,(R (R Z5241 u26 26) u90 90),Z1438,Z1438⟩,⟨(R u45 Z2333 45),Z5804,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3359,(R Z6936 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z88,Z3656,Z7098,Z88⟩,⟨Z970,Z4895,(R Z7644 u92 92),Z970⟩,⟨Z1771,(R (R (R (R Z5439 u26 26) u86 86) u90 90) u120 120),Z1771,Z1771⟩,⟨Z2651,Z6320,Z2651,Z2651⟩⟩,⟨⟨(R u102 Z286 102),(R (R Z3998 u26 26) u90 90),(R Z7296 u16 16),(R u102 Z286 102)⟩,⟨Z1105,Z5042,Z7782,Z1105⟩,⟨Z2021,(R (R Z5555 u87 87) u120 120),Z2021,Z2021⟩,⟨Z2846,Z6674,Z2846,Z2846⟩⟩,⟨⟨Z406,(R Z4384 u87 87),(R Z7390 u16 16),Z406⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5154 u78 78),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2233 107),Z5666,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6831,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4754 u78 78) u87 87),Z7517,(R Z695 u16 16)⟩,⟨Z1533,Z5270,Z1533,Z1533⟩,⟨(R (R Z2485 u110 110) u128 128),(R Z5863 u120 120),(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,⟨Z3454,Z6962,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z158,Z3733,Z7141,Z158⟩,⟨Z998,Z4931,Z7663,Z998⟩,⟨Z1849,(R Z5475 u86 86),Z1849,Z1849⟩,⟨(R u49 Z2682 49),Z6416,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z333,Z4100,(R Z7315 u16 16),Z333⟩,⟨Z1153,(R Z5078 u78 78),Z1153,Z1153⟩,⟨Z2055,(R (R (R Z5587 u26 26) u90 90) u93 93),Z2055,Z2055⟩,⟨(R u49 Z2902 49),Z6742,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z509 u90 90),(R (R Z4446 u26 26) u90 90),Z7419,(R Z509 u90 90)⟩,⟨Z1362,(R Z5182 u78 78),Z1362,Z1362⟩,⟨(R u43 Z2249 43),(R (R Z5734 u93 93) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3220 64),Z6870,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z773,(R (R Z4786 u26 26) u90 90),Z7572,Z773⟩,⟨Z1584,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1584,Z1584⟩,⟨(R u113 Z2515 113),Z6056,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3498,Z6979,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3582,Z7012,(R u65 Z25 65)⟩,⟨Z830,(R (R Z4822 u87 87) u120 120),Z7599,Z830⟩,⟨(R u64 Z1629 64),Z5379,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2552 113),Z6186,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z188,Z3818,Z7203,Z188⟩,⟨Z1031,(R Z4973 u87 87),Z7702,Z1031⟩,⟨Z1889,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1889,Z1889⟩,⟨(R (R Z2758 u38 38) u62 62),Z6476,(R (R Z2758 u38 38) u62 62),(R (R Z2758 u38 38) u62 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4232,(R Z7339 u16 16),(R Z375 u16 16)⟩,⟨Z1202,(R (R Z5108 u78 78) u87 87),Z1202,Z1202⟩,⟨(R Z2100 u120 120),(R (R (R Z5613 u26 26) u90 90) u120 120),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u43 Z3018 43),Z6781,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z579,(R (R Z4538 u93 93) u120 120),Z7453,Z579⟩,⟨Z1419,(R (R (R Z5222 u26 26) u87 87) u90 90),Z1419,Z1419⟩,⟨(R u45 Z2311 45),(R Z5775 u120 120),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3317,(R Z6920 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,(R Z7059 u16 16),(R u1 Z44 1)⟩,⟨Z925,Z4859,Z7624,Z925⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5421 u86 86) u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2612 113),(R Z6280 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3881,Z7257,(R u65 Z231 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R Z5006 u93 93),(R Z7744 u92 92),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u102 Z1988 102),(R (R (R Z5538 u87 87) u93 93) u120 120),(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨Z2827,Z6574,Z2827,Z2827⟩⟩,⟨⟨Z392,(R (R Z4326 u86 86) u93 93),(R Z7365 u16 16),Z392⟩,⟨Z1220,(R Z5128 u78 78),Z1220,Z1220⟩,⟨Z2205,(R (R Z5640 u26 26) u90 90),Z2205,Z2205⟩,⟨Z3080,Z6814,Z3080,Z3080⟩⟩,⟨⟨(R Z617 u92 92),Z4692,(R Z7491 u92 92),(R Z617 u92 92)⟩,⟨Z1471,(R (R Z5246 u26 26) u90 90),Z1471,Z1471⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5813 u120 120),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3393,Z6940,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3683,Z7110,(R u1 Z100 1)⟩,⟨(R Z985 u87 87),Z4902,(R Z7648 u92 92),(R Z985 u87 87)⟩,⟨Z1784,(R Z5445 u86 86),Z1784,Z1784⟩,⟨Z2662,Z6350,Z2662,Z2662⟩⟩,⟨⟨Z309,Z4048,(R Z7300 u16 16),Z309⟩,⟨Z1109,(R Z5047 u120 120),Z7788,Z1109⟩,⟨Z2029,(R (R Z5568 u87 87) u120 120),Z2029,Z2029⟩,⟨Z2850,Z6718,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4406 u87 87) u120 120),Z7399,(R u65 Z437 65)⟩,⟨(R Z1275 u26 26),(R Z5160 u78 78),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2237 107),Z5695,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 Z3189 126),Z6848,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4764 u78 78) u120 120),Z7531,(R Z747 u16 16)⟩,⟨Z1572,Z5279,Z1572,Z1572⟩,⟨(R u49 Z2495 49),(R Z5966 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3460,Z6966,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z162,Z3741,Z7160,Z162⟩,⟨Z1002,(R (R Z4939 u26 26) u90 90),Z7668,Z1002⟩,⟨Z1859,(R Z5480 u86 86),Z1859,Z1859⟩,⟨(R u49 Z2700 49),Z6426,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z348,Z4120,(R Z7320 u16 16),Z348⟩,⟨Z1157,(R Z5087 u78 78),Z1157,Z1157⟩,⟨Z2059,(R (R Z5593 u26 26) u90 90),Z2059,Z2059⟩,⟨(R u113 Z2937 113),Z6756,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u43 Z516 43),(R (R (R Z4453 u26 26) u90 90) u120 120),Z7425,(R u43 Z516 43)⟩,⟨Z1371,(R (R Z5187 u78 78) u120 120),Z1371,Z1371⟩,⟨(R u107 Z2269 107),(R Z5742 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3258 u128 128),(R Z6885 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z808,(R Z4795 u120 120),Z7576,Z808⟩,⟨Z1588,(R Z5337 u87 87),Z1588,Z1588⟩,⟨(R u113 Z2520 113),Z6068,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3505,Z6984,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,(R Z6997 u92 92),(R u1 Z4 1)⟩,⟨Z813,(R (R Z4802 u86 86) u93 93),Z7584,Z813⟩,⟨Z1604,(R (R Z5343 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u49 Z2525 49),(R Z6106 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z167,Z3761,(R Z7177 u16 16),Z167⟩,⟨Z1007,(R (R (R Z4953 u26 26) u86 86) u90 90),Z7680,Z1007⟩,⟨Z1876,(R (R Z5495 u86 86) u120 120),Z1876,Z1876⟩,⟨(R u113 Z2718 113),Z6450,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z353,(R (R (R Z4140 u26 26) u78 78) u90 90),(R Z7325 u16 16),Z353⟩,⟨Z1162,(R (R Z5093 u78 78) u86 86),Z1162,Z1162⟩,⟨(R Z2072 u38 38),(R (R (R Z5599 u26 26) u90 90) u93 93),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6766 u16 16),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4460 u26 26) u90 90),Z7431,(R u107 Z545 107)⟩,⟨Z1399,(R Z5204 u120 120),Z1399,Z1399⟩,⟨(R u107 Z2274 107),(R (R Z5749 u93 93) u120 120),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u64 Z3269 64),Z6895,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7022,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4828 u26 26) u90 90),Z7606,(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1646 u16 16),Z5402,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2557 113),(R Z6242 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z193,Z3830,Z7218,Z193⟩,⟨(R Z1039 u92 92),(R (R (R Z4980 u26 26) u90 90) u93 93),Z7723,(R Z1039 u92 92)⟩,⟨(R u109 (R u102 Z1925 102) 109),(R (R (R (R Z5517 u26 26) u87 87) u90 90) u120 120),(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨Z2787,Z6486,Z2787,Z2787⟩⟩,⟨⟨Z381,Z4266,(R Z7345 u16 16),Z381⟩,⟨Z1209,(R (R (R Z5115 u26 26) u78 78) u90 90),Z1209,Z1209⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5620 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3037 107),Z6789,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4572,Z7458,(R Z591 u16 16)⟩,⟨Z1430,(R (R Z5231 u87 87) u120 120),Z1430,Z1430⟩,⟨(R u109 Z2323 109),Z5782,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3325,(R Z6927 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7069,(R u65 Z65 65)⟩,⟨Z936,Z4867,Z7634,Z936⟩,⟨Z1731,(R (R (R Z5431 u26 26) u86 86) u90 90),Z1731,Z1731⟩,⟨Z2626,Z6302,Z2626,Z2626⟩⟩,⟨⟨Z247,Z3887,Z7265,Z247⟩,⟨Z1098,Z5015,Z7772,Z1098⟩,⟨(R (R u102 Z1995 102) u110 110),(R Z5545 u87 87),(R (R u102 Z1995 102) u110 110),(R (R u102 Z1995 102) u110 110)⟩,⟨(R (R Z2837 u87 87) u120 120),Z6594,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z397,(R (R Z4356 u86 86) u120 120),(R Z7378 u16 16),Z397⟩,⟨Z1226,(R (R Z5145 u78 78) u93 93),Z1226,Z1226⟩,⟨(R u43 Z2225 43),(R (R (R Z5647 u26 26) u90 90) u120 120),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3102 u92 92),Z6821,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4718 u120 120),Z7503,(R u109 Z657 109)⟩,⟨Z1489,Z5257,Z1489,Z1489⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5847 u120 120),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3432,(R Z6949 u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,Z7123,(R u65 Z126 65)⟩,⟨Z991,(R (R Z4917 u78 78) u120 120),Z7654,Z991⟩,⟨(R u107 Z1819 107),(R Z5453 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2674,Z6372,Z2674,Z2674⟩⟩,⟨⟨Z323,(R (R Z4070 u26 26) u90 90),(R Z7305 u16 16),Z323⟩,⟨Z1114,(R (R Z5062 u78 78) u93 93),Z7813,Z1114⟩,⟨Z2043,(R Z5576 u87 87),Z2043,Z2043⟩,⟨(R u64 Z2855 64),Z6725,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z459,(R (R Z4422 u26 26) u90 90),Z7411,Z459⟩,⟨(R (R Z1301 u90 90) u93 93),(R Z5173 u78 78),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨Z2242,(R Z5716 u93 93),Z2242,Z2242⟩,⟨(R (R u126 (R Z3207 u110 110) 126) u128 128),Z6853,(R (R u126 (R Z3207 u110 110) 126) u128 128),(R (R u126 (R Z3207 u110 110) 126) u128 128)⟩⟩,⟨⟨Z753,Z4772,Z7536,Z753⟩,⟨Z1577,Z5302,Z1577,Z1577⟩,⟨(R u113 Z2508 113),Z5994,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3467,(R Z6972 u92 92),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3547,Z7003,(R u1 Z18 1)⟩,⟨Z823,(R Z4812 u86 86),(R Z7590 u92 92),Z823⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (R Z5348 u26 26) u90 90) u120 120),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 Z2529 49),Z6134,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z177,Z3793,(R Z7181 u16 16),Z177⟩,⟨Z1018,(R Z4961 u86 86),(R Z7689 u92 92),Z1018⟩,⟨Z1880,(R Z5500 u86 86),Z1880,Z1880⟩,⟨(R u113 Z2726 113),Z6457,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z359,(R Z4166 u78 78),(R Z7329 u16 16),Z359⟩,⟨Z1166,(R (R (R Z5098 u78 78) u86 86) u120 120),Z1166,Z1166⟩,⟨Z2080,(R (R (R (R Z5604 u26 26) u90 90) u93 93) u120 120),Z2080,Z2080⟩,⟨(R u126 Z2984 126),(R Z6772 u16 16),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 Z554 107),Z4476,Z7439,(R u107 Z554 107)⟩,⟨(R Z1407 u92 92),(R Z5212 u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2278 107),(R Z5757 u120 120),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u64 Z3273 64),Z6904,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨Z35,Z3598,Z7031,Z35⟩,⟨Z883,(R (R Z4835 u26 26) u90 90),Z7610,Z883⟩,⟨Z1665,Z5409,Z1665,Z1665⟩,⟨(R u49 Z2576 49),(R (R Z6254 u16 16) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3849,Z7230,(R u1 Z201 1)⟩,⟨Z1044,(R (R Z4985 u26 26) u90 90),(R Z7733 u92 92),Z1044⟩,⟨(R u102 Z1973 102),(R Z5522 u87 87),(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2796,Z6520,Z2796,Z2796⟩⟩,⟨⟨Z385,(R Z4300 u120 120),(R (R Z7354 u16 16) u92 92),Z385⟩,⟨Z1213,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1213,Z1213⟩,⟨Z2177,(R (R Z5632 u26 26) u90 90),Z2177,Z2177⟩,⟨(R u107 Z3045 107),Z6806,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z604,Z4580,Z7469,Z604⟩,⟨(R Z1434 u26 26),(R (R (R Z5236 u26 26) u90 90) u93 93),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u109 Z2327 109),Z5796,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3351,Z6933,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,Z7077,(R u65 Z69 65)⟩,⟨Z958,(R Z4885 u120 120),Z7640,Z958⟩,⟨(R Z1756 u38 38),(R (R (R Z5436 u26 26) u86 86) u90 90),(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨Z2647,Z6314,Z2647,Z2647⟩⟩,⟨⟨Z261,(R Z3990 u86 86),(R Z7293 u16 16),Z261⟩,⟨Z1102,Z5023,Z7777,Z1102⟩,⟨Z2015,(R Z5550 u87 87),Z2015,Z2015⟩,⟨Z2843,Z6638,Z2843,Z2843⟩⟩,⟨⟨Z401,(R (R (R Z4372 u26 26) u87 87) u90 90),(R Z7384 u16 16),Z401⟩,⟨(R (R (R Z1249 u86 86) u87 87) u120 120),(R Z5151 u78 78),(R (R (R Z1249 u86 86) u87 87) u120 120),(R (R (R Z1249 u86 86) u87 87) u120 120)⟩,⟨(R u107 Z2229 107),(R Z5658 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3119 45),Z6825,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4738 u26 26) u90 90),Z7509,(R Z692 u16 16)⟩,⟨Z1521,(R Z5265 u93 93),Z1521,Z1521⟩,⟨(R (R Z2482 u110 110) u128 128),(R Z5857 u120 120),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,⟨Z3439,Z6959,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z139,Z3719,Z7138,Z139⟩,⟨Z995,(R (R Z4924 u26 26) u90 90),Z7658,Z995⟩,⟨Z1837,(R (R (R Z5460 u86 86) u93 93) u120 120),Z1837,Z1837⟩,⟨(R Z2679 u120 120),(R Z6410 u92 92),(R Z2679 u120 120),(R Z2679 u120 120)⟩⟩,⟨⟨Z328,Z4097,(R Z7311 u16 16),Z328⟩,⟨Z1150,(R Z5070 u78 78),Z7833,Z1150⟩,⟨Z2048,(R (R Z5581 u87 87) u120 120),Z2048,Z2048⟩,⟨Z2859,Z6736,Z2859,Z2859⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4430 u26 26) u90 90),Z7415,(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1306 u93 93),(R Z5178 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2246 43),(R (R Z5721 u93 93) u120 120),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3211,Z6863,Z3211,Z3211⟩⟩,⟨⟨Z764,Z4781,Z7569,Z764⟩,⟨Z1581,Z5311,Z1581,Z1581⟩,⟨(R u113 Z2512 113),(R Z6038 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3493,Z6976,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7007,(R u65 Z22 65)⟩,⟨(R Z827 u78 78),(R Z4816 u87 87),(R Z7595 u92 92),(R Z827 u78 78)⟩,⟨(R Z1623 u87 87),Z5375,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2549 113),(R Z6171 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z185,Z3800,Z7190,Z185⟩,⟨Z1025,(R (R (R Z4966 u26 26) u87 87) u90 90),(R Z7695 u92 92),Z1025⟩,⟨Z1886,(R Z5507 u86 86),Z1886,Z1886⟩,⟨(R (R Z2755 u38 38) u62 62),Z6462,(R (R Z2755 u38 38) u62 62),(R (R Z2755 u38 38) u62 62)⟩⟩,⟨⟨Z366,(R Z4188 u78 78),(R Z7336 u16 16),Z366⟩,⟨Z1172,(R (R Z5103 u78 78) u87 87),Z1172,Z1172⟩,⟨(R u102 Z2088 102),(R (R Z5610 u26 26) u90 90),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2999,(R Z6776 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z559,Z4512,(R Z7448 u92 92),Z559⟩,⟨(R Z1411 u92 92),(R (R Z5218 u86 86) u120 120),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2306 45),(R Z5770 u120 120),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u64 Z3283 64),(R Z6917 u16 16),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7055 u16 16),(R u1 Z39 1)⟩,⟨Z906,(R Z4854 u93 93),Z7619,Z906⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R (R (R Z5418 u26 26) u86 86) u87 87) u90 90),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2603 113),(R Z6266 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3868,(R Z7238 u92 92),(R u65 Z225 65)⟩,⟨Z1068,(R (R Z4990 u26 26) u90 90),(R Z7737 u92 92),Z1068⟩,⟨(R u102 Z1981 102),(R Z5531 u87 87),(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2810,(R Z6540 u92 92),Z2810,Z2810⟩⟩,⟨⟨Z389,(R (R (R Z4318 u26 26) u86 86) u90 90),(R (R Z7360 u16 16) u92 92),Z389⟩,⟨Z1217,(R (R (R Z5124 u26 26) u78 78) u90 90),Z1217,Z1217⟩,⟨(R Z2202 u110 110),(R (R Z5637 u26 26) u90 90),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨(R u64 Z3065 64),Z6811,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z614 u92 92),Z4676,Z7483,(R Z614 u92 92)⟩,⟨(R Z1439 u26 26),(R (R Z5242 u26 26) u90 90),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2336 45),Z5806,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3382,Z6937,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3660,Z7102,(R u1 Z89 1)⟩,⟨Z971,Z4897,(R Z7645 u92 92),Z971⟩,⟨(R u102 Z1774 102),(R (R (R Z5440 u26 26) u86 86) u90 90),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨Z2652,Z6332,Z2652,Z2652⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4000 u26 26) u90 90),(R (R Z7297 u16 16) u92 92),(R (R Z294 u78 78) u86 86)⟩,⟨Z1106,(R Z5043 u120 120),Z7783,Z1106⟩,⟨Z2025,(R Z5556 u87 87),Z2025,Z2025⟩,⟨Z2847,Z6694,Z2847,Z2847⟩⟩,⟨⟨(R u1 Z414 1),(R Z4388 u87 87),(R Z7392 u16 16),(R u1 Z414 1)⟩,⟨(R (R Z1253 u86 86) u120 120),(R Z5156 u78 78),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u107 Z2234 107),Z5669,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6833,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z697 u16 16),(R (R (R Z4755 u26 26) u78 78) u90 90),(R Z7522 u92 92),(R Z697 u16 16)⟩,⟨(R (R Z1541 u26 26) u62 62),Z5271,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R Z2486 u128 128),(R Z5865 u120 120),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3455,Z6963,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z7142,Z159⟩,⟨Z999,Z4932,Z7664,Z999⟩,⟨Z1850,(R Z5476 u86 86),Z1850,Z1850⟩,⟨(R u49 Z2688 49),Z6418,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z335,Z4104,(R Z7316 u16 16),Z335⟩,⟨Z1154,(R Z5083 u78 78),Z1154,Z1154⟩,⟨Z2056,(R (R Z5588 u26 26) u90 90),Z2056,Z2056⟩,⟨(R u113 Z2924 113),(R Z6748 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z4448 u26 26) u90 90),Z7420,(R (R Z510 u78 78) u90 90)⟩,⟨Z1365,(R (R Z5183 u78 78) u120 120),Z1365,Z1365⟩,⟨(R u43 Z2250 43),(R Z5735 u93 93),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3237,Z6871,Z3237,Z3237⟩⟩,⟨⟨Z774,Z4789,Z7573,Z774⟩,⟨Z1585,(R Z5330 u87 87),Z1585,Z1585⟩,⟨(R u113 Z2516 113),(R Z6062 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,Z6980,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3583,Z7013,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4823 u87 87),Z7600,(R u49 (R u1 Z840 1) 49)⟩,⟨(R u64 Z1632 64),Z5381,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2553 113),Z6198,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z189,Z3823,Z7206,Z189⟩,⟨Z1034,(R (R Z4975 u87 87) u120 120),Z7705,Z1034⟩,⟨Z1890,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1890,Z1890⟩,⟨(R (R Z2759 u38 38) u62 62),Z6478,(R (R Z2759 u38 38) u62 62),(R (R Z2759 u38 38) u62 62)⟩⟩,⟨⟨(R Z377 u16 16),Z4236,(R Z7340 u16 16),(R Z377 u16 16)⟩,⟨Z1203,(R (R Z5110 u78 78) u87 87),Z1203,Z1203⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5614 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3028 107),Z6784,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4540 u93 93) u120 120),Z7454,(R Z586 u16 16)⟩,⟨Z1420,(R Z5223 u87 87),Z1420,Z1420⟩,⟨(R u45 Z2312 45),Z5776,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3318,(R (R Z6922 u16 16) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R Z7061 u16 16),(R u1 Z45 1)⟩,⟨(R (R Z930 u86 86) u90 90),Z4861,Z7627,(R (R Z930 u86 86) u90 90)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5424 u86 86) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2613 113),(R Z6286 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3882,Z7258,(R u65 Z232 65)⟩,⟨(R (R Z1093 u86 86) u93 93),(R Z5009 u93 93),(R Z7763 u92 92),(R (R Z1093 u86 86) u93 93)⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z5539 u87 87) u93 93),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,⟨Z2830,Z6580,Z2830,Z2830⟩⟩,⟨⟨Z393,(R Z4334 u86 86),(R Z7366 u16 16),Z393⟩,⟨Z1221,(R Z5133 u78 78),Z1221,Z1221⟩,⟨(R Z2206 u110 110),(R (R Z5642 u26 26) u90 90),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z3092,Z6815,Z3092,Z3092⟩⟩,⟨⟨Z618,(R Z4694 u120 120),Z7492,Z618⟩,⟨Z1477,(R Z5247 u93 93),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5815,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3394,Z6941,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3684,Z7112,(R u65 Z115 65)⟩,⟨Z986,(R (R Z4906 u78 78) u86 86),(R Z7649 u92 92),Z986⟩,⟨(R u43 Z1789 43),(R Z5447 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,Z6356,Z2663,Z2663⟩⟩,⟨⟨Z310,Z4056,(R Z7301 u16 16),Z310⟩,⟨Z1110,Z5048,Z7789,Z1110⟩,⟨Z2032,(R Z5569 u87 87),Z2032,Z2032⟩,⟨(R u64 Z2851 64),Z6719,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4408 u87 87) u120 120),(R Z7401 u92 92),(R u65 Z440 65)⟩,⟨(R Z1276 u26 26),(R (R Z5161 u78 78) u120 120),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2238 107),Z5697,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 Z3191 126),Z6849,(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4765 u78 78),Z7532,(R Z748 u16 16)⟩,⟨Z1573,Z5292,Z1573,Z1573⟩,⟨(R u49 Z2496 49),Z5972,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3462,Z6967,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z163,Z3756,Z7164,Z163⟩,⟨Z1003,Z4946,Z7670,Z1003⟩,⟨Z1862,(R (R Z5490 u86 86) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2708 113),Z6430,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4124 u78 78),(R Z7321 u16 16),(R Z349 u87 87)⟩,⟨Z1158,(R (R (R Z5088 u78 78) u86 86) u87 87),Z1158,Z1158⟩,⟨Z2066,(R (R (R Z5594 u26 26) u90 90) u120 120),Z2066,Z2066⟩,⟨Z2942,Z6758,Z2942,Z2942⟩⟩,⟨⟨(R u43 Z519 43),(R (R (R Z4454 u26 26) u90 90) u120 120),Z7426,(R u43 Z519 43)⟩,⟨Z1383,(R (R Z5189 u78 78) u120 120),Z1383,Z1383⟩,⟨(R u107 Z2270 107),(R (R Z5743 u93 93) u120 120),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3260 u128 128),Z6886,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z809,Z4798,(R Z7578 u92 92),Z809⟩,⟨Z1589,(R Z5339 u87 87),Z1589,Z1589⟩,⟨(R u113 Z2521 113),Z6070,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,Z6986,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3543,(R Z6998 u92 92),(R u1 Z8 1)⟩,⟨Z820,(R Z4806 u86 86),Z7586,Z820⟩,⟨Z1605,(R (R Z5345 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u49 Z2526 49),Z6118,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z172,Z3762,(R (R Z7178 u16 16) u92 92),Z172⟩,⟨Z1008,(R Z4957 u86 86),Z7682,Z1008⟩,⟨Z1877,(R Z5496 u86 86),Z1877,Z1877⟩,⟨(R u113 Z2719 113),Z6452,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z354,(R Z4142 u78 78),(R Z7326 u16 16),Z354⟩,⟨Z1163,(R (R Z5095 u78 78) u86 86),Z1163,Z1163⟩,⟨(R u102 Z2076 102),(R (R (R Z5601 u26 26) u90 90) u93 93),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z6767 u16 16),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4465 u26 26) u90 90),(R Z7434 u92 92),(R u107 Z547 107)⟩,⟨Z1400,(R (R (R Z5209 u26 26) u86 86) u90 90),Z1400,Z1400⟩,⟨(R u107 Z2275 107),Z5754,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u64 Z3270 64),Z6897,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,Z7023,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4832 u26 26) u90 90),Z7607,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1653,(R Z5404 u120 120),Z1653,Z1653⟩,⟨(R u113 Z2558 113),(R Z6244 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3842,Z7227,Z194⟩,⟨(R Z1040 u92 92),(R (R Z4981 u26 26) u90 90),Z7725,(R Z1040 u92 92)⟩,⟨(R u109 Z1931 109),(R (R (R Z5518 u26 26) u87 87) u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2789,Z6488,Z2789,Z2789⟩⟩,⟨⟨Z382,Z4274,(R Z7348 u16 16),Z382⟩,⟨Z1210,(R (R (R (R Z5116 u26 26) u78 78) u90 90) u93 93),Z1210,Z1210⟩,⟨Z2155,(R (R (R Z5621 u26 26) u90 90) u120 120),Z2155,Z2155⟩,⟨(R u107 Z3041 107),Z6797,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z593,(R Z4574 u120 120),Z7462,Z593⟩,⟨Z1431,(R Z5232 u87 87),Z1431,Z1431⟩,⟨(R u109 Z2324 109),(R Z5783 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R Z6928 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7070,(R u65 Z66 65)⟩,⟨Z941,(R Z4872 u120 120),Z7635,Z941⟩,⟨(R Z1752 u38 38),(R (R (R (R Z5432 u26 26) u86 86) u90 90) u93 93),(R Z1752 u38 38),(R Z1752 u38 38)⟩,⟨Z2628,Z6304,Z2628,Z2628⟩⟩,⟨⟨Z249,Z3890,Z7267,Z249⟩,⟨Z1099,(R Z5017 u120 120),Z7773,Z1099⟩,⟨Z1996,(R Z5546 u87 87),Z1996,Z1996⟩,⟨(R (R Z2838 u87 87) u120 120),Z6614,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z398,(R Z4358 u86 86),(R Z7379 u16 16),Z398⟩,⟨Z1227,(R (R Z5147 u78 78) u93 93),Z1227,Z1227⟩,⟨(R u107 Z2226 107),(R (R (R Z5649 u26 26) u90 90) u120 120),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3103 u92 92) u128 128),Z6822,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4720 u120 120),Z7504,(R u109 Z659 109)⟩,⟨Z1490,(R Z5258 u93 93),Z1490,Z1490⟩,⟨Z2435,Z5851,Z2435,Z2435⟩,⟨Z3433,Z6950,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3710,(R Z7128 u92 92),(R u65 Z127 65)⟩,⟨Z992,(R Z4918 u78 78),Z7655,Z992⟩,⟨(R u107 Z1827 107),(R (R Z5455 u86 86) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R Z2675 u120 120),Z6402,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨Z324,(R (R Z4072 u26 26) u90 90),(R Z7307 u16 16),Z324⟩,⟨Z1115,(R Z5063 u78 78),Z7815,Z1115⟩,⟨Z2044,(R (R Z5577 u87 87) u120 120),Z2044,Z2044⟩,⟨Z2856,Z6726,Z2856,Z2856⟩⟩,⟨⟨Z472,(R (R Z4424 u26 26) u90 90),Z7412,Z472⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z5174 u78 78) u120 120),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u43 Z2243 43),(R Z5718 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R u126 (R Z3208 u110 110) 126) u128 128),Z6857,(R (R u126 (R Z3208 u110 110) 126) u128 128),(R (R u126 (R Z3208 u110 110) 126) u128 128)⟩⟩,⟨⟨Z756,(R Z4773 u93 93),Z7539,Z756⟩,⟨Z1578,Z5304,Z1578,Z1578⟩,⟨(R u113 Z2509 113),Z6009,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3488,Z6973,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3553,Z7004,(R u65 Z19 65)⟩,⟨(R Z824 u78 78),(R (R (R Z4813 u26 26) u87 87) u90 90),(R Z7592 u92 92),(R Z824 u78 78)⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5349 u26 26) u90 90),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u49 Z2530 49),Z6140,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z178,Z3794,(R Z7183 u16 16),Z178⟩,⟨Z1019,(R (R Z4962 u86 86) u120 120),(R Z7690 u92 92),Z1019⟩,⟨Z1882,(R Z5502 u86 86),Z1882,Z1882⟩,⟨Z2731,Z6458,Z2731,Z2731⟩⟩,⟨⟨Z360,(R Z4172 u78 78),(R Z7330 u16 16),Z360⟩,⟨Z1167,(R (R Z5099 u78 78) u86 86),Z1167,Z1167⟩,⟨Z2082,(R (R (R Z5605 u26 26) u90 90) u93 93),Z2082,Z2082⟩,⟨Z2986,(R Z6773 u16 16),Z2986,Z2986⟩⟩,⟨⟨(R u107 Z556 107),Z4502,Z7440,(R u107 Z556 107)⟩,⟨(R Z1408 u92 92),(R Z5213 u86 86),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2299 45),Z5758,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u64 Z3274 64),Z6905,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3601,Z7044,(R u1 Z36 1)⟩,⟨Z895,(R (R Z4837 u26 26) u90 90),Z7612,Z895⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5412 u120 120),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2579 49),(R Z6258 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3854,Z7233,(R u1 Z206 1)⟩,⟨Z1057,(R (R Z4986 u26 26) u90 90),(R Z7734 u92 92),Z1057⟩,⟨(R u102 Z1975 102),(R Z5527 u87 87),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2797,(R Z6534 u92 92),Z2797,Z2797⟩⟩,⟨⟨Z386,Z4302,(R (R Z7355 u16 16) u92 92),Z386⟩,⟨Z1214,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1214,Z1214⟩,⟨Z2178,(R (R Z5633 u26 26) u90 90),Z2178,Z2178⟩,⟨Z3052,(R Z6808 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z606,Z4588,Z7475,Z606⟩,⟨(R Z1435 u26 26),(R (R Z5237 u26 26) u90 90),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z5798 u120 120),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3352,Z6934,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,Z7078,(R u65 Z70 65)⟩,⟨Z959,Z4886,Z7641,Z959⟩,⟨(R u102 Z1768 102),(R (R (R Z5437 u26 26) u86 86) u90 90),(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨Z2648,Z6316,Z2648,Z2648⟩⟩,⟨⟨Z264,(R Z3992 u86 86),(R Z7294 u16 16),Z264⟩,⟨Z1103,Z5028,Z7778,Z1103⟩,⟨Z2018,(R Z5553 u87 87),Z2018,Z2018⟩,⟨Z2844,Z6654,Z2844,Z2844⟩⟩,⟨⟨Z402,(R (R Z4378 u87 87) u93 93),(R Z7385 u16 16),Z402⟩,⟨(R (R (R Z1250 u86 86) u87 87) u120 120),(R Z5152 u78 78),(R (R (R Z1250 u86 86) u87 87) u120 120),(R (R (R Z1250 u86 86) u87 87) u120 120)⟩,⟨(R u107 Z2230 107),(R Z5660 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3121 45),Z6826,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z693 u16 16),Z4741,(R Z7512 u92 92),(R Z693 u16 16)⟩,⟨Z1522,(R Z5267 u93 93),Z1522,Z1522⟩,⟨(R Z2483 u110 110),(R Z5859 u120 120),(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3451,Z6960,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z141,Z3721,Z7139,Z141⟩,⟨Z996,Z4927,Z7660,Z996⟩,⟨Z1838,(R (R Z5461 u86 86) u93 93),Z1838,Z1838⟩,⟨(R Z2680 u120 120),(R Z6412 u92 92),(R Z2680 u120 120),(R Z2680 u120 120)⟩⟩,⟨⟨Z330,Z4098,(R Z7312 u16 16),Z330⟩,⟨Z1151,(R (R Z5074 u78 78) u87 87),Z1151,Z1151⟩,⟨Z2049,(R (R Z5583 u87 87) u120 120),Z2049,Z2049⟩,⟨(R u64 Z2860 64),Z6739,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4432 u26 26) u90 90),Z7417,(R Z507 u78 78)⟩,⟨Z1360,(R (R Z5179 u78 78) u120 120),Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z5722 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u64 Z3215 64),Z6865,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨Z767,Z4783,Z7570,Z767⟩,⟨Z1582,(R (R (R Z5314 u26 26) u86 86) u90 90),Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z6050,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3495,Z6977,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,Z7010,(R u65 Z23 65)⟩,⟨Z828,(R Z4819 u87 87),Z7597,Z828⟩,⟨(R (R Z1624 u87 87) u93 93),Z5377,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2550 113),(R Z6172 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z186,Z3811,(R Z7192 u92 92),Z186⟩,⟨Z1027,(R Z4967 u87 87),Z7700,Z1027⟩,⟨Z1887,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1887,Z1887⟩,⟨(R Z2756 u62 62),Z6464,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z369,Z4216,(R Z7337 u16 16),Z369⟩,⟨Z1173,(R (R (R Z5104 u78 78) u87 87) u93 93),Z1173,Z1173⟩,⟨(R u102 Z2090 102),(R (R Z5611 u26 26) u90 90),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R u43 Z3005 43),(R Z6777 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z565,(R Z4534 u93 93),(R Z7449 u92 92),Z565⟩,⟨Z1412,(R Z5219 u86 86),Z1412,Z1412⟩,⟨(R u45 Z2308 45),Z5771,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u64 Z3284 64),(R Z6918 u16 16),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7056 u16 16),(R u1 Z41 1)⟩,⟨(R Z907 u26 26),(R (R Z4855 u93 93) u120 120),Z7620,(R Z907 u26 26)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5419 u86 86) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2604 113),(R Z6274 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,Z7240,(R u65 Z226 65)⟩,⟨(R (R (R Z1089 u86 86) u87 87) u93 93),Z4993,(R Z7738 u92 92),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u102 Z1982 102),(R (R Z5532 u87 87) u93 93),(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨Z2811,(R Z6552 u92 92),Z2811,Z2811⟩⟩,⟨⟨Z390,(R (R (R Z4320 u26 26) u86 86) u90 90),(R Z7363 u16 16),Z390⟩,⟨Z1218,(R (R (R Z5126 u26 26) u78 78) u90 90),Z1218,Z1218⟩,⟨(R Z2203 u110 110),(R (R Z5638 u26 26) u90 90),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z3067,Z6812,Z3067,Z3067⟩⟩,⟨⟨(R Z615 u92 92),(R Z4680 u120 120),Z7489,(R Z615 u92 92)⟩,⟨Z1467,(R (R (R Z5243 u26 26) u90 90) u120 120),Z1467,Z1467⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5807 u120 120),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3388,Z6938,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3665,(R Z7108 u92 92),(R u1 Z91 1)⟩,⟨(R Z983 u87 87),(R Z4898 u120 120),(R Z7646 u92 92),(R Z983 u87 87)⟩,⟨(R u102 Z1775 102),(R (R (R Z5442 u26 26) u86 86) u90 90),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨Z2653,Z6334,Z2653,Z2653⟩⟩,⟨⟨Z300,Z4012,(R Z7298 u16 16),Z300⟩,⟨Z1107,Z5044,Z7784,Z1107⟩,⟨Z2026,(R Z5558 u87 87),Z2026,Z2026⟩,⟨(R u64 Z2848 64),Z6713,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4398 u87 87),(R Z7393 u16 16),(R u1 Z423 1)⟩,⟨Z1254,(R Z5158 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2235 107),Z5671,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3143 109),(R Z6839 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z724,(R Z4758 u78 78),(R Z7526 u92 92),Z724⟩,⟨(R (R Z1545 u26 26) u62 62),Z5274,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u49 Z2490 49),Z5867,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,Z6964,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z160,Z3737,Z7147,Z160⟩,⟨Z1000,(R Z4933 u120 120),Z7665,Z1000⟩,⟨Z1853,(R (R Z5477 u86 86) u120 120),Z1853,Z1853⟩,⟨(R u49 Z2693 49),Z6420,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z341,(R Z4108 u120 120),(R Z7317 u16 16),Z341⟩,⟨Z1155,(R (R Z5084 u78 78) u120 120),Z1155,Z1155⟩,⟨Z2057,(R (R Z5589 u26 26) u90 90),Z2057,Z2057⟩,⟨(R u113 Z2928 113),Z6752,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4450 u26 26) u90 90),Z7423,(R (R Z511 u78 78) u90 90)⟩,⟨Z1368,(R Z5184 u78 78),Z1368,Z1368⟩,⟨(R u43 Z2251 43),(R (R Z5739 u93 93) u120 120),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3252,Z6872,Z3252,Z3252⟩⟩,⟨⟨Z775,Z4790,Z7574,Z775⟩,⟨Z1586,(R Z5335 u87 87),Z1586,Z1586⟩,⟨(R u113 Z2517 113),(R Z6064 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,(R Z6982 u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3585,Z7014,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4825 u87 87),Z7601,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1636,(R Z5386 u120 120),Z1636,Z1636⟩,⟨(R u113 Z2554 113),Z6218,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z3825,Z7207,Z190⟩,⟨(R Z1036 u92 92),(R Z4976 u87 87),Z7707,(R Z1036 u92 92)⟩,⟨(R Z1913 u38 38),(R (R (R Z5514 u26 26) u87 87) u90 90),(R Z1913 u38 38),(R Z1913 u38 38)⟩,⟨(R (R Z2760 u38 38) u62 62),Z6480,(R (R Z2760 u38 38) u62 62),(R (R Z2760 u38 38) u62 62)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4240 u120 120),(R Z7341 u16 16),(R Z378 u16 16)⟩,⟨Z1204,(R (R (R Z5111 u78 78) u87 87) u120 120),Z1204,Z1204⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5616 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3031 107),Z6785,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4556,Z7455,(R Z587 u16 16)⟩,⟨Z1421,(R (R Z5224 u87 87) u93 93),Z1421,Z1421⟩,⟨(R u109 Z2319 109),Z5778,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3320,(R Z6923 u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7062 u16 16),(R u65 Z62 65)⟩,⟨(R (R Z931 u86 86) u90 90),Z4863,Z7628,(R (R Z931 u86 86) u90 90)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5425 u86 86) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2614 113),Z6296,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,Z7260,(R u65 Z233 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5011 u93 93),Z7769,(R (R Z1094 u87 87) u93 93)⟩,⟨(R (R u102 Z1991 102) u110 110),(R (R Z5541 u87 87) u93 93),(R (R u102 Z1991 102) u110 110),(R (R u102 Z1991 102) u110 110)⟩,⟨(R Z2834 u120 120),Z6582,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z394,(R Z4350 u86 86),(R Z7367 u16 16),Z394⟩,⟨Z1222,(R Z5135 u78 78),Z1222,Z1222⟩,⟨(R u43 Z2214 43),(R (R (R Z5643 u26 26) u90 90) u120 120),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z3099 u128 128),Z6818,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4696 u120 120),Z7493,(R u45 Z622 45)⟩,⟨Z1481,Z5248,Z1481,Z1481⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5839 u120 120),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3395,Z6942,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3688,Z7114,(R u65 Z117 65)⟩,⟨(R Z988 u87 87),(R (R (R Z4908 u26 26) u78 78) u90 90),(R Z7650 u92 92),(R Z988 u87 87)⟩,⟨Z1807,(R Z5449 u86 86),Z1807,Z1807⟩,⟨Z2664,(R Z6364 u92 92),Z2664,Z2664⟩⟩,⟨⟨Z317,(R Z4062 u86 86),(R Z7302 u16 16),Z317⟩,⟨Z1111,(R Z5051 u120 120),Z7791,Z1111⟩,⟨Z2035,(R Z5571 u87 87),Z2035,Z2035⟩,⟨Z2852,Z6722,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z443 65),(R Z4412 u87 87),Z7402,(R u65 Z443 65)⟩,⟨(R Z1278 u26 26),(R Z5162 u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2239 107),Z5699,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 Z3193 126),Z6850,(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4767 u78 78),Z7533,(R Z749 u16 16)⟩,⟨Z1574,Z5295,Z1574,Z1574⟩,⟨(R u49 Z2505 49),Z5978,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3463,Z6968,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z164,Z3758,(R Z7173 u16 16),Z164⟩,⟨Z1004,(R Z4948 u120 120),Z7673,Z1004⟩,⟨Z1866,(R Z5491 u86 86),Z1866,Z1866⟩,⟨(R u113 Z2712 113),Z6434,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4130 u78 78) u86 86),(R (R Z7322 u16 16) u92 92),(R Z350 u87 87)⟩,⟨Z1159,(R (R (R (R Z5089 u26 26) u78 78) u86 86) u90 90),Z1159,Z1159⟩,⟨Z2067,(R (R Z5595 u26 26) u90 90),Z2067,Z2067⟩,⟨Z2946,Z6761,Z2946,Z2946⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4455 u26 26) u90 90) u120 120),Z7428,(R u43 Z522 43)⟩,⟨Z1385,(R Z5191 u78 78),Z1385,Z1385⟩,⟨(R u107 Z2271 107),(R Z5744 u93 93),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R Z3261 u128 128),Z6888,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z810,(R (R Z4799 u86 86) u87 87),Z7579,Z810⟩,⟨Z1590,(R (R Z5340 u26 26) u90 90),Z1590,Z1590⟩,⟨Z2522,Z6072,Z2522,Z2522⟩,⟨Z3517,Z6988,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3545,Z7001,(R u1 Z9 1)⟩,⟨Z821,(R (R Z4809 u86 86) u120 120),(R Z7588 u92 92),Z821⟩,⟨Z1608,(R (R Z5346 u26 26) u90 90),Z1608,Z1608⟩,⟨(R u49 Z2527 49),Z6122,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z173,Z3763,(R Z7179 u16 16),Z173⟩,⟨Z1009,(R Z4959 u86 86),Z7683,Z1009⟩,⟨Z1878,(R Z5498 u86 86),Z1878,Z1878⟩,⟨(R u113 Z2720 113),(R Z6454 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z356,(R Z4144 u78 78),(R Z7327 u16 16),Z356⟩,⟨Z1164,(R (R Z5096 u78 78) u86 86),Z1164,Z1164⟩,⟨(R u102 Z2077 102),(R (R (R Z5602 u26 26) u90 90) u93 93),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨(R u126 Z2973 126),(R (R Z6769 u16 16) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4466 u26 26) u90 90),Z7435,(R u107 Z548 107)⟩,⟨Z1401,(R Z5210 u86 86),Z1401,Z1401⟩,⟨(R u107 Z2276 107),Z5755,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u64 Z3271 64),Z6898,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,Z7024,(R u65 Z32 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4833 u26 26) u90 90),Z7608,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1654,Z5405,Z1654,Z1654⟩,⟨Z2574,(R Z6246 u16 16),Z2574,Z2574⟩⟩,⟨⟨(R u1 Z195 1),Z3843,(R Z7228 u92 92),(R u1 Z195 1)⟩,⟨(R Z1041 u92 92),(R (R Z4982 u26 26) u90 90),Z7727,(R Z1041 u92 92)⟩,⟨(R u102 Z1970 102),(R (R (R Z5520 u26 26) u87 87) u90 90),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2792,Z6498,Z2792,Z2792⟩⟩,⟨⟨Z383,Z4294,(R Z7349 u16 16),Z383⟩,⟨Z1211,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1211,Z1211⟩,⟨Z2175,(R (R Z5622 u26 26) u90 90),Z2175,Z2175⟩,⟨(R u107 Z3042 107),Z6798,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z596,(R Z4576 u120 120),Z7463,Z596⟩,⟨Z1432,(R Z5234 u87 87),Z1432,Z1432⟩,⟨(R u109 Z2325 109),(R Z5785 u120 120),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z6929 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7073,(R u65 Z67 65)⟩,⟨Z954,Z4873,Z7636,Z954⟩,⟨(R Z1754 u38 38),(R (R (R Z5433 u26 26) u86 86) u90 90),(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨Z2645,(R Z6310 u92 92),Z2645,Z2645⟩⟩,⟨⟨Z255,Z3892,Z7268,Z255⟩,⟨Z1100,Z5018,Z7774,Z1100⟩,⟨Z1997,(R (R Z5547 u87 87) u120 120),Z1997,Z1997⟩,⟨Z2841,Z6616,Z2841,Z2841⟩⟩,⟨⟨Z399,(R Z4360 u86 86),(R Z7381 u16 16),Z399⟩,⟨Z1244,(R Z5148 u78 78),Z1244,Z1244⟩,⟨(R u107 Z2227 107),(R (R Z5651 u26 26) u90 90),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6823,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4728,Z7507,(R (R Z665 u78 78) u93 93)⟩,⟨Z1491,(R Z5262 u93 93),Z1491,Z1491⟩,⟨(R Z2457 u16 16),Z5854,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3434,Z6953,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R Z7132 u92 92),(R u65 Z128 65)⟩,⟨Z993,(R Z4922 u86 86),Z7656,Z993⟩,⟨(R u107 Z1828 107),(R (R Z5458 u86 86) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R Z2676 u120 120),Z6404,(R Z2676 u120 120),(R Z2676 u120 120)⟩⟩,⟨⟨Z325,Z4084,(R Z7308 u16 16),Z325⟩,⟨Z1116,(R Z5067 u78 78),Z7819,Z1116⟩,⟨Z2046,(R Z5578 u87 87),Z2046,Z2046⟩,⟨(R u64 Z2857 64),(R Z6732 u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z4426 u26 26) u90 90) u93 93),(R Z7413 u92 92),(R Z483 u26 26)⟩,⟨(R Z1304 u90 90),(R Z5175 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2244 43),(R Z5719 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 (R Z3209 u110 110) 126),Z6859,(R u126 (R Z3209 u110 110) 126),(R u126 (R Z3209 u110 110) 126)⟩⟩,⟨⟨Z758,Z4774,Z7567,Z758⟩,⟨Z1579,(R Z5307 u120 120),Z1579,Z1579⟩,⟨(R u113 Z2510 113),Z6014,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3555,Z7005,(R u65 Z20 65)⟩,⟨(R Z825 u78 78),(R Z4814 u87 87),(R Z7593 u92 92),(R Z825 u78 78)⟩,⟨(R Z1621 u93 93),(R (R Z5351 u26 26) u90 90),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u49 Z2531 49),Z6160,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z179,Z3795,(R Z7184 u16 16),Z179⟩,⟨Z1021,(R Z4963 u86 86),(R Z7692 u92 92),Z1021⟩,⟨Z1884,(R (R Z5503 u86 86) u120 120),Z1884,Z1884⟩,⟨Z2734,Z6459,Z2734,Z2734⟩⟩,⟨⟨Z363,(R (R Z4176 u78 78) u120 120),(R (R Z7333 u16 16) u92 92),Z363⟩,⟨Z1168,(R (R Z5101 u78 78) u86 86),Z1168,Z1168⟩,⟨Z2084,(R (R (R Z5607 u26 26) u90 90) u93 93),Z2084,Z2084⟩,⟨(R u126 Z2989 126),(R Z6774 u16 16),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z557 107),Z4504,(R Z7444 u92 92),(R u107 Z557 107)⟩,⟨(R Z1409 u92 92),(R Z5216 u86 86),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2300 45),Z5768,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3281 64),Z6908,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,(R Z7053 u16 16),(R u1 Z37 1)⟩,⟨(R Z904 u26 26),Z4844,Z7613,(R Z904 u26 26)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5414 u120 120),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2588 49),(R Z6262 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3861,Z7234,(R u1 Z213 1)⟩,⟨Z1064,(R (R (R Z4987 u26 26) u90 90) u120 120),(R Z7735 u92 92),Z1064⟩,⟨(R u102 Z1976 102),(R (R Z5528 u87 87) u120 120),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨Z2807,(R Z6537 u92 92),Z2807,Z2807⟩⟩,⟨⟨Z387,Z4310,(R (R Z7357 u16 16) u92 92),Z387⟩,⟨Z1215,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1215,Z1215⟩,⟨Z2195,(R (R (R Z5634 u26 26) u90 90) u120 120),Z2195,Z2195⟩,⟨Z3061,Z6809,Z3061,Z3061⟩⟩,⟨⟨Z609,(R Z4608 u120 120),Z7479,Z609⟩,⟨(R Z1437 u26 26),(R (R Z5240 u26 26) u90 90),(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u45 Z2330 45),(R Z5803 u120 120),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3357,Z6935,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,Z7086,(R u65 Z71 65)⟩,⟨Z960,(R Z4894 u120 120),(R Z7643 u92 92),Z960⟩,⟨(R u102 Z1770 102),(R (R (R Z5438 u26 26) u86 86) u90 90),(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨Z2650,Z6318,Z2650,Z2650⟩⟩,⟨⟨(R u102 Z277 102),(R Z3996 u87 87),(R Z7295 u16 16),(R u102 Z277 102)⟩,⟨Z1104,Z5036,Z7779,Z1104⟩,⟨Z2020,(R Z5554 u87 87),Z2020,Z2020⟩,⟨(R u64 Z2845 64),Z6660,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z405,(R Z4382 u87 87),(R Z7388 u16 16),Z405⟩,⟨(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R Z5153 u78 78) u120 120),(R (R (R Z1251 u86 86) u87 87) u120 120),(R (R (R Z1251 u86 86) u87 87) u120 120)⟩,⟨(R u107 Z2232 107),(R Z5662 u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6830,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4747 u120 120),Z7513,(R Z694 u16 16)⟩,⟨Z1527,Z5268,Z1527,Z1527⟩,⟨(R (R Z2484 u110 110) u128 128),Z5861,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,⟨Z3452,(R Z6961 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z146,Z3724,Z7140,Z146⟩,⟨Z997,Z4930,Z7662,Z997⟩,⟨Z1841,(R (R Z5463 u86 86) u93 93),Z1841,Z1841⟩,⟨Z2681,Z6414,Z2681,Z2681⟩⟩,⟨⟨Z331,Z4099,(R Z7313 u16 16),Z331⟩,⟨Z1152,(R (R (R Z5075 u26 26) u78 78) u90 90),Z1152,Z1152⟩,⟨Z2054,(R Z5585 u87 87),Z2054,Z2054⟩,⟨Z2863,Z6740,Z2863,Z2863⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4444 u26 26) u90 90),Z7418,(R (R Z508 u78 78) u90 90)⟩,⟨Z1361,(R Z5180 u78 78),Z1361,Z1361⟩,⟨(R u43 Z2248 43),(R Z5733 u93 93),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3216 64),Z6869,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z772,(R Z4785 u87 87),Z7571,Z772⟩,⟨Z1583,(R Z5324 u86 86),Z1583,Z1583⟩,⟨(R u113 Z2514 113),Z6054,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3496,Z6978,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,Z7011,(R u65 Z24 65)⟩,⟨(R Z829 u78 78),(R Z4821 u87 87),Z7598,(R Z829 u78 78)⟩,⟨Z1625,(R Z5378 u120 120),Z1625,Z1625⟩,⟨(R u113 Z2551 113),Z6182,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z187,Z3813,Z7193,Z187⟩,⟨Z1028,(R Z4972 u87 87),Z7701,Z1028⟩,⟨Z1888,(R (R (R (R Z5510 u26 26) u87 87) u90 90) u93 93),Z1888,Z1888⟩,⟨(R Z2757 u38 38),Z6466,(R Z2757 u38 38),(R Z2757 u38 38)⟩⟩,⟨⟨Z372,Z4220,(R Z7338 u16 16),Z372⟩,⟨Z1201,(R (R Z5105 u78 78) u87 87),Z1201,Z1201⟩,⟨Z2093,(R (R Z5612 u26 26) u90 90),Z2093,Z2093⟩,⟨(R u43 Z3009 43),Z6780,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z573,(R Z4536 u93 93),(R Z7450 u92 92),Z573⟩,⟨Z1418,(R Z5221 u86 86),Z1418,Z1418⟩,⟨(R u45 Z2310 45),Z5774,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R Z3286 u62 62) 64),(R Z6919 u16 16),(R u64 (R Z3286 u62 62) 64),(R u64 (R Z3286 u62 62) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R (R Z7058 u16 16) u92 92),(R u1 Z43 1)⟩,⟨(R Z908 u26 26),(R Z4856 u93 93),Z7623,(R Z908 u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5420 u86 86) u87 87) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2605 113),(R Z6278 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3880,(R Z7249 u92 92),(R u65 Z227 65)⟩,⟨(R (R (R Z1090 u86 86) u87 87) u93 93),Z4996,(R Z7741 u92 92),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u102 Z1985 102),(R (R Z5537 u87 87) u93 93),(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨Z2812,(R Z6554 u92 92),Z2812,Z2812⟩⟩,⟨⟨Z391,(R Z4322 u86 86),(R Z7364 u16 16),Z391⟩,⟨Z1219,(R (R Z5127 u78 78) u93 93),Z1219,Z1219⟩,⟨(R Z2204 u110 110),(R (R (R Z5639 u26 26) u90 90) u120 120),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u64 Z3070 64),Z6813,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4684,Z7490,(R Z616 u92 92)⟩,⟨Z1468,(R (R Z5244 u26 26) u90 90),Z1468,Z1468⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5811 u120 120),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3392,Z6939,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3680,Z7109,(R u1 Z92 1)⟩,⟨(R Z984 u87 87),(R Z4900 u120 120),(R Z7647 u92 92),(R Z984 u87 87)⟩,⟨Z1781,(R (R Z5443 u86 86) u93 93),Z1781,Z1781⟩,⟨Z2654,Z6336,Z2654,Z2654⟩⟩,⟨⟨Z308,(R Z4036 u120 120),(R Z7299 u16 16),Z308⟩,⟨Z1108,Z5046,Z7787,Z1108⟩,⟨Z2028,(R Z5566 u87 87),Z2028,Z2028⟩,⟨(R u64 Z2849 64),(R Z6715 u16 16),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4402 u87 87),Z7398,(R u65 Z434 65)⟩,⟨Z1266,(R Z5159 u78 78),Z1266,Z1266⟩,⟨(R u107 Z2236 107),Z5675,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3145 109),(R Z6842 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4761 u78 78),(R Z7527 u92 92),(R Z746 u16 16)⟩,⟨(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),Z5276,(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93),(R (R (R (R Z1566 u78 78) u86 86) u90 90) u93 93)⟩,⟨(R u49 Z2491 49),(R Z5870 u120 120),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,Z6965,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z161,Z3739,Z7149,Z161⟩,⟨Z1001,(R Z4938 u87 87),Z7667,Z1001⟩,⟨Z1856,(R Z5478 u86 86),Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z6422,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z347 u87 87),Z4112,(R Z7318 u16 16),(R Z347 u87 87)⟩,⟨Z1156,(R Z5085 u78 78),Z1156,Z1156⟩,⟨Z2058,(R (R Z5592 u26 26) u90 90),Z2058,Z2058⟩,⟨(R u113 Z2934 113),Z6755,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z512,(R (R Z4452 u26 26) u90 90),(R Z7424 u92 92),Z512⟩,⟨Z1369,(R Z5186 u78 78),Z1369,Z1369⟩,⟨(R u43 Z2252 43),(R Z5740 u93 93),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3255,Z6874,Z3255,Z3255⟩⟩,⟨⟨Z776,Z4794,Z7575,Z776⟩,⟨Z1587,(R (R Z5336 u87 87) u120 120),Z1587,Z1587⟩,⟨(R u113 Z2518 113),Z6066,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3503,Z6983,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3587,Z7016,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4826 u26 26) u90 90),Z7602,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u64 Z1638 64),Z5387,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2555 113),(R Z6234 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z191,Z3826,Z7215,Z191⟩,⟨(R Z1037 u92 92),(R Z4978 u87 87),Z7708,(R Z1037 u92 92)⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R (R Z5515 u26 26) u87 87) u90 90),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u126 (R u102 Z2768 102) 126),Z6482,(R u126 (R u102 Z2768 102) 126),(R u126 (R u102 Z2768 102) 126)⟩⟩,⟨⟨(R Z379 u16 16),Z4252,(R (R Z7343 u16 16) u92 92),(R Z379 u16 16)⟩,⟨Z1205,(R (R Z5112 u78 78) u87 87),Z1205,Z1205⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5618 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3033 107),Z6786,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4568,Z7456,(R Z588 u16 16)⟩,⟨Z1422,(R Z5225 u87 87),Z1422,Z1422⟩,⟨(R u109 Z2320 109),(R Z5779 u120 120),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,(R Z6924 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7063 u16 16),(R u65 Z63 65)⟩,⟨(R Z932 u86 86),(R Z4864 u120 120),Z7630,(R Z932 u86 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5426 u86 86) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2616 113),Z6298,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,Z7261,(R u65 Z237 65)⟩,⟨Z1096,Z5012,Z7770,Z1096⟩,⟨(R (R u102 Z1993 102) u110 110),(R Z5542 u87 87),(R (R u102 Z1993 102) u110 110),(R (R u102 Z1993 102) u110 110)⟩,⟨(R (R Z2835 u87 87) u120 120),Z6586,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z395,(R Z4352 u86 86),(R Z7373 u16 16),Z395⟩,⟨Z1223,(R Z5137 u78 78),Z1223,Z1223⟩,⟨(R u43 Z2222 43),(R (R Z5644 u26 26) u90 90),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6819 u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u45 Z628 45),Z4708,Z7497,(R u45 Z628 45)⟩,⟨Z1487,Z5252,Z1487,Z1487⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5840,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3399,Z6943,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,(R Z7118 u92 92),(R u65 Z118 65)⟩,⟨Z989,(R Z4911 u78 78),Z7652,Z989⟩,⟨(R u107 Z1815 107),(R (R Z5450 u86 86) u120 120),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2669,Z6366,Z2669,Z2669⟩⟩,⟨⟨Z320,(R Z4064 u86 86),(R Z7303 u16 16),Z320⟩,⟨Z1112,(R (R Z5059 u78 78) u87 87),Z7792,Z1112⟩,⟨Z2038,(R (R Z5573 u87 87) u120 120),Z2038,Z2038⟩,⟨Z2853,Z6723,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z449 65),(R Z4418 u87 87),Z7406,(R u65 Z449 65)⟩,⟨(R Z1279 u26 26),(R Z5164 u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2240 107),Z5706,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u126 Z3202 126),Z6851,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z750,(R Z4770 u87 87),Z7534,Z750⟩,⟨Z1575,(R Z5299 u120 120),Z1575,Z1575⟩,⟨(R u113 Z2506 113),Z5984,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3464,Z6969,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z165,Z3759,(R Z7175 u16 16),Z165⟩,⟨Z1005,Z4951,Z7674,Z1005⟩,⟨Z1869,(R Z5493 u86 86),Z1869,Z1869⟩,⟨(R u113 Z2713 113),Z6438,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4132 u78 78) u86 86),(R Z7323 u16 16),(R Z351 u87 87)⟩,⟨Z1160,(R (R Z5090 u78 78) u86 86),Z1160,Z1160⟩,⟨Z2068,(R (R Z5597 u26 26) u90 90),Z2068,Z2068⟩,⟨(R (R Z2968 u26 26) u62 62),(R Z6764 u16 16),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4456 u26 26) u90 90) u120 120),Z7429,(R u43 Z531 43)⟩,⟨Z1397,(R Z5194 u87 87),Z1397,Z1397⟩,⟨(R u107 Z2272 107),(R Z5746 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3262 u128 128),Z6889,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z811,(R (R (R Z4800 u26 26) u86 86) u90 90),Z7580,Z811⟩,⟨Z1591,(R (R (R Z5341 u26 26) u90 90) u93 93),Z1591,Z1591⟩,⟨(R u49 Z2523 49),Z6074,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3519,(R Z6992 u92 92),Z3519,Z3519⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35326 ok35326)
