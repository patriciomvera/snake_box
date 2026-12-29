import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s35611 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 222127) (lf 3589) (lf 3589)) (node (lf 84643) (lf 11839109879824) (lf 84643) (lf 84643)) (node (lf 8471209515) (lf 12804939609132) (lf 8471209515) (lf 8471209515)) (node (lf 128735) (lf 5992631513925640) (lf 128735) (lf 128735))) (node (node (lf 4758337233296296964) (lf 205117) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 61166245) (lf 12527377345560) (lf 61166245) (lf 61166245)) (node (lf 25954186911) (lf 12806281786422) (lf 25954186911) (lf 25954186911)) (node (lf 31252071) (lf 8597237677450252) (lf 31252071) (lf 31252071))) (node (node (lf 4866635143709463558) (lf 199029) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 29122063) (lf 24997032988) (lf 29122063) (lf 29122063)) (node (lf 31327621829) (lf 14521856968712) (lf 31327621829) (lf 31327621829)) (node (lf 16524545476780) (lf 8601224480872468) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 14592727393412) (lf 23396677678) (lf 14592727393412) (lf 14592727393412)) (node (lf 15717393957) (lf 17480558378014) (lf 15717393957) (lf 15717393957)) (node (lf 32401366729) (lf 15349719791654) (lf 32401366729) (lf 32401366729)) (node (lf 6705727369736931380) (lf 6697285597029418) (lf 6705727369736931380) (lf 6705727369736931380)))) (node (node (node (lf 83591) (lf 211225) (lf 83591) (lf 83591)) (node (lf 30783394469) (lf 17480554707984) (lf 30783394469) (lf 30783394469)) (node (lf 33737762475) (lf 7471479764576302) (lf 33737762475) (lf 33737762475)) (node (lf 58981) (lf 6697968228399112) (lf 58981) (lf 58981))) (node (node (lf 5921439234722948) (lf 211277) (lf 5921439234722948) (lf 5921439234722948)) (node (lf 31590276779) (lf 16513108074520) (lf 31590276779) (lf 31590276779)) (node (lf 34275683999) (lf 13769713946682) (lf 34275683999) (lf 34275683999)) (node (lf 16267907625) (lf 8314800894396430) (lf 16267907625) (lf 16267907625))) (node (node (lf 7258857692533894) (lf 217471) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 32123997839) (lf 27681397788) (lf 32123997839) (lf 32123997839)) (node (lf 54368971) (lf 15344344246284) (lf 54368971) (lf 54368971)) (node (lf 32409243311) (lf 8596691142857764) (lf 32409243311) (lf 32409243311))) (node (node (lf 78361) (lf 32262669936) (lf 78361) (lf 78361)) (node (lf 49638053) (lf 6415398032922664) (lf 49638053) (lf 49638053)) (node (lf 108179) (lf 16246161070122) (lf 108179) (lf 108179)) (node (lf 66973367) (lf 8389846321647658) (lf 66973367) (lf 66973367)))) (node (node (node (lf 18098693) (lf 204071) (lf 18098693) (lf 18098693)) (node (lf 5299825683971458054) (lf 12802238986264) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16793233949) (lf 14591914453038) (lf 16793233949) (lf 16793233949)) (node (lf 124651) (lf 6272595201104908) (lf 124651) (lf 124651))) (node (node (lf 53288587) (lf 210263) (lf 53288587) (lf 53288587)) (node (lf 16013861) (lf 25813864476) (lf 16013861) (lf 16013861)) (node (lf 5840189336398889988) (lf 27430809676) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 16524007542952) (lf 8390117441460238) (lf 16524007542952) (lf 16524007542952))) (node (node (lf 19498866824) (lf 50415132) (lf 19498866824) (lf 19498866824)) (node (lf 20896906498064) (lf 8948396622106654) (lf 20896906498064) (lf 20896906498064)) (node (lf 31867642573) (lf 15349713500174) (lf 31867642573) (lf 31867642573)) (node (lf 29679213) (lf 8319476771639332) (lf 29679213) (lf 29679213))) (node (node (lf 49100435) (lf 6343651677450256) (lf 49100435) (lf 49100435)) (node (lf 10915272581729302) (lf 12392085874728) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 8599858840176788) (lf 16247776401468) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32823869) (lf 8600953629495346) (lf 32823869) (lf 32823869)))) (node (node (node (lf 10231303) (lf 205107) (lf 10231303) (lf 10231303)) (node (lf 5513169417) (lf 10878110940184) (lf 5513169417) (lf 5513169417)) (node (lf 97855) (lf 25817051188) (lf 97855) (lf 97855)) (node (lf 30722597) (lf 8314800625960972) (lf 30722597) (lf 30722597))) (node (node (lf 23257750149) (lf 202089) (lf 23257750149) (lf 23257750149)) (node (lf 31859235469) (lf 12805997094940) (lf 31859235469) (lf 31859235469)) (node (lf 52792967) (lf 17482160601164) (lf 52792967) (lf 52792967)) (node (lf 8812479994762410) (lf 14316506993684) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 11422413333) (lf 13423427475496) (lf 11422413333) (lf 11422413333)) (node (lf 25146780339) (lf 12390744746014) (lf 25146780339) (lf 25146780339)) (node (lf 22962927864846) (lf 15348377084964) (lf 22962927864846) (lf 22962927864846)) (node (lf 32408981712) (lf 6909078489036838) (lf 32408981712) (lf 32408981712))) (node (node (lf 15281266963606) (lf 5921851526102032) (lf 15281266963606) (lf 15281266963606)) (node (lf 50686633) (lf 17477328760872) (lf 50686633) (lf 50686633)) (node (lf 126663) (lf 16799554660462) (lf 126663) (lf 126663)) (node (lf 65149) (lf 8319479992864828) (lf 65149) (lf 65149))))) (node (node (node (node (lf 9735) (lf 208137) (lf 9735) (lf 9735)) (node (lf 84517) (lf 11976547785744) (lf 84517) (lf 84517)) (node (lf 25685227179) (lf 25814956076) (lf 25685227179) (lf 25685227179)) (node (lf 108187) (lf 8174062599686152) (lf 108187) (lf 108187))) (node (node (lf 22720877191) (lf 208191) (lf 22720877191) (lf 22720877191)) (node (lf 87595) (lf 12802256303128) (lf 87595) (lf 87595)) (node (lf 34276212407) (lf 25817577526) (lf 34276212407) (lf 34276212407)) (node (lf 61198023) (lf 8316449893414924) (lf 61198023) (lf 61198023))) (node (node (lf 21378702983) (lf 203659) (lf 21378702983) (lf 21378702983)) (node (lf 14914706987) (lf 50393116) (lf 14914706987) (lf 14914706987)) (node (lf 31329723081) (lf 15347295998984) (lf 31329723081) (lf 31329723081)) (node (lf 16524543891628) (lf 6626091413294116) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 14429715) (lf 24201984052) (lf 14429715) (lf 14429715)) (node (lf 15719492117) (lf 14177450105886) (lf 15719492117) (lf 15719492117)) (node (lf 28105347729) (lf 16247770634278) (lf 28105347729) (lf 28105347729)) (node (lf 32946899124) (lf 6697972791801898) (lf 32946899124) (lf 32946899124)))) (node (node (node (lf 99979) (lf 213279) (lf 99979) (lf 99979)) (node (lf 30781295237) (lf 8950868644239376) (lf 30781295237) (lf 30781295237)) (node (lf 8809175004828826) (lf 6556823522405422) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 58987) (lf 8316449356544008) (lf 58987) (lf 58987))) (node (node (lf 7048439728771718) (lf 221517) (lf 7048439728771718) (lf 7048439728771718)) (node (lf 8245948021818506) (lf 17475181279256) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 8950050334530718) (lf 17480565718074) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 6489413298764681256) (lf 8385307078052878) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 7259959083209862) (lf 11839094937616) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 16378768215182) (lf 32244817948) (lf 16378768215182) (lf 16378768215182)) (node (lf 8247326714725514) (lf 14522663326732) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 34288293551) (lf 8315765919867940) (lf 34288293551) (lf 34288293551))) (node (node (lf 40185481) (lf 51216508) (lf 40185481) (lf 40185481)) (node (lf 64318117) (lf 7470929203451944) (lf 64318117) (lf 64318117)) (node (lf 23376052127764) (lf 13080613125170) (lf 23376052127764) (lf 23376052127764)) (node (lf 25854794590312) (lf 14318930786354) (lf 25854794590312) (lf 25854794590312)))) (node (node (node (lf 43324037) (lf 199979) (lf 43324037) (lf 43324037)) (node (lf 31050257063) (lf 20432566296) (lf 31050257063) (lf 31050257063)) (node (lf 5696916990821685276) (lf 23386452014) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 124579) (lf 5850795049756684) (lf 124579) (lf 124579))) (node (node (lf 72205) (lf 212315) (lf 72205) (lf 72205)) (node (lf 28604973) (lf 22581104668) (lf 28604973) (lf 28604973)) (node (lf 30791799493) (lf 27699247182) (lf 30791799493) (lf 30791799493)) (node (lf 28628523) (lf 6625951826855956) (lf 28628523) (lf 28628523))) (node (node (lf 27955370120) (lf 51179548) (lf 27955370120) (lf 27955370120)) (node (lf 20905765392400) (lf 11840988928030) (lf 20905765392400) (lf 20905765392400)) (node (lf 29715958413) (lf 15346493835284) (lf 29715958413) (lf 29715958413)) (node (lf 57967) (lf 6626366559638566) (lf 57967) (lf 57967))) (node (node (lf 7612941) (lf 10464720334864) (lf 7612941) (lf 7612941)) (node (lf 64843443) (lf 8949634914874408) (lf 64843443) (lf 64843443)) (node (lf 23517920267286) (lf 15972899016766) (lf 23517920267286) (lf 23517920267286)) (node (lf 33349183) (lf 8316593774820412) (lf 33349183) (lf 33349183)))) (node (node (node (lf 43848327) (lf 213303) (lf 43848327) (lf 43848327)) (node (lf 14103629321) (lf 11565304664088) (lf 14103629321) (lf 14103629321)) (node (lf 8471207455) (lf 13768087081012) (lf 8471207455) (lf 8471207455)) (node (lf 61196997) (lf 8174200575511564) (lf 61196997) (lf 61196997))) (node (node (lf 11839114384516) (lf 200045) (lf 11839114384516) (lf 11839114384516)) (node (lf 16243074880652) (lf 24190674972) (lf 16243074880652) (lf 16243074880652)) (node (lf 102985) (lf 16521160089684) (lf 102985) (lf 102985)) (node (lf 16805829165) (lf 6697282644239380) (lf 16805829165) (lf 16805829165))) (node (node (lf 4974933053049678340) (lf 22591371304) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 32664022707) (lf 12528182651934) (lf 32664022707) (lf 32664022707)) (node (lf 28105870991) (lf 15350793013284) (lf 28105870991) (lf 28105870991)) (node (lf 64875251) (lf 8386822127777830) (lf 64875251) (lf 64875251))) (node (node (lf 8141337) (lf 13215383698448) (lf 8141337) (lf 8141337)) (node (lf 13218614431896) (lf 7189592200469548) (lf 13218614431896) (lf 13218614431896)) (node (lf 56994505) (lf 6624300948789256) (lf 56994505) (lf 56994505)) (node (lf 64121) (lf 8601229849581628) (lf 64121) (lf 64121))))) (node (node (node (node (lf 4650039322884967428) (lf 204045) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 5262036981152760836) (lf 12388864649232) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25416263323) (lf 14591646017580) (lf 25416263323) (lf 25416263323)) (node (lf 8811378329097370) (lf 8174200038640648) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 20573393541) (lf 200005) (lf 20573393541) (lf 20573393541)) (node (lf 5372023466279846922) (lf 25809713176) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 25684700847) (lf 14180671331382) (lf 25684700847) (lf 25684700847)) (node (lf 62770855) (lf 8316999649232908) (lf 62770855) (lf 62770855))) (node (node (lf 27824824975) (lf 221561) (lf 27824824975) (lf 27824824975)) (node (lf 25681548967) (lf 26875039772) (lf 25681548967) (lf 25681548967)) (node (lf 8177645701663940) (lf 15349980363784) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 17074789935) (lf 8314941286140964) (lf 17074789935) (lf 17074789935))) (node (node (lf 40185479) (lf 26220228662) (lf 40185479) (lf 40185479)) (node (lf 49638067) (lf 16513912332318) (lf 49638067) (lf 49638067)) (node (lf 14390073069712) (lf 14525087119402) (lf 14390073069712) (lf 14390073069712)) (node (lf 32943220916) (lf 8316453919946794) (lf 32943220916) (lf 32943220916)))) (node (node (node (lf 68101) (lf 199973) (lf 68101) (lf 68101)) (node (lf 8034428933981316) (lf 16512034332688) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 8202775085) (lf 8949360842271790) (lf 8202775085) (lf 8202775085)) (node (lf 120549) (lf 14319993522184) (lf 120549) (lf 120549))) (node (node (lf 11278859) (lf 216399) (lf 11278859) (lf 11278859)) (node (lf 16013867) (lf 25811237916) (lf 16013867) (lf 16013867)) (node (lf 50691260) (lf 16517670428730) (lf 50691260) (lf 50691260)) (node (lf 32407669449) (lf 6697969033705486) (lf 32407669449) (lf 32407669449))) (node (node (lf 8719) (lf 21917399064) (lf 8719) (lf 8719)) (node (lf 12343825) (lf 34124396572) (lf 12343825) (lf 12343825)) (node (lf 28105348805) (lf 15972885909516) (lf 28105348805) (lf 28105348805)) (node (lf 8953355324476622) (lf 14318927116324) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 56963721) (lf 32263434352) (lf 56963721) (lf 56963721)) (node (lf 32930876053) (lf 13217537481768) (lf 32930876053) (lf 32930876053)) (node (lf 32940337813) (lf 15349993995324) (lf 32940337813) (lf 32940337813)) (node (lf 66975475) (lf 6909217538604082) (lf 66975475) (lf 66975475)))) (node (node (node (lf 51714693) (lf 208171) (lf 51714693) (lf 51714693)) (node (lf 31050256007) (lf 6344065068055576) (lf 31050256007) (lf 31050256007)) (node (lf 25416264365) (lf 13219151246388) (lf 25416264365) (lf 25416264365)) (node (lf 28627557) (lf 8313701114325004) (lf 28627557) (lf 28627557))) (node (node (lf 10346576397) (lf 220075) (lf 10346576397) (lf 10346576397)) (node (lf 23264578189) (lf 23116929052) (lf 23264578189) (lf 23264578189)) (node (lf 7473132551373956) (lf 32262649968) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 65919723) (lf 8314801699702804) (lf 65919723) (lf 65919723))) (node (node (lf 40708755) (lf 12391424747550) (lf 40708755) (lf 40708755)) (node (lf 15449483827) (lf 13217534860318) (lf 15449483827) (lf 15449483827)) (node (lf 7754883078391948) (lf 15349715073044) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 57961) (lf 8315216432485414) (lf 57961) (lf 57961))) (node (node (lf 9996488740972556) (lf 12801165244432) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25683650215) (lf 7472853348814888) (lf 25683650215) (lf 25683650215)) (node (lf 126681) (lf 16247778498628) (lf 126681) (lf 126681)) (node (lf 34291441343) (lf 8176268602279996) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 52240007) (lf 210235) (lf 52240007) (lf 52240007)) (node (lf 27546121) (lf 8948670694709272) (lf 27546121) (lf 27546121)) (node (lf 17062194735) (lf 8458842018981940) (lf 17062194735) (lf 17062194735)) (node (lf 62245541) (lf 6696731814679564) (lf 62245541) (lf 62245541))) (node (node (lf 14041895736452) (lf 209261) (lf 14041895736452) (lf 14041895736452)) (node (lf 16539179) (lf 14043220831260) (lf 16539179) (lf 16539179)) (node (lf 14112033289) (lf 17483234342996) (lf 14112033289) (lf 14112033289)) (node (lf 6561611630827837484) (lf 14318922922004) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 24333593221) (lf 14041901471788) (lf 24333593221) (lf 24333593221)) (node (lf 8527149196461202) (lf 12803060560926) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8389164252632262) (lf 16247770109988) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 64874163) (lf 8598065800838182) (lf 64874163) (lf 64874163))) (node (node (lf 7614993) (lf 6063276210278416) (lf 7614993) (lf 7614993)) (node (lf 25817600152) (lf 7049267027929132) (lf 25817600152) (lf 25817600152)) (node (lf 63003) (lf 6624438387743752) (lf 63003) (lf 63003)) (node (lf 199939) (lf 8601373194116200) (lf 199939) (lf 199939))))) (node (node (node (node (lf 83589) (lf 198933) (lf 83589) (lf 83589)) (node (lf 5263726381305709572) (lf 14044580845584) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 25684698795) (lf 23118016556) (lf 25684698795) (lf 25684698795)) (node (lf 130783) (lf 6626912288924680) (lf 130783) (lf 130783))) (node (node (lf 22722978441) (lf 209221) (lf 22722978441) (lf 22722978441)) (node (lf 31587130027) (lf 14588961663000) (lf 31587130027) (lf 31587130027)) (node (lf 34275686063) (lf 16517134606390) (lf 34275686063) (lf 34275686063)) (node (lf 119401) (lf 5780426573490190) (lf 119401) (lf 119401))) (node (node (lf 23529856647) (lf 215421) (lf 23529856647) (lf 23529856647)) (node (lf 32128196267) (lf 27412961308) (lf 32128196267) (lf 32128196267)) (node (lf 8177645701663880) (lf 15971274248200) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 6597710796859939886) (lf 6696735035905060) (lf 6597710796859939886) (lf 6597710796859939886))) (node (node (lf 41758343) (lf 25007288378) (lf 41758343) (lf 41758343)) (node (lf 25414690453) (lf 17475986583582) (lf 25414690453) (lf 25414690453)) (node (lf 43603) (lf 14526160865322) (lf 43603) (lf 43603)) (node (lf 33353271) (lf 8316591358901290) (lf 33353271) (lf 33353271)))) (node (node (node (lf 5511685) (lf 208165) (lf 5511685) (lf 5511685)) (node (lf 13838864935) (lf 10878086297624) (lf 13838864935) (lf 13838864935)) (node (lf 16793237037) (lf 16518489890862) (lf 16793237037) (lf 16793237037)) (node (lf 120551) (lf 16795505321992) (lf 120551) (lf 120551))) (node (node (lf 44898955) (lf 214357) (lf 44898955) (lf 44898955)) (node (lf 6051088909) (lf 17475986537500) (lf 6051088909) (lf 6051088909)) (node (lf 104131) (lf 17479744682042) (lf 104131) (lf 104131)) (node (lf 16524007557320) (lf 8316450161850382) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 19499129481) (lf 26216517660) (lf 19499129481) (lf 19499129481)) (node (lf 29646353) (lf 13216729550878) (lf 29646353) (lf 29646353)) (node (lf 27567950477) (lf 15346760698894) (lf 27567950477) (lf 27567950477)) (node (lf 8953355323415726) (lf 8597928093448228) (lf 8953355323415726) (lf 8953355323415726))) (node (node (lf 15482395) (lf 34142485628) (lf 15482395) (lf 15482395)) (node (lf 15988452903) (lf 6556685278144552) (lf 15988452903) (lf 15988452903)) (node (lf 32939281045) (lf 15971287879740) (lf 32939281045) (lf 32939281045)) (node (lf 65918651) (lf 8598479728314418) (lf 65918651) (lf 65918651)))) (node (node (node (lf 6907426824589445) (lf 208177) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 8104935117636742) (lf 7188490004479000) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25819444404) (lf 13769712373812) (lf 25819444404) (lf 25819444404)) (node (lf 30726757) (lf 6625950753114124) (lf 30726757) (lf 30726757))) (node (node (lf 4830535840238408708) (lf 204131) (lf 4830535840238408708) (lf 4830535840238408708)) (node (lf 31855040141) (lf 25815440412) (lf 31855040141) (lf 31855040141)) (node (lf 101959) (lf 34141699196) (lf 101959) (lf 101959)) (node (lf 62772939) (lf 8174201649253396) (lf 62772939) (lf 62772939))) (node (node (lf 7400970914441363) (lf 21918971934) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5516420955310679586) (lf 13218340169758) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8318658068973708) (lf 16797521733652) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 32408720081) (lf 8175028698899494) (lf 32408720081) (lf 32408720081))) (node (node (lf 21381328527) (lf 16512031143952) (lf 21381328527) (lf 21381328527)) (node (lf 48065177) (lf 16515254509608) (lf 48065177) (lf 48065177)) (node (lf 108183) (lf 16386432490600) (lf 108183) (lf 108183)) (node (lf 17557083503806) (lf 15970885226556) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 70153) (lf 220475) (lf 70153) (lf 70153)) (node (lf 44387977) (lf 11977622576152) (lf 44387977) (lf 44387977)) (node (lf 11197297449266222) (lf 24191758388) (lf 11197297449266222) (lf 11197297449266222)) (node (lf 8601235784829092) (lf 8596687921632268) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 10607664647) (lf 204143) (lf 10607664647) (lf 10607664647)) (node (lf 12340751) (lf 24460160028) (lf 12340751) (lf 12340751)) (node (lf 31327621831) (lf 34124396664) (lf 31327621831) (lf 31327621831)) (node (lf 32408718029) (lf 8316588406111252) (lf 32408718029) (lf 32408718029))) (node (node (lf 12389946041476) (lf 23128242220) (lf 12389946041476) (lf 12389946041476)) (node (lf 8201201189) (lf 14594340333598) (lf 8201201189) (lf 8201201189)) (node (lf 8389164117101710) (lf 14522670142502) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 16808995413) (lf 8389845784776742) (lf 16808995413) (lf 16808995413))) (node (node (lf 18979) (lf 8948394743058448) (lf 18979) (lf 18979)) (node (lf 8471737899) (lf 12392623794220) (lf 8471737899) (lf 8471737899)) (node (lf 113355) (lf 6624850704607240) (lf 113355) (lf 113355)) (lf 206083))))) (node (node (node (node (node (lf 5637) (lf 198921) (lf 5637) (lf 5637)) (node (lf 85667) (lf 6345163505949712) (lf 85667) (lf 85667)) (node (lf 5660817894048293914) (lf 12804940657708) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114331) (lf 6274106492733448) (lf 114331) (lf 114331))) (node (node (lf 4758337233298133510) (lf 208189) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 31317117577) (lf 12527378394136) (lf 31317117577) (lf 31317117577)) (node (lf 34276212411) (lf 12806282834998) (lf 34276212411) (lf 34276212411)) (node (lf 29150759) (lf 6909074999375884) (lf 29150759) (lf 29150759))) (node (node (lf 21378702987) (lf 202101) (lf 21378702987) (lf 21378702987)) (node (lf 8468059687) (lf 17479744648220) (lf 8468059687) (lf 8468059687)) (node (lf 28104297097) (lf 15346490689544) (lf 28104297097) (lf 28104297097)) (node (lf 8460567284127916) (lf 8601361919826964) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 14592728181380) (lf 26218133550) (lf 14592728181380) (lf 14592728181380)) (node (lf 15717393941) (lf 13765134290974) (lf 15717393941) (lf 15717393941)) (node (lf 28105872017) (lf 15349988228134) (lf 28105872017) (lf 28105872017)) (node (lf 6705727163172169780) (lf 14317586506794) (lf 6705727163172169780) (lf 6705727163172169780)))) (node (node (node (lf 99975) (lf 218393) (lf 99975) (lf 99975)) (node (lf 30780246661) (lf 13763254194192) (lf 30780246661) (lf 30780246661)) (node (lf 6697975103968410) (lf 8456642190403630) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 51779) (lf 6909074462504968) (lf 51779) (lf 51779))) (node (node (lf 7047339141565572) (lf 212301) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 6556273527833738) (lf 8953343619162136) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 34275679903) (lf 14594347673658) (lf 34275679903) (lf 34275679903)) (node (lf 6489413298765219880) (lf 8596275873204238) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 7259957204161670) (lf 26210220048) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 32128196239) (lf 28485658652) (lf 32128196239) (lf 32128196239)) (node (lf 61709003) (lf 14521858017292) (lf 61709003) (lf 61709003)) (node (lf 34288819919) (lf 6626916047021092) (lf 34288819919) (lf 34288819919))) (node (node (lf 6564361) (lf 50415224) (lf 6564361) (lf 6564361)) (node (lf 49638037) (lf 6556135522326568) (lf 49638037) (lf 49638037)) (node (lf 109141) (lf 16383600024618) (lf 109141) (lf 109141)) (node (lf 64868023) (lf 8600952555753514) (lf 64868023) (lf 64868023)))) (node (node (node (lf 18106885) (lf 207143) (lf 18106885) (lf 18106885)) (node (lf 5299825684776764422) (lf 25809664024) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 16793229853) (lf 14591915501614) (lf 16793229853) (lf 16793229853)) (node (lf 120515) (lf 6624438924614668) (lf 120515) (lf 120515))) (node (node (lf 44906123) (lf 214359) (lf 44906123) (lf 44906123)) (node (lf 11815437) (lf 13766462820380) (lf 11815437) (lf 11815437)) (node (lf 5840189336935760900) (lf 27430811724) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 16524007018664) (lf 5851895635134484) (lf 16524007018664) (lf 16524007018664))) (node (node (lf 14313150027912) (lf 27431573532) (lf 14313150027912) (lf 14313150027912)) (node (lf 20905765394472) (lf 6133921711937566) (lf 20905765394472) (lf 20905765394472)) (node (lf 29717011085) (lf 15349981936654) (lf 29717011085) (lf 29717011085)) (node (lf 29679213) (lf 8600951750447140) (lf 29679213) (lf 29679213))) (node (node (lf 49100427) (lf 13214578389008) (lf 49100427) (lf 49100427)) (node (lf 50163379) (lf 12529524829224) (lf 50163379) (lf 50163379)) (node (lf 8600133718083732) (lf 16385215355964) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 16807942717) (lf 8601228507404338) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 10235399) (lf 214325) (lf 10235399) (lf 10235399)) (node (lf 14103629349) (lf 8947708622027800) (lf 14103629349) (lf 14103629349)) (node (lf 8471211567) (lf 25817053236) (lf 8471211567) (lf 8471211567)) (node (lf 26511909) (lf 8596275604768780) (lf 26511909) (lf 26511909))) (node (node (lf 27552717445) (lf 207209) (lf 27552717445) (lf 27552717445)) (node (lf 12942525941900) (lf 25817016348) (lf 12942525941900) (lf 12942525941900)) (node (lf 60661447) (lf 16520354783310) (lf 60661447) (lf 60661447)) (node (lf 16806894187) (lf 8315214016566292) (lf 16806894187) (lf 16806894187))) (node (node (lf 11422415381) (lf 16515265781800) (lf 11422415381) (lf 11422415381)) (node (lf 32662973107) (lf 8949221255833630) (lf 32662973107) (lf 32662973107)) (node (lf 22967089927182) (lf 14525085546532) (lf 22967089927182) (lf 22967089927182)) (node (lf 32408457424) (lf 14318927640614) (lf 32408457424) (lf 32408457424))) (node (node (lf 15281266963598) (lf 6062589015505936) (lf 15281266963598) (lf 15281266963598)) (node (lf 50686617) (lf 17477328762920) (lf 50686617) (lf 50686617)) (node (lf 102039) (lf 5005819820644360) (lf 102039) (lf 102039)) (node (lf 65145) (lf 8389848737566780) (lf 65145) (lf 65145))))) (node (node (node (node (lf 34311) (lf 198925) (lf 34311) (lf 34311)) (node (lf 7125357093) (lf 11976548834320) (lf 7125357093) (lf 7125357093)) (node (lf 25685227163) (lf 7191378906877996) (lf 25685227163) (lf 25685227163)) (node (lf 128715) (lf 8596275067897864) (lf 128715) (lf 128715))) (node (node (lf 22722974343) (lf 209815) (lf 22722974343) (lf 22722974343)) (node (lf 7931189803) (lf 8949632767390744) (lf 7931189803) (lf 7931189803)) (node (lf 25954180767) (lf 17480564669494) (lf 25954180767) (lf 25954180767)) (node (lf 61197991) (lf 8386818638116876) (lf 61197991) (lf 61197991))) (node (node (lf 23526186631) (lf 211321) (lf 23526186631) (lf 23526186631)) (node (lf 14910510607) (lf 50395164) (lf 14910510607) (lf 14910510607)) (node (lf 29180138121) (lf 15348369744904) (lf 29180138121) (lf 29180138121)) (node (lf 122479) (lf 6696460157996068) (lf 122479) (lf 122479))) (node (node (lf 14433815) (lf 26219706420) (lf 14433815) (lf 14433815)) (node (lf 15717386773) (lf 14177451154462) (lf 15717386773) (lf 15717386773)) (node (lf 32401365649) (lf 16385209588774) (lf 32401365649) (lf 32401365649)) (node (lf 32946890932) (lf 6909079025907754) (lf 32946890932) (lf 32946890932)))) (node (node (node (lf 83603) (lf 217375) (lf 83603) (lf 83603)) (node (lf 6345029317903492) (lf 14587887921168) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 8809037429298330) (lf 13218612800558) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 54851) (lf 8386818101245960) (lf 54851) (lf 54851))) (node (node (lf 7048439728771716) (lf 210255) (lf 7048439728771716) (lf 7048439728771716)) (node (lf 8245948290253962) (lf 11566088993820) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8950050333482142) (lf 7472855764734010) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 32407670473) (lf 6626363338413070) (lf 32407670473) (lf 32407670473))) (node (node (lf 74257) (lf 26212317208) (lf 74257) (lf 74257)) (node (lf 16380782793870) (lf 17486992433180) (lf 16380782793870) (lf 16380782793870)) (node (lf 105037) (lf 15347297047564) (lf 105037) (lf 105037)) (node (lf 34288291535) (lf 8597240898675748) (lf 34288291535) (lf 34288291535))) (node (node (lf 40184457) (lf 34142519422) (lf 40184457) (lf 40184457)) (node (lf 64318101) (lf 11842330056744) (lf 64318101) (lf 64318101)) (node (lf 23380213670932) (lf 15349991373874) (lf 23380213670932) (lf 23380213670932)) (node (lf 128635) (lf 8316454993688626) (lf 128635) (lf 128635)))) (node (node (node (lf 51712645) (lf 203051) (lf 51712645) (lf 51712645)) (node (lf 31048683143) (lf 20433614872) (lf 31048683143) (lf 31048683143)) (node (lf 11126790996121628) (lf 17478134067246) (lf 11126790996121628) (lf 11126790996121628)) (node (lf 100003) (lf 5991532539160588) (lf 100003) (lf 100003))) (node (node (lf 6047408653) (lf 218459) (lf 6047408653) (lf 6047408653)) (node (lf 28596749) (lf 11980286482460) (lf 28596749) (lf 28596749)) (node (lf 28641168005) (lf 28504551508) (lf 28641168005) (lf 28641168005)) (node (lf 29152811) (lf 6696320571557908) (lf 29152811) (lf 29152811))) (node (node (lf 75283) (lf 42792988) (lf 75283) (lf 75283)) (node (lf 20905764868112) (lf 6345165384997918) (lf 20905764868112) (lf 20905764868112)) (node (lf 31863442061) (lf 15346762271764) (lf 31863442061) (lf 31863442061)) (node (lf 29678185) (lf 6907841538446374) (lf 29678185) (lf 29678185))) (node (node (lf 16005653) (lf 10877012555792) (lf 16005653) (lf 16005653)) (node (lf 50163367) (lf 25813905448) (lf 50163367) (lf 50163367)) (node (lf 111315) (lf 16247776925758) (lf 111315) (lf 111315)) (node (lf 13449173917031486) (lf 8386962519522364) (lf 13449173917031486) (lf 13449173917031486)))) (node (node (node (lf 52236935) (lf 214327) (lf 52236935) (lf 52236935)) (node (lf 10766857) (lf 11565305712664) (lf 10766857) (lf 10766857)) (node (lf 17062196783) (lf 7473129837336628) (lf 17062196783) (lf 17062196783)) (node (lf 61196965) (lf 8314938064915468) (lf 61196965) (lf 61196965))) (node (node (lf 14038137640068) (lf 203117) (lf 14038137640068) (lf 14038137640068)) (node (lf 16243074877580) (lf 24191723548) (lf 16243074877580) (lf 16243074877580)) (node (lf 14112034373) (lf 16521161138260) (lf 14112034373) (lf 14112034373)) (node (lf 6561611630829422636) (lf 8315763772384276) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 24333593235) (lf 26216560680) (lf 24333593235) (lf 24333593235)) (node (lf 32664020627) (lf 12528183700510) (lf 32664020627) (lf 32664020627)) (node (lf 32132931215) (lf 29985163300) (lf 32132931215) (lf 32132931215)) (node (lf 65923827) (lf 8597928361883686) (lf 65923827) (lf 65923827))) (node (node (lf 15901) (lf 10877036149776) (lf 15901) (lf 15901)) (node (lf 25817606312) (lf 11980306930732) (lf 25817606312) (lf 25817606312)) (node (lf 56994457) (lf 14312477300744) (lf 56994457) (lf 56994457)) (node (lf 64113) (lf 8601367288536124) (lf 64113) (lf 64113))))) (node (node (node (node (lf 69253) (lf 206093) (lf 69253) (lf 69253)) (node (lf 5263726381306497570) (lf 12388865697808) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 33738290867) (lf 14591647066156) (lf 33738290867) (lf 33738290867)) (node (lf 58043085) (lf 6626362533106696) (lf 58043085) (lf 58043085))) (node (node (lf 22720877189) (lf 202053) (lf 22720877189) (lf 22720877189)) (node (lf 5372024290913567754) (lf 7473126079240216) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 25684700831) (lf 14592988194870) (lf 25684700831) (lf 25684700831)) (node (lf 64868007) (lf 8319473550413836) (lf 64868007) (lf 64868007))) (node (node (lf 27829019279) (lf 199555) (lf 27829019279) (lf 27829019279)) (node (lf 23533014671) (lf 26876088348) (lf 23533014671) (lf 23533014671)) (node (lf 7614145052117128) (lf 27952981512) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 6597710796861000750) (lf 8596416264948772) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 48050839) (lf 24470419510) (lf 48050839) (lf 48050839)) (node (lf 47539877) (lf 16513913380894) (lf 47539877) (lf 47539877)) (node (lf 16520780028048) (lf 15349720840234) (lf 16520780028048) (lf 16520780028048)) (node (lf 126583) (lf 8386822664648746) (lf 126583) (lf 126583)))) (node (node (node (lf 3412485) (lf 202021) (lf 3412485) (lf 3412485)) (node (lf 8034429470852228) (lf 19359920144) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8202775069) (lf 13219149673518) (lf 8202775069) (lf 8202775069)) (node (lf 124645) (lf 15970871595016) (lf 124645) (lf 124645))) (node (node (lf 11279883) (lf 218447) (lf 11279883) (lf 11279883)) (node (lf 11818509) (lf 16513910193180) (lf 11818509) (lf 11818509)) (node (lf 35395) (lf 16517671477306) (lf 35395) (lf 35395)) (node (lf 32407669417) (lf 6909075267811342) (lf 32407669417) (lf 32407669417))) (node (node (lf 4463113) (lf 26212366360) (lf 4463113) (lf 4463113)) (node (lf 29646381) (lf 6063278089326622) (lf 29646381) (lf 29646381)) (node (lf 31864494795) (lf 16247763818508) (lf 31864494795) (lf 31864494795)) (node (lf 8953355324476590) (lf 8175715625236516) (lf 8953355324476590) (lf 8953355324476590))) (node (node (lf 14863981684872) (lf 32263436400) (lf 14863981684872) (lf 14863981684872)) (node (lf 8597930391455892) (lf 7189591663598632) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 32941386437) (lf 14526165583932) (lf 32941386437) (lf 32941386437)) (node (lf 66975467) (lf 8316592432643122) (lf 66975467) (lf 66975467)))) (node (node (node (lf 43330181) (lf 198961) (lf 43330181) (lf 43330181)) (node (lf 6415535501558918) (lf 6414433812757528) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 25953659565) (lf 8457055312573492) (lf 25953659565) (lf 25953659565)) (node (lf 30724709) (lf 5851894561392652) (lf 30724709) (lf 30724709))) (node (node (lf 4829408839209325572) (lf 197987) (lf 4829408839209325572) (lf 4829408839209325572)) (node (lf 31855040165) (lf 23117977628) (lf 31855040165) (lf 31855040165)) (node (lf 8036082504795268) (lf 17487009741936) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62248651) (lf 8596276678510612) (lf 62248651) (lf 62248651))) (node (node (lf 47000211) (lf 25812614174) (lf 47000211) (lf 47000211)) (node (lf 7932765715) (lf 11978426833950) (lf 7932765715) (lf 7932765715)) (node (lf 8317833031813260) (lf 15349983509524) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 32409246441) (lf 6626916315456550) (lf 32409246441) (lf 32409246441))) (node (node (lf 81439) (lf 25807566864) (lf 81439) (lf 81439)) (node (lf 25683644055) (lf 7473128226723880) (lf 25683644055) (lf 25683644055)) (node (lf 111255) (lf 16797534316612) (lf 111255) (lf 111255)) (node (lf 34290392767) (lf 8317006091683900) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 43855495) (lf 212283) (lf 43855495) (lf 43855495)) (node (lf 44388005) (lf 13217533287448) (lf 44388005) (lf 44388005)) (node (lf 17062194719) (lf 14592720807988) (lf 17062194719) (lf 17062194719)) (node (lf 64342725) (lf 6907838048785420) (lf 64342725) (lf 64342725))) (node (node (lf 14041896524420) (lf 197999) (lf 14041896524420) (lf 14041896524420)) (node (lf 12342799) (lf 14180660309020) (lf 12342799) (lf 12342799)) (node (lf 22553966185540) (lf 32244822128) (lf 22553966185540) (lf 22553966185540)) (node (lf 32408721101) (lf 8175713477752852) (lf 32408721101) (lf 32408721101))) (node (node (lf 28628560517) (lf 14041878660652) (lf 28628560517) (lf 28628560517)) (node (lf 8527424074368146) (lf 12803061609502) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 7825252091006094) (lf 16383598451748) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 65922739) (lf 15970879459366) (lf 65922739) (lf 65922739))) (node (node (lf 14873) (lf 6133644954980368) (lf 14873) (lf 14873)) (node (lf 25817075864) (lf 7190004517333036) (lf 25817075864) (lf 25817075864)) (node (lf 23793335047194) (lf 14312745737224) (lf 23793335047194) (lf 23793335047194)) (node (lf 201607) (lf 8601373730987116) (lf 201607) (lf 201607))))) (node (node (node (node (lf 99973) (lf 202005) (lf 99973) (lf 99973)) (node (lf 24338846373) (lf 16518482026512) (lf 24338846373) (lf 24338846373)) (node (lf 25684694683) (lf 17477865631788) (lf 25684694683) (lf 25684694683)) (node (lf 114335) (lf 14317577593864) (lf 114335) (lf 114335))) (node (node (lf 27017945737) (lf 213321) (lf 27017945737) (lf 27017945737)) (node (lf 25144153739) (lf 14588962711576) (lf 25144153739) (lf 25144153739)) (node (lf 34275686047) (lf 24460193846) (lf 34275686047) (lf 34275686047)) (node (lf 16270021193) (lf 6624851509913614) (lf 16270021193) (lf 16270021193))) (node (node (lf 27824823943) (lf 211867) (lf 27824823943) (lf 27824823943)) (node (lf 32123999887) (lf 17482160576540) (lf 32123999887) (lf 32123999887)) (node (lf 8177645701662856) (lf 15972884860936) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 34288819947) (lf 14316511188004) (lf 34288819947) (lf 34288819947))) (node (node (lf 48053911) (lf 26221277242) (lf 48053911) (lf 48053911)) (node (lf 32932981427) (lf 17475986585630) (lf 32932981427) (lf 32932981427)) (node (lf 109267) (lf 28374553642) (lf 109267) (lf 109267)) (node (lf 66973427) (lf 8317003675764778) (lf 66973427) (lf 66973427)))) (node (node (node (lf 9705989) (lf 197927) (lf 9705989) (lf 9705989)) (node (lf 5298136284355380230) (lf 11565283686424) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16793237021) (lf 25815478318) (lf 16793237021) (lf 16793237021)) (node (lf 124647) (lf 8600947992350728) (lf 124647) (lf 124647))) (node (node (lf 53287563) (lf 217429) (lf 53287563) (lf 53287563)) (node (lf 14641550885) (lf 11842310131740) (lf 14641550885) (lf 14641550885)) (node (lf 100933) (lf 14595422988360) (lf 100933) (lf 100933)) (node (lf 16524007557288) (lf 8386818906552334) (lf 16524007557288) (lf 16524007557288))) (node (node (lf 28089589389) (lf 24201947164) (lf 28089589389) (lf 28089589389)) (node (lf 11817489) (lf 8455815409192990) (lf 11817489) (lf 11817489)) (node (lf 31863445133) (lf 14522663851022) (lf 31863445133) (lf 31863445133)) (node (lf 8953285932850350) (lf 8316590553594916) (lf 8953285932850350) (lf 8953285932850350))) (node (node (lf 41760403) (lf 10464695169040) (lf 41760403) (lf 41760403)) (node (lf 10911423350197270) (lf 7049266491058216) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 8600134121530564) (lf 15972898492476) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17488499299514) (lf 15970882605106) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 69127) (lf 197939) (lf 69127) (lf 69127)) (node (lf 8104935922943110) (lf 7469964983286808) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 25819444396) (lf 14044590282804) (lf 25819444396) (lf 25819444396)) (node (lf 28625477) (lf 6696319497816076) (lf 28625477) (lf 28625477))) (node (node (lf 4830535840239196676) (lf 209251) (lf 4830535840239196676) (lf 4830535840239196676)) (node (lf 25412586125) (lf 16516057685020) (lf 25412586125) (lf 25412586125)) (node (lf 20746823) (lf 16520086347852) (lf 20746823) (lf 20746823)) (node (lf 62772907) (lf 8314939138657300) (lf 62772907) (lf 62772907))) (node (node (lf 76309) (lf 26213939230) (lf 76309) (lf 76309)) (node (lf 5516420680164066322) (lf 7471477617092638) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 106063) (lf 15346766466084) (lf 106063) (lf 106063)) (node (lf 32408983784) (lf 8315766188303398) (lf 32408983784) (lf 32408983784))) (node (node (lf 25677346447) (lf 19358824464) (lf 25677346447) (lf 25677346447)) (node (lf 50687657) (lf 16515255558184) (lf 50687657) (lf 50687657)) (node (lf 114375) (lf 16798746208360) (lf 114375) (lf 114375)) (node (lf 17556546632894) (lf 16245763135548) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 9808654857) (lf 198973) (lf 9808654857) (lf 9808654857)) (node (lf 61166247) (lf 12389938391064) (lf 61166247) (lf 61166247)) (node (lf 11197297449262110) (lf 17478939373620) (lf 11197297449262110) (lf 11197297449262110)) (node (lf 118375) (lf 14317578642444) (lf 118375) (lf 118375))) (node (node (lf 10611335695) (lf 205711) (lf 10611335695) (lf 10611335695)) (node (lf 29122087) (lf 25818592284) (lf 29122087) (lf 29122087)) (node (lf 28104298121) (lf 15343269451784) (lf 28104298121) (lf 28104298121)) (node (lf 32408717997) (lf 8598063384919060) (lf 32408717997) (lf 32408717997))) (node (node (lf 14588969297028) (lf 12392877287470) (lf 14588969297028) (lf 14588969297028)) (node (lf 8201201173) (lf 16518485696542) (lf 8201201173) (lf 8201201173)) (node (lf 28105874121) (lf 15347303863334) (lf 28105874121) (lf 28105874121)) (node (lf 16808995381) (lf 8600952018882598) (lf 16808995381) (lf 16808995381))) (node (node (lf 20003) (lf 6133919832889360) (lf 20003) (lf 20003)) (node (lf 8202774059) (lf 8949223134881836) (lf 8202774059) (lf 8202774059)) (node (lf 128733) (lf 14313551046664) (lf 128733) (lf 128733)) (lf 207763))))) (node (node (node (node (node (lf 9733) (lf 201993) (lf 9733) (lf 9733)) (node (lf 87715) (lf 13217531190288) (lf 87715) (lf 87715)) (node (lf 5660817893911712794) (lf 14044588185644) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 108235) (lf 6625950216243208) (lf 108235) (lf 108235))) (node (node (lf 4758337233298133508) (lf 197951) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 61166217) (lf 8949357889481752) (lf 61166217) (lf 61166217)) (node (lf 25954184879) (lf 8949636793922614) (lf 25954184879) (lf 25954184879)) (node (lf 62771943) (lf 14318920824844) (lf 62771943) (lf 62771943))) (node (node (lf 23526186635) (lf 205173) (lf 23526186635) (lf 23526186635)) (node (lf 6319525391) (lf 28504533020) (lf 6319525391) (lf 6319525391)) (node (lf 31329718981) (lf 15346759126024) (lf 31329718981) (lf 31329718981)) (node (lf 16524545464492) (lf 5992772710976548) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 77335) (lf 24201982004) (lf 77335) (lf 77335)) (node (lf 8201194005) (lf 14040012199966) (lf 8201194005) (lf 8201194005)) (node (lf 32401366673) (lf 29985164326) (lf 32401366673) (lf 32401366673)) (node (lf 32947153589) (lf 8175029235770410) (lf 32947153589) (lf 32947153589)))) (node (node (node (lf 75403) (lf 220441) (lf 75403) (lf 75403)) (node (lf 24338844293) (lf 13763255242768) (lf 24338844293) (lf 24338844293)) (node (lf 8809175004832938) (lf 12392891181102) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 54887) (lf 14318919776264) (lf 54887) (lf 54887))) (node (node (lf 7048438653193348) (lf 215373) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 8245948290520738) (lf 20433661976) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 6768549873409182) (lf 25818624058) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 6489131342348980264) (lf 6626088460504078) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 7259959083474570) (lf 13421542128656) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 13080233331854) (lf 28486707228) (lf 13080233331854) (lf 13080233331854)) (node (lf 53843595) (lf 15346491738124) (lf 53843595) (lf 53843595)) (node (lf 34288819887) (lf 6697284791723044) (lf 34288819887) (lf 34288819887))) (node (node (lf 19244814706696) (lf 51216504) (lf 19244814706696) (lf 19244814706696)) (node (lf 64322229) (lf 13217269045288) (lf 64322229) (lf 64322229)) (node (lf 15725791765) (lf 16385210637354) (lf 15725791765) (lf 15725791765)) (node (lf 17487962426550) (lf 8601227433662506) (lf 17487962426550) (lf 17487962426550)))) (node (node (node (lf 37032581) (lf 208167) (lf 37032581) (lf 37032581)) (node (lf 24607806119) (lf 14039194286104) (lf 24607806119) (lf 24607806119)) (node (lf 11122461266434076) (lf 16516059815982) (lf 11122461266434076) (lf 11122461266434076)) (node (lf 120483) (lf 8594763776269324) (lf 120483) (lf 120483))) (node (node (lf 53302923) (lf 217431) (lf 53302923) (lf 53302923)) (node (lf 28596773) (lf 16515252375580) (lf 28596773) (lf 28596773)) (node (lf 28642218693) (lf 17482177903692) (lf 28642218693) (lf 28642218693)) (node (lf 120427) (lf 5992633124538388) (lf 120427) (lf 120427))) (node (node (lf 27955371148) (lf 28505319452) (lf 27955371148) (lf 27955371148)) (node (lf 10703751881969680) (lf 6345027946043422) (lf 10703751881969680) (lf 10703751881969680)) (node (lf 31864494733) (lf 15972886433806) (lf 31864494733) (lf 31864494733)) (node (lf 29679209) (lf 8601226628356132) (lf 29679209) (lf 29679209))) (node (node (lf 12803069781130) (lf 8454714018508816) (lf 12803069781130) (lf 12803069781130)) (node (lf 48064167) (lf 7049678807921704) (lf 48064167) (lf 48064167)) (node (lf 36375) (lf 16795921606716) (lf 36375) (lf 36375)) (node (lf 13378667733375036) (lf 6909218880781372) (lf 13378667733375036) (lf 13378667733375036)))) (node (node (node (lf 37556871) (lf 219445) (lf 37556871) (lf 37556871)) (node (lf 10767881) (lf 6063277284020248) (lf 10767881) (lf 10767881)) (node (lf 8471211551) (lf 8458017385254964) (lf 8471211551) (lf 8471211551)) (node (lf 62247653) (lf 5992769489751052) (lf 62247653) (lf 62247653))) (node (node (lf 27560059533) (lf 209257) (lf 27560059533) (lf 27560059533)) (node (lf 16243074880676) (lf 14042952394780) (lf 16243074880676) (lf 16243074880676)) (node (lf 54365831) (lf 27681419342) (lf 54365831) (lf 54365831)) (node (lf 14657821229) (lf 8596688995374100) (lf 14657821229) (lf 14657821229))) (node (node (lf 4973805503337735172) (lf 22591369256) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 32664021683) (lf 6556821374921758) (lf 32664021683) (lf 32664021683)) (node (lf 22967089925134) (lf 15349719267364) (lf 22967089925134) (lf 22967089925134)) (node (lf 124531) (lf 8175715893671974) (lf 124531) (lf 124531))) (node (node (lf 15281266961550) (lf 6132957760207888) (lf 15281266961550) (lf 15281266961550)) (node (lf 47534745) (lf 6345167264046124) (lf 47534745) (lf 47534745)) (node (lf 126615) (lf 5850244757067784) (lf 126615) (lf 126615)) (node (lf 65137) (lf 8600954971672636) (lf 65137) (lf 65137))))) (node (node (node (node (lf 9739) (lf 199949) (lf 9739) (lf 9739)) (node (lf 13569905189) (lf 6556682056919056) (lf 13569905189) (lf 13569905189)) (node (lf 33738816187) (lf 13767013339180) (lf 33738816187) (lf 33738816187)) (node (lf 104091) (lf 6626087655197704) (lf 104091) (lf 104091))) (node (node (lf 27017941639) (lf 222127) (lf 27017941639) (lf 27017941639)) (node (lf 5370334616419582986) (lf 14044582942744) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 34276212399) (lf 13768354467894) (lf 34276212399) (lf 34276212399)) (node (lf 64872167) (lf 8597924872222732) (lf 64872167) (lf 64872167))) (node (node (lf 27821153927) (lf 213369) (lf 27821153927) (lf 27821153927)) (node (lf 14914706983) (lf 34141699100) (lf 14914706983) (lf 14914706983)) (node (lf 31327621769) (lf 12937537026056) (lf 31327621769) (lf 31327621769)) (node (lf 15195741743) (lf 14315974315044) (lf 15195741743) (lf 15195741743))) (node (node (lf 40185491) (lf 12806293058614) (lf 40185491) (lf 40185491)) (node (lf 10844766129644564) (lf 14589766969374) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 32401363601) (lf 16797526452262) (lf 32401363601) (lf 32401363601)) (node (lf 16868812368052) (lf 14318928689194) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 99987) (lf 218399) (lf 99987) (lf 99987)) (node (lf 8034429471640226) (lf 14587888969744) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 8809174868251802) (lf 12530330135598) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 6381115388755739682) (lf 8597924335351816) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 71179) (lf 213327) (lf 71179) (lf 71179)) (node (lf 88621) (lf 12390725860380) (lf 88621) (lf 88621)) (node (lf 8949980942916766) (lf 14593525065786) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 32407670441) (lf 8174475721856014) (lf 32407670441) (lf 32407670441))) (node (node (lf 4464141) (lf 16518886776856) (lf 4464141) (lf 4464141)) (node (lf 16380782791822) (lf 32567324) (lf 16380782791822) (lf 16380782791822)) (node (lf 14649952781) (lf 14525079255052) (lf 14649952781) (lf 14649952781)) (node (lf 34288291503) (lf 6697971986495524) (lf 34288291503) (lf 34288291503))) (node (node (lf 29165431433) (lf 27431598156) (lf 29165431433) (lf 29165431433)) (node (lf 25414683285) (lf 8948672842192936) (lf 25414683285) (lf 25414683285)) (node (lf 11970669399541780) (lf 15971285258290) (lf 11970669399541780) (lf 11970669399541780)) (node (lf 32831035) (lf 8386823738390578) (lf 32831035) (lf 32831035)))) (node (node (node (lf 39131781) (lf 204075) (lf 39131781) (lf 39131781)) (node (lf 24607805063) (lf 17475181230104) (lf 24607805063) (lf 24607805063)) (node (lf 25953662645) (lf 17478134069294) (lf 25953662645) (lf 25953662645)) (node (lf 8530729332999330) (lf 6624851241478156) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 10342375949) (lf 221531) (lf 10342375949) (lf 10342375949)) (node (lf 14641547789) (lf 12392604915740) (lf 14641547789) (lf 14641547789)) (node (lf 30791801541) (lf 28504553556) (lf 30791801541) (lf 30791801541)) (node (lf 28087851) (lf 14315701684244) (lf 28087851) (lf 28087851))) (node (node (lf 13380115) (lf 51181596) (lf 13380115) (lf 13380115)) (node (lf 91699) (lf 6415534129699870) (lf 91699) (lf 91699)) (node (lf 31867640461) (lf 14522665423892) (lf 31867640461) (lf 31867640461)) (node (lf 29678185) (lf 14316511712294) (lf 29678185) (lf 29678185))) (node (node (lf 16005645) (lf 11564209944592) (lf 16005645) (lf 16005645)) (node (lf 48058007) (lf 25813907496) (lf 48058007) (lf 48058007)) (node (lf 114393) (lf 16385215880254) (lf 114393) (lf 114393)) (node (lf 34291445487) (lf 8598068753628220) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 39657095) (lf 219447) (lf 39657095) (lf 39657095)) (node (lf 27546149) (lf 11840182573080) (lf 27546149) (lf 27546149)) (node (lf 17062196767) (lf 14042963941428) (lf 17062196767) (lf 17062196767)) (node (lf 64346853) (lf 6274519346467852) (lf 64346853) (lf 64346853))) (node (node (lf 7189451020506244) (lf 204141) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 89647) (lf 17478939338780) (lf 89647) (lf 89647)) (node (lf 9816541705) (lf 28486725716) (lf 9816541705) (lf 9816541705)) (node (lf 6561189211801688108) (lf 8597238751192084) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 28628560531) (lf 17480963652648) (lf 28628560531) (lf 28628560531)) (node (lf 6556824359486610) (lf 13219145479198) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 32132404879) (lf 15971281588260) (lf 32132404879) (lf 32132404879)) (node (lf 64349875) (lf 14319196077094) (lf 64349875) (lf 64349875))) (node (node (lf 15897) (lf 10877037198352) (lf 15897) (lf 15897)) (node (lf 25817606296) (lf 6556685815015468) (lf 25817606296) (lf 25817606296)) (node (lf 56988313) (lf 8172413332232200) (lf 56988313) (lf 56988313)) (node (lf 62065) (lf 16798745421928) (lf 62065) (lf 62065))))) (node (node (node (node (lf 71301) (lf 208141) (lf 71301) (lf 71301)) (node (lf 5263725831013024772) (lf 12801181512720) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 25416259227) (lf 16515791380524) (lf 25416259227) (lf 25416259227)) (node (lf 58042572) (lf 14316503847944) (lf 58042572) (lf 58042572))) (node (node (lf 22722974341) (lf 204101) (lf 22722974341) (lf 22722974341)) (node (lf 25144679083) (lf 14039205845016) (lf 25144679083) (lf 25144679083)) (node (lf 34275686071) (lf 14592989243446) (lf 34275686071) (lf 34275686071)) (node (lf 60657319) (lf 8600948529221644) (lf 60657319) (lf 60657319))) (node (node (lf 23529856651) (lf 201607) (lf 23529856651) (lf 23529856651)) (node (lf 32123999911) (lf 16520084232220) (lf 32123999911) (lf 32123999911)) (node (lf 8177095005538440) (lf 28374536200) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 6597218146260130862) (lf 6274522567693348) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 41758355) (lf 26220230710) (lf 41758355) (lf 41758355)) (node (lf 47539861) (lf 8953344424468510) (lf 47539861) (lf 47539861)) (node (lf 16520780026000) (lf 14525355555882) (lf 16520780026000) (lf 16520780026000)) (node (lf 33354359) (lf 8597928898754602) (lf 33354359) (lf 33354359)))) (node (node (node (lf 9703941) (lf 204069) (lf 9703941) (lf 9703941)) (node (lf 85543) (lf 17474107535376) (lf 85543) (lf 85543)) (node (lf 16793237045) (lf 12805208044590) (lf 16793237045) (lf 16793237045)) (node (lf 117443) (lf 16245749504008) (lf 117443) (lf 117443))) (node (node (lf 37558923) (lf 211285) (lf 37558923) (lf 37558923)) (node (lf 28596779) (lf 21237873692) (lf 28596779) (lf 28596779)) (node (lf 101059) (lf 24997064762) (lf 101059) (lf 101059)) (node (lf 31332864681) (lf 14318921349134) (lf 31332864681) (lf 31332864681))) (node (node (lf 8717) (lf 26213891100) (lf 8717) (lf 8717)) (node (lf 12341777) (lf 6344753068134430) (lf 12341777) (lf 12341777)) (node (lf 28105348749) (lf 16797519636492) (lf 28105348749) (lf 28105348749)) (node (lf 8460704723606702) (lf 8316453114640420) (lf 8460704723606702) (lf 8460704723606702))) (node (node (lf 8141339) (lf 51181688) (lf 8141339) (lf 8141339)) (node (lf 93751) (lf 11979769011240) (lf 93751) (lf 93751)) (node (lf 29718055573) (lf 28374562876) (lf 29718055573) (lf 29718055573)) (node (lf 66975419) (lf 8386961177345074) (lf 66975419) (lf 66975419)))) (node (node (node (lf 51718789) (lf 201009) (lf 51718789) (lf 51718789)) (node (lf 8104935923207842) (lf 6555171302161432) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 13219555535020) (lf 12806013350964) (lf 13219555535020) (lf 13219555535020)) (node (lf 27576901) (lf 5992632050796556) (lf 27576901) (lf 27576901))) (node (node (lf 4830534739116168196) (lf 200035) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 25412589197) (lf 12392873352220) (lf 25412589197) (lf 25412589197)) (node (lf 8036632260609156) (lf 50395256) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62248619) (lf 6274245542300692) (lf 62248619) (lf 62248619))) (node (node (lf 47001235) (lf 21918969886) (lf 47001235) (lf 47001235)) (node (lf 15450532403) (lf 11978427882526) (lf 15450532403) (lf 15450532403)) (node (lf 8318658068976780) (lf 15972888006676) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32409246417) (lf 6697285060158502) (lf 32409246417) (lf 32409246417))) (node (node (lf 16530959) (lf 13763241588752) (lf 16530959) (lf 16530959)) (node (lf 8668436843023510) (lf 14178792283176) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 108231) (lf 31197077608) (lf 108231) (lf 108231)) (node (lf 17557085609182) (lf 8387374836385852) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 52252295) (lf 215355) (lf 52252295) (lf 52252295)) (node (lf 22726658697) (lf 8456226920750104) (lf 22726658697) (lf 22726658697)) (node (lf 17062190623) (lf 16516865122356) (lf 17062190623) (lf 17062190623)) (node (lf 64342693) (lf 8174475453420556) (lf 64342693) (lf 64342693))) (node (node (lf 73231) (lf 201071) (lf 73231) (lf 73231)) (node (lf 29122091) (lf 16517131430940) (lf 29122091) (lf 29122091)) (node (lf 22553966185480) (lf 17486992437360) (lf 22553966185480) (lf 22553966185480)) (node (lf 32408721069) (lf 8316450967156756) (lf 32408721069) (lf 32408721069))) (node (node (lf 28635902613) (lf 16515789260332) (lf 28635902613) (lf 28635902613)) (node (lf 8527424342803602) (lf 8949633572697118) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 8389164252632206) (lf 16385209064484) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 8813030826419378) (lf 16383196322854) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14865) (lf 11564230922256) (lf 14865) (lf 14865)) (node (lf 95803) (lf 8456641921968172) (lf 95803) (lf 95803)) (node (lf 114397) (lf 5780425768183816) (lf 114397) (lf 114397)) (lf 203659)))) (node (node (node (node (lf 71303) (lf 205077) (lf 71303) (lf 71303)) (node (lf 23264053893) (lf 25807613968) (lf 23264053893) (lf 23264053893)) (node (lf 33738815147) (lf 17477865633836) (lf 33738815147) (lf 33738815147)) (node (lf 52837) (lf 8315762161771528) (lf 52837) (lf 52837))) (node (node (lf 27022140041) (lf 214345) (lf 27022140041) (lf 27022140041)) (node (lf 31590275755) (lf 8951419473799192) (lf 31590275755) (lf 31590275755)) (node (lf 25683648159) (lf 17479207809078) (lf 25683648159) (lf 25683648159)) (node (lf 16270021161) (lf 6274107298039822) (lf 16270021161) (lf 16270021161))) (node (node (lf 27829026447) (lf 213375) (lf 27829026447) (lf 27829026447)) (node (lf 25681546895) (lf 16520352668700) (lf 25681546895) (lf 25681546895)) (node (lf 20748875) (lf 16247762769928) (lf 20748875) (lf 20748875)) (node (lf 32409245359) (lf 8174478674646052) (lf 32409245359) (lf 32409245359))) (node (node (lf 48049799) (lf 25007290426) (lf 48049799) (lf 48049799)) (node (lf 24340417173) (lf 6133923054114856) (lf 24340417173) (lf 24340417173)) (node (lf 108227) (lf 15971283161130) (lf 108227) (lf 108227)) (node (lf 64874167) (lf 15970880507946) (lf 64874167) (lf 64874167)))) (node (node (node (lf 18094597) (lf 200999) (lf 18094597) (lf 18094597)) (node (lf 5299825684777029154) (lf 11840162641944) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8201198109) (lf 25815480366) (lf 8201198109) (lf 8201198109)) (node (lf 118467) (lf 5217064030575628) (lf 118467) (lf 118467))) (node (node (lf 40705675) (lf 218453) (lf 40705675) (lf 40705675)) (node (lf 8199099917) (lf 11979749609500) (lf 8199099917) (lf 8199099917)) (node (lf 11428729413) (lf 26893938760) (lf 11428729413) (lf 11428729413)) (node (lf 8460291869348008) (lf 8597925140658190) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 28089589385) (lf 24470383644) (lf 28089589385) (lf 28089589385)) (node (lf 29645329) (lf 11566109970462) (lf 29645329) (lf 29645329)) (node (lf 31864494789) (lf 15347297571854) (lf 31864494789) (lf 31864494789)) (node (lf 123505) (lf 8598065532402724) (lf 123505) (lf 123505))) (node (node (lf 41760395) (lf 5569595485728784) (lf 41760395) (lf 41760395)) (node (lf 10915272581735462) (lf 7471478959269928) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 7755433910044820) (lf 16243057796668) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32828013) (lf 16795516332082) (lf 32828013) (lf 32828013)))) (node (node (node (lf 3936775) (lf 199987) (lf 3936775) (lf 3936775)) (node (lf 86569) (lf 8455127409114136) (lf 86569) (lf 86569)) (node (lf 25416001708) (lf 14594346100788) (lf 25416001708) (lf 25416001708)) (node (lf 28625445) (lf 14315699587084) (lf 28625445) (lf 28625445))) (node (node (lf 23257750155) (lf 199017) (lf 23257750155) (lf 23257750155)) (node (lf 31859235493) (lf 23385365532) (lf 31859235493) (lf 31859235493)) (node (lf 54366919) (lf 27412983884) (lf 54366919) (lf 54366919)) (node (lf 65918635) (lf 8596414117465108) (lf 65918635) (lf 65918635))) (node (node (lf 7121154581) (lf 17480961031198) (lf 7121154581) (lf 7121154581)) (node (lf 5516420955041973266) (lf 8456640042919966) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 14918915599) (lf 14522669618212) (lf 14918915599) (lf 14918915599)) (node (lf 16593399697616) (lf 8597241167111206) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 25677344399) (lf 19359873040) (lf 25677344399) (lf 25677344399)) (node (lf 50687641) (lf 8953345766645800) (lf 50687641) (lf 50687641)) (node (lf 126687) (lf 16798749354088) (lf 126687) (lf 126687)) (node (lf 8989227831901374) (lf 16383202090044) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 4757210232804084740) (lf 199997) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 31317118601) (lf 12389939439640) (lf 31317118601) (lf 31317118601)) (node (lf 11197297448213534) (lf 17478939375668) (lf 11197297448213534) (lf 11197297448213534)) (node (lf 29151847) (lf 8175025209238540) (lf 29151847) (lf 29151847))) (node (node (lf 10615537167) (lf 209263) (lf 10615537167) (lf 10615537167)) (node (lf 16539151) (lf 16517668303900) (lf 16539151) (lf 16539151)) (node (lf 31325523593) (lf 15343537888264) (lf 31325523593) (lf 31325523593)) (node (lf 32408705709) (lf 15970874740756) (lf 32408705709) (lf 32408705709))) (node (node (lf 14592728181394) (lf 23396675630) (lf 14592728181394) (lf 14592728181394)) (node (lf 15719492147) (lf 25811283998) (lf 15719492147) (lf 15719492147)) (node (lf 32401366733) (lf 15348377609254) (lf 32401366733) (lf 32401366733)) (node (lf 16271059509) (lf 8390120662685734) (lf 16271059509) (lf 16271059509))) (node (node (lf 22051) (lf 7189451003418640) (lf 22051) (lf 22051)) (node (lf 8202769947) (lf 12530061700140) (lf 8202769947) (lf 8202769947)) (node (lf 113307) (lf 8595175556261896) (lf 113307) (lf 113307)) (lf 209815))))) (node (node (node (node (node (lf 5639) (lf 206089) (lf 5639) (lf 5639)) (node (lf 91811) (lf 8456225847008272) (lf 91811) (lf 91811)) (node (lf 25685227187) (lf 25814954028) (lf 25685227187) (lf 25685227187)) (node (lf 128723) (lf 14315698538504) (lf 128723) (lf 128723))) (node (node (lf 20573393543) (lf 205119) (lf 20573393543) (lf 20573393543)) (node (lf 15965644998792) (lf 12802255254552) (lf 15965644998792) (lf 15965644998792)) (node (lf 25954184863) (lf 25817575478) (lf 25954184863) (lf 25954184863)) (node (lf 64869095) (lf 8175712404011020) (lf 64869095) (lf 64869095))) (node (node (lf 27821153931) (lf 207221) (lf 27821153931) (lf 27821153931)) (node (lf 14910510631) (lf 32262643740) (lf 14910510631) (lf 14910510631)) (node (lf 31325522569) (lf 14522662278152) (lf 31325522569) (lf 31325522569)) (node (lf 16317982808236) (lf 6274247689784356) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 14430743) (lf 26219704372) (lf 14430743) (lf 14430743)) (node (lf 15719492133) (lf 8950870523287582) (lf 15719492133) (lf 15719492133)) (node (lf 32401365705) (lf 15972892725286) (lf 32401365705) (lf 32401365705)) (node (lf 32946899156) (lf 8315766725174314) (lf 32946899156) (lf 32946899156)))) (node (node (node (lf 83595) (lf 220445) (lf 83595) (lf 83595)) (node (lf 30783396517) (lf 14038132103184) (lf 30783396517) (lf 30783396517)) (node (lf 8809175004832922) (lf 12392892229678) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 58983) (lf 8175711867140104) (lf 58983) (lf 58983))) (node (node (lf 7048439726935172) (lf 216397) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8245123388097674) (lf 17475181277208) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 8950050334534814) (lf 25818626106) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 6489413298765205544) (lf 8314938333350926) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 7259959083474566) (lf 13422884311056) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 16380782793894) (lf 32243769372) (lf 16380782793894) (lf 16380782793894)) (node (lf 61710027) (lf 15346760174604) (lf 61710027) (lf 61710027)) (node (lf 32409231023) (lf 8175028430464036) (lf 32409231023) (lf 32409231023))) (node (node (lf 40185493) (lf 50415228) (lf 40185493) (lf 40185493)) (node (lf 47532693) (lf 7189454224644136) (lf 47532693) (lf 47532693)) (node (lf 23380213670980) (lf 16795916888106) (lf 23380213670980) (lf 23380213670980)) (node (lf 31779433) (lf 6697973865543730) (lf 31779433) (lf 31779433)))) (node (node (node (lf 39129733) (lf 197931) (lf 39129733) (lf 39129733)) (node (lf 23532490375) (lf 16513104885784) (lf 23532490375) (lf 23532490375)) (node (lf 11126790997698604) (lf 16516060864558) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 124611) (lf 5780426305054732) (lf 124611) (lf 124611))) (node (node (lf 7118946179815563) (lf 210267) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16013837) (lf 22580056092) (lf 16013837) (lf 16013837)) (node (lf 30789702341) (lf 27699245134) (lf 30789702341) (lf 30789702341)) (node (lf 29153899) (lf 6274108103346196) (lf 29153899) (lf 29153899))) (node (node (lf 27955371144) (lf 42790940) (lf 27955371144) (lf 27955371144)) (node (lf 20905765394448) (lf 11840987879454) (lf 20905765394448) (lf 20905765394448)) (node (lf 31867640517) (lf 16385203297294) (lf 31867640517) (lf 31867640517)) (node (lf 29679209) (lf 6274522836128806) (lf 29679209) (lf 29679209))) (node (node (lf 3899402765) (lf 10464719286288) (lf 3899402765) (lf 3899402765)) (node (lf 48064151) (lf 12804402738216) (lf 48064151) (lf 48064151)) (node (lf 60951) (lf 16797532219452) (lf 60951) (lf 60951)) (node (lf 130687) (lf 14319201844284) (lf 130687) (lf 130687)))) (node (node (node (lf 39654023) (lf 220469) (lf 39654023) (lf 39654023)) (node (lf 27546151) (lf 8455814603886616) (lf 27546151) (lf 27546151)) (node (lf 17062196791) (lf 13768086032436) (lf 17062196791) (lf 17062196791)) (node (lf 64344805) (lf 6626088192068620) (lf 64344805) (lf 64344805))) (node (node (lf 27560057477) (lf 199021) (lf 27560057477) (lf 27560057477)) (node (lf 16241060825228) (lf 16516862994460) (lf 16241060825228) (lf 16241060825228)) (node (lf 8106588688450694) (lf 17482429034574) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 15195216429) (lf 6626913899537428) (lf 15195216429) (lf 15195216429))) (node (node (lf 4974933053048890372) (lf 26216558632) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 25146779283) (lf 13218608606238) (lf 25146779283) (lf 25146779283)) (node (lf 28105873039) (lf 15349987703844) (lf 28105873039) (lf 28105873039)) (node (lf 30729779) (lf 8316453383075878) (lf 30729779) (lf 30729779))) (node (node (lf 7824008685366414) (lf 6344063994313744) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50680473) (lf 6556273498151980) (lf 50680473) (lf 50680473)) (node (lf 8670640303869078) (lf 5990982246471688) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 32830065) (lf 8390123615475772) (lf 32830065) (lf 32830065))))) (node (node (node (node (lf 34315) (lf 203021) (lf 34315) (lf 34315)) (node (lf 13566757381) (lf 8456638163871760) (lf 13566757381) (lf 13566757381)) (node (lf 25416263339) (lf 8458291189422124) (lf 25416263339) (lf 25416263339)) (node (lf 128667) (lf 14315966974984) (lf 128667) (lf 128667))) (node (node (lf 27022135943) (lf 198981) (lf 27022135943) (lf 27022135943)) (node (lf 5372024291182269986) (lf 25809711128) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34276212383) (lf 14043232376886) (lf 34276212383) (lf 34276212383)) (node (lf 62770887) (lf 8316587332369420) (lf 62770887) (lf 62770887))) (node (node (lf 23529857679) (lf 215971) (lf 23529857679) (lf 23529857679)) (node (lf 14910508559) (lf 16519547359260) (lf 14910508559) (lf 14910508559)) (node (lf 31329718921) (lf 15349711927304) (lf 31329718921) (lf 31329718921)) (node (lf 17074804303) (lf 8174203796737060) (lf 17074804303) (lf 17074804303))) (node (node (lf 41759383) (lf 24470417462) (lf 41759383) (lf 41759383)) (node (lf 10844766129637396) (lf 14589768017950) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 16520780028104) (lf 14523744937002) (lf 16520780028104) (lf 16520780028104)) (node (lf 16868812368052) (lf 8175716430542890) (lf 16868812368052) (lf 16868812368052)))) (node (node (node (lf 6836920372497540) (lf 198949) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 8033879178167428) (lf 16512033284112) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 96829) (lf 12530331184174) (lf 96829) (lf 96829)) (node (lf 118501) (lf 14319188212744) (lf 118501) (lf 118501))) (node (node (lf 3938827) (lf 215375) (lf 3938827) (lf 3938827)) (node (lf 11818533) (lf 12803044293660) (lf 11818533) (lf 11818533)) (node (lf 50691773) (lf 14593526114362) (lf 50691773) (lf 50691773)) (node (lf 31333388969) (lf 6626913094231054) (lf 31333388969) (lf 31333388969))) (node (node (lf 4464137) (lf 26212364312) (lf 4464137) (lf 4464137)) (node (lf 12343849) (lf 34124394524) (lf 12343849) (lf 12343849)) (node (lf 22825220474892) (lf 15349712975884) (lf 22825220474892) (lf 22825220474892)) (node (lf 34288279215) (lf 6909078220601380) (lf 34288279215) (lf 34288279215))) (node (node (lf 56963733) (lf 28505339988) (lf 56963733) (lf 56963733)) (node (lf 32932981413) (lf 6345166727175208) (lf 32932981413) (lf 32932981413)) (node (lf 32941388501) (lf 15972895871026) (lf 32941388501) (lf 32941388501)) (node (lf 33355323) (lf 8597929972496434) (lf 33355323) (lf 33355323)))) (node (node (node (lf 43326085) (lf 207147) (lf 43326085) (lf 43326085)) (node (lf 31052357287) (lf 5921852599843864) (lf 31052357287) (lf 31052357287)) (node (lf 25953662637) (lf 12531135441972) (lf 25953662637) (lf 25953662637)) (node (lf 117349) (lf 14313552095244) (lf 117349) (lf 117349))) (node (node (lf 10346570253) (lf 207763) (lf 10346570253) (lf 10346570253)) (node (lf 25412589221) (lf 25814915100) (lf 25412589221) (lf 25412589221)) (node (lf 8036632798268098) (lf 32262647920) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 62773995) (lf 8174064210298900) (lf 62773995) (lf 62773995))) (node (node (lf 39660179) (lf 11566791020574) (lf 39660179) (lf 39660179)) (node (lf 7933291059) (lf 6556271619103774) (lf 7933291059) (lf 7933291059)) (node (lf 8318658068976836) (lf 14525081352212) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 57965) (lf 8174478943081510) (lf 57965) (lf 57965))) (node (node (lf 8194894349) (lf 12388846811152) (lf 8194894349) (lf 8194894349)) (node (lf 64843431) (lf 17480560999464) (lf 64843431) (lf 64843431)) (node (lf 111303) (lf 16797532743742) (lf 111303) (lf 111303)) (node (lf 34291445439) (lf 14320007153724) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 43851399) (lf 220471) (lf 43851399) (lf 43851399)) (node (lf 14103628297) (lf 11840183621656) (lf 14103628297) (lf 14103628297)) (node (lf 8470158879) (lf 14180402895924) (lf 8470158879) (lf 8470158879)) (node (lf 62245573) (lf 6626363069977612) (lf 62245573) (lf 62245573))) (node (node (lf 14041896524426) (lf 207213) (lf 14041896524426) (lf 14041896524426)) (node (lf 12342823) (lf 12806265531420) (lf 12342823) (lf 12342823)) (node (lf 14112034313) (lf 17483234340948) (lf 14112034313) (lf 14112034313)) (node (lf 6561611424266754092) (lf 6909076073117716) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 28635900563) (lf 14041878648867) (lf 28635900563) (lf 28635900563)) (node (lf 8527424343074466) (lf 8457052359783454) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 32132402831) (lf 15972892200996) (lf 32132402831) (lf 32132402831)) (node (lf 65924851) (lf 8316590822030374) (lf 65924851) (lf 65924851))) (node (node (lf 15889) (lf 8947707548285968) (lf 15889) (lf 15889)) (node (lf 24474898584) (lf 13218343839788) (lf 24474898584) (lf 24474898584)) (node (lf 63051) (lf 8313150821636104) (lf 63051) (lf 63051)) (node (lf 199555) (lf 8601235755161704) (lf 199555) (lf 199555))))) (node (node (node (node (lf 75397) (lf 197903) (lf 75397) (lf 75397)) (node (lf 5263726380768838660) (lf 12801182561296) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 33738290859) (lf 16515792429100) (lf 33738290859) (lf 33738290859)) (node (lf 114383) (lf 8315212405953544) (lf 114383) (lf 114383))) (node (node (lf 27022135941) (lf 206149) (lf 27022135941) (lf 27022135941)) (node (lf 23533541003) (lf 14039206893592) (lf 23533541003) (lf 23533541003)) (node (lf 25684696735) (lf 16517133557814) (lf 25684696735) (lf 25684696735)) (node (lf 8671741968485542) (lf 8601223407130636) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 27824823947) (lf 213919) (lf 27824823947) (lf 27824823947)) (node (lf 25681548943) (lf 27411912732) (lf 25681548943) (lf 25681548943)) (node (lf 8177644761352328) (lf 29985148936) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 6597710796860988462) (lf 6626366291203108) (lf 6597710796860988462) (lf 6597710796860988462))) (node (node (lf 48049811) (lf 26222883898) (lf 48049811) (lf 48049811)) (node (lf 64318131) (lf 21238968350) (lf 64318131) (lf 64318131)) (node (lf 16520779501712) (lf 15349989276714) (lf 16520779501712) (lf 16520779501712)) (node (lf 31780407) (lf 8175853869497386) (lf 31780407) (lf 31780407)))) (node (node (node (lf 18092549) (lf 207141) (lf 18092549) (lf 18092549)) (node (lf 7394316839) (lf 17474107537424) (lf 7394316839) (lf 7394316839)) (node (lf 8202770973) (lf 8949635720180782) (lf 8202770973) (lf 8202770973)) (node (lf 117411) (lf 16383188458504) (lf 117411) (lf 117411))) (node (node (lf 40704651) (lf 212309) (lf 40704651) (lf 40704651)) (node (lf 8199099941) (lf 21238922268) (lf 8199099941) (lf 8199099941)) (node (lf 102083) (lf 17479744679994) (lf 102083) (lf 102083)) (node (lf 32407655081) (lf 8175712672446478) (lf 32407655081) (lf 32407655081))) (node (node (lf 8713) (lf 22591328284) (lf 8713) (lf 8713)) (node (lf 29646377) (lf 6555859302240286) (lf 29646377) (lf 29646377)) (node (lf 31863445189) (lf 15346492262414) (lf 31863445189) (lf 31863445189)) (node (lf 8953355324464302) (lf 8386821859342372) (lf 8953355324464302) (lf 8953355324464302))) (node (node (lf 15481371) (lf 34142485624) (lf 15481371) (lf 15481371)) (node (lf 8470160935) (lf 11979770059816) (lf 8470160935) (lf 8470160935)) (node (lf 32941386389) (lf 29985175612) (lf 32941386389) (lf 32941386389)) (node (lf 65922747) (lf 8598067411450930) (lf 65922747) (lf 65922747)))) (node (node (node (lf 51726981) (lf 203057) (lf 51726981) (lf 51726981)) (node (lf 8104385361822854) (lf 13215385795608) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 13219555535020) (lf 12806014399540) (lf 13219555535020) (lf 13219555535020)) (node (lf 27576869) (lf 6274107029604364) (lf 27576869) (lf 27576869))) (node (node (lf 4830535838627795972) (lf 202083) (lf 4830535838627795972) (lf 4830535838627795972)) (node (lf 31859235499) (lf 12530312829980) (lf 31859235499) (lf 31859235499)) (node (lf 8036632797480068) (lf 34141699192) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65920747) (lf 6626089265810452) (lf 65920747) (lf 65920747))) (node (node (lf 47003283) (lf 26213937182) (lf 47003283) (lf 47003283)) (node (lf 5514450355327091730) (lf 8948808938970142) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8318657665534092) (lf 16247765915668) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 32409244369) (lf 14317585458214) (lf 32409244369) (lf 32409244369))) (node (node (lf 10066995192540174) (lf 14038120544272) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 50687669) (lf 14591109146664) (lf 50687669) (lf 50687669)) (node (lf 126675) (lf 16248993536104) (lf 126675) (lf 126675)) (node (lf 17557085600958) (lf 8598481070491708) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 6977933276680327) (lf 219451) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31317118629) (lf 11977621527576) (lf 31317118629) (lf 31317118629)) (node (lf 11192967450090526) (lf 16516866170932) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 60132005) (lf 8315212942824460) (lf 60132005) (lf 60132005))) (node (node (lf 10607664651) (lf 203119) (lf 10607664651) (lf 10607664651)) (node (lf 16539175) (lf 24459111452) (lf 16539175) (lf 16539175)) (node (lf 31325523653) (lf 17486992439408) (lf 31325523653) (lf 31325523653)) (node (lf 31871310509) (lf 8597925945964564) (lf 31871310509) (lf 31871310509))) (node (node (lf 28635900549) (lf 23128240172) (lf 28635900549) (lf 28635900549)) (node (lf 92725) (lf 14044584515614) (lf 92725) (lf 92725)) (node (lf 8389164252630158) (lf 16797525927972) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 125557) (lf 8319477040074790) (lf 125557) (lf 125557))) (node (node (lf 12817) (lf 11564231970832) (lf 12817) (lf 12817)) (node (lf 8471737907) (lf 12392622745644) (lf 8471737907) (lf 8471737907)) (node (lf 113363) (lf 6273006981097480) (lf 113363) (lf 113363)) (lf 205711)))) (node (node (node (node (lf 75399) (lf 206101) (lf 75399) (lf 75399)) (node (lf 30781297317) (lf 25807616016) (lf 30781297317) (lf 30781297317)) (node (lf 25145726619) (lf 6556686083450926) (lf 25145726619) (lf 25145726619)) (node (lf 54885) (lf 8597237140579336) (lf 54885) (lf 54885))) (node (node (lf 27022144137) (lf 216393) (lf 27022144137) (lf 27022144137)) (node (lf 25144678027) (lf 16513107025944) (lf 25144678027) (lf 25144678027)) (node (lf 34275684015) (lf 17479207811126) (lf 34275684015) (lf 34275684015)) (node (lf 15194165801) (lf 6625951021549582) (lf 15194165801) (lf 15194165801))) (node (node (lf 6132957785691270) (lf 215423) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 32128196263) (lf 27680349212) (lf 32128196263) (lf 32128196263)) (node (lf 28089931) (lf 16797518587912) (lf 28089931) (lf 28089931)) (node (lf 34288819943) (lf 8315216164049956) (lf 34288819943) (lf 34288819943))) (node (node (lf 6414433838244998) (lf 26221279290) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32930883237) (lf 6345029288220712) (lf 32930883237) (lf 32930883237)) (node (lf 124627) (lf 15972893773866) (lf 124627) (lf 124627)) (node (lf 66973415) (lf 8319477576945706) (lf 66973415) (lf 66973415)))) (node (node (node (lf 9710085) (lf 202023) (lf 9710085) (lf 9710085)) (node (lf 5299825134215644166) (lf 12389920552984) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16793233965) (lf 17480562572334) (lf 16793233965) (lf 16793233965)) (node (lf 118435) (lf 5780013988191244) (lf 118435) (lf 118435))) (node (node (lf 44899979) (lf 221525) (lf 44899979) (lf 44899979)) (node (lf 14641550861) (lf 12392068042780) (lf 14641550861) (lf 14641550861)) (node (lf 5840188786643076100) (lf 26893940808) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 16042568028328) (lf 8175850111400974) (lf 16042568028328) (lf 16042568028328))) (node (node (lf 28089588361) (lf 26220194844) (lf 28089588361) (lf 28089588361)) (node (lf 29643281) (lf 11566111019038) (lf 29643281) (lf 29643281)) (node (lf 28105345677) (lf 14525079779342) (lf 28105345677) (lf 28105345677)) (node (lf 15195757161) (lf 15970878935076) (lf 15195757161) (lf 15195757161))) (node (node (lf 49102491) (lf 5921439209238544) (lf 49102491) (lf 49102491)) (node (lf 10915272581735446) (lf 8456641385097256) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 8600134121530516) (lf 16246165788732) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32827965) (lf 8389847395389490) (lf 32827965) (lf 32827965)))) (node (node (node (lf 10228231) (lf 202035) (lf 10228231) (lf 10228231)) (node (lf 10767909) (lf 10878109891608) (lf 10767909) (lf 10767909)) (node (lf 25819441324) (lf 16518491463732) (lf 25819441324) (lf 25819441324)) (node (lf 30722629) (lf 8174063136557068) (lf 30722629) (lf 30722629))) (node (node (lf 27552717451) (lf 201065) (lf 27552717451) (lf 27552717451)) (node (lf 31855037069) (lf 23386414108) (lf 31855037069) (lf 31855037069)) (node (lf 60658375) (lf 17482160599116) (lf 60658375) (lf 60658375)) (node (lf 61707947) (lf 6626364143719444) (lf 61707947) (lf 61707947))) (node (node (lf 11416121877) (lf 11842341328936) (lf 11416121877) (lf 11416121877)) (node (lf 5516420955310408722) (lf 12390743697438) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 22967089927238) (lf 15347303339044) (lf 22967089927238) (lf 22967089927238)) (node (lf 32408983760) (lf 6697972254930982) (lf 32408983760) (lf 32408983760))) (node (node (lf 15277104901262) (lf 17474107488272) (lf 15277104901262) (lf 15277104901262)) (node (lf 48059033) (lf 22581145640) (lf 48059033) (lf 48059033)) (node (lf 114327) (lf 16799286225004) (lf 114327) (lf 114327)) (node (lf 33356409) (lf 16795518953532) (lf 33356409) (lf 33356409)))) (node (node (node (lf 4758337232222555140) (lf 203069) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 44386953) (lf 13218607033368) (lf 44386953) (lf 44386953)) (node (lf 25954186927) (lf 13219151770678) (lf 25954186927) (lf 25954186927)) (node (lf 27577895) (lf 8315762698642444) (lf 27577895) (lf 27577895))) (node (node (lf 4865508142411944966) (lf 218023) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 29130287) (lf 24995984412) (lf 29130287) (lf 29130287)) (node (lf 29180138181) (lf 15344343197704) (lf 29180138181) (lf 29180138181)) (node (lf 16524545476812) (lf 16795508467732) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 7471476828873860) (lf 26218131502) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 7126927893) (lf 25811286046) (lf 7126927893) (lf 7126927893)) (node (lf 28105874065) (lf 14525086070822) (lf 28105874065) (lf 28105874065)) (node (lf 16807930421) (lf 6626916852327466) (lf 16807930421) (lf 16807930421))) (node (node (lf 26147) (lf 8456088408053776) (lf 26147) (lf 26147)) (node (lf 16524801579) (lf 12530062748716) (lf 16524801579) (lf 16524801579)) (node (lf 114379) (lf 5851894024521736) (lf 114379) (lf 114379)) (lf 220075))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7078cfe844851270d84ba1bb84028458dca71ba0ba1198c623278ce233b8cea1549c6a7189c721648d8e2598ece7128c5a20491aa7178fe61db907a11e60bb1bba116156850271984e67078cfe844851270d84ba100809e11180a66f59bf6165858e1c1829a71a9c4a71c8daa1548812717876e3c4847a3b2908282e86bd372c6ee845855a1399c1e844851270d84ba1008db6153863618c9be671780c21db847641d907a3f78fe644791ba3f890ba46a8dca119806202780ae0299bd67189bf605789660a68021372c50271984e67078cfe1449c3612e8c9e3388cee33a9c6a7189c723a689663b38d4631686be3be8dca0028985845c55a100802a05c84666f58ce21659c69844c51270d959e1398d85843cdda842ca562968db2718559f17686ee100959e71784e61409c1e17d85f271b9be636d817e155854e204843e1689c4a1bd86fa6fd9c72169a0e37199a2a68b9c6a8388e9a84260e324189020a48ec6399823e31d8d1a036a0e23c6610b71a9c4a3b18f8266860e32d88b722f38a2a25b80e22b78d1e273559f17b84e670745131bb84021449bf6029a0e21198c665679ff1841c56a164974f5d39c29567c2a61bb959d840cd9214760ff1e19c5d838c4ba156a0e270a84e61408d86719a0d6423a0fb3f790a683dcea21a160d7156a0d583cdc2a36185e21e89c5d836dc2a15684ba83660e31449bf60a980a61bb8402838959e1b660e31699c6a15682a602984ba100883214d9c5e8388c8e01780b613985027079c6617b8cfe3a6847e83bc686839d07648990a5838c2a602986ee1009ff2567c7be0bc45131bb851270a959e167843e839559f1bb84025678c623198cea71c8712712881e1b9804a154559f1bb8402119802a00b959e1b98c82154559f10086ee119a0d20279bd62079c4a0e7871271ca0ea1ed959d834c09e6f5802a100858e1659c4a71aa0a3207a0a1144c6ee100a0e2144a063159856a6f59c6a0278ce211945131bba0d21daa0e21409c6614484e63619c1e12e840283b8c663388cee111a0621b89c6a7188a560128d923a68a5a1479bd642381da3f78256429868983bc6ee83a9c723298cfe100846600b806202780ae1b89bd67188c82259a0722958a5a3839c6983ac40233a8eda119802e1b860e314484ba1bb855a10f84e61409c1e3619c6633fa0ea71a8d923288e9a147908e3f791ba4738d468078ef683860eb1bb85ba839dc4a1c4a0e371ca0df3b68f11834c51212ea0d2156a0db13985027078d867198cfe11e907a3f99092835e0ca1479bd636485be71a60d31bba0cf14484ba10084e61409c1e3619c6633f847a41e8fe6424a0ca6f5809e1198ce271a8d9215a851d832c1621598519831d07a830d22a42460bf0a686ad82ecfee43060b711ea0b382586ad15ec39e058857a222851a82790f582bc96a02b8cee26960ab2d18b4a718a0a725a80ae33b89a9828cdaa154503f3fd903d827d226423609b11e86b2825d07a48a90b92acc03a1534aa72ac8bf22a960934679025823d212449608b3b686e5821c40202b8cee117608302781d181fd1d681ed212419607732e807e10c52e35f992e21bf9c0e119845a14084e64b79c65602cdbe06285515f4c2a63b6881e1b9574f2079c494b9c17e34c92e21198c62338854e71a86363a68eba60752df5f49c1e34c84ce5d397e633f85da4b792e24b9802e018809e02b80a66f58e127189bf632aa07270a86366026073058a06e3f79076423847a146876a1a787ea1b69c3581bd01644781b20b18985602dc6e3a38ec2607574f133974e1f098095f4dc1e4b897d2361a06b17c85f66f99c6e05fa06736d854d818cc9e3389c6a3648e9a147a05f376908e48991cd4fec6da1b7802e3198465384dbd66f9828609693f9382ce0a3188e11816c3fa030860a11f424f3348d71092c24a00e824d815ceda1cf8f19814dc0e712870a6fd4e8b3a2a0517f7d4225158efe5194e8b3a28e827f760533a29fe17f9cf4e81453c702f8cfe11f4e970ea93c53a2ce963a29fe5814ce963de99e5813c18a3085c1705f8daa1555c133488d9e39d57cf15887f65f3513f47f913d361dc1e1779c29360cd863178d816fec4ce12f9c116fadbea6fe86fe7055beb1c187026fa604b28289ee2f3604736e854d3b7cbce3088ede3268f663d26043215a03f3dc8f6e3264a370de805d28aca362e78a2936cc96a2dc8ce626b4daf36c8dae3084d5348b916d353cd5230e8d4d80eca3a2974f9f30c8bce3e78c213ffcffe459603730b89ba2908af62b960333da8fb180bca422a7602b1f39679809dc1a17b9c4139ccdb61554e6f39c8c7239b60230db8866201484b20a818615448472128c1e211601f3648dd5806c32a0dd83cd805c64212d60133338d71803c37e0f0600b1a7877d801cbc22e8813e28b60034c3930a3265fff0d981321f5417771b8e8671a416f05b81763085ffb3228c6202984657fdc3fa18487f21475ff30a986e17fbc3f210a5feb02681d5) (ReplayFast.packedGroup 6 0x1a8a08a16985ba70d9c2a1fd9c4946ac6ee1aa840214984620299bf60279bd6018802e384855a4b79c62259976614487ea32f87061c49c3671286da16785ba83c9c2a71aa0720588a5a148a09e81b4527384855a1aa97661448402338852670a91aa6f585b671287f684a9c3546ace1215686aa338852670a8cd67199c6a3a68cea71ca0721148c9e31786ee4b79c622599766100807a0588a5a37691ce4758fde3fa908e449852226185da3618b462d284ae6fd803e0c04e131aa86ee100845a1158ce20279c6a6078e111aad59e5d985121fa86ee10086aa33a846600b80a68229bf670d86f671291aa70a880271792e325788ad46ac4025d985121fa86ee33a846600ba08a70d80a66fd809e6f580ae00a855236a9c6a16592e11aac502719959e5d985121009c721aa9c368449c4a84a871270a9ffa6fd46ab1409c6632984e67078cfe56784ba5d985121bb84021aa869e1c19bf602984663388cee71a9c622599ffa70a8d86364847a316907a48a91a97fec6ee7fe80a65d985121fa8402154817284592e5844d59e5d985121fa86ee4fe86ee567976614487ea1ed88a94fec4024fe559f12e976614487ea1bb8402156959e70aa11270d84e61409c1e3619c6633fa12a71285b616e9bd671a81623648ca23a6a0c6148876a42386de3f78eda46e91ce71c8d463bda01d84ac7ea1bb87f271787861b786da3b682a671c87126fd61135679c2a1569766144869e1fd9c4a16d85ba6f59c6a0588d92831610b27489a9831dc2a12e84e61409c1e3619c6633f847a8318521567c43a15684ba5d98512169859e1689c6a7129bd621aa11270d86f656786fa1a79bf671c84e6140a10a7079c6633f847a3288e9a4228de23fecffa47861135d9851212e87ea1bb840284a82a66fd871271c8eda13985021b79c1e719876a1e1a11184ad76614484ba1fa86ee10086da1da84e614087867079c66844dc5e33f8e9a17ba131833d22641d57670fd9c1e13983fa70a86ee10097661498ce216984595d9c3fe70d83fa70a8402156a0d211545271a88e125d99c71144c6ee1008512149855a1168456338809e71a981f1659bd5149c6ee14484021498ce2116846216e80a67129bf61c486f671ca0de70d45271bb85124b79c62259840271a86a271c8cb281c8e125d99c2a6078462018809e0299bd66fd8162296a06e8278525607c5121a89c72384976670aa07271a8cb21bb92de71884023198cd67198e9a6079bd616d9c4a1be87123e19c366fda01e7fc91ce83c8fde423a0d5607c162296a05e14952df10080ae33b8461384c6a271c9c6a1bb8402821845a1159c623178cd6009809e0299c666f58aa66fd8e9a296981e38487064b78eba70d878a80560731a89c7271a86ee1008d8a3638d9271b9c2a5d9a0861159c6200a809e1539bd62a986362968e115d9dc6a1bb840216785a27129bd61be871270d9bf602982a61188c663358cee7fc86e67199c622a9878a1e1852a2969c1e5d99c5d1a8dc6a1bb840233a845a118802e00d806202780ae0299bd67188aa66fd8a5a81586a23628d8e3649c6e70a859e71286f670d8eda82286e2326883214a878a3429c5e7079c665d9c4ce17b9765815dc6a3fdce7a3a681767198dcb3428d751a8dc6a32d8a5a2598cea37691d64778fea3fd912640989862d182c606c816270a859e71286f68159c35144e1121449c3612e86ee13985027079c6633f8dca81c843e10ea0ce16785a61689c4a71a86f61be8ca23a69bf671c86a284a80162598c5611f9c6241d8db23f78a564738dd91a8c6a284c612b1409c6671a8e9a1399c1e33f84ba84aa13383b847984bcfde848612b1409c6671a8e9a32884e67078cfe12e876e717a1223f790764698c5a3628d8e71ba12611f80c26f96127140840205f862e8388555848d0a61a160cf81c8dca1409c661399c1e33fa1121449c3612e9c2a836a0d61a890923f9907a11f80168339c6a32891b5833c4e670785027198cfe12ea11281c9c2a83590923f9907a11f801600380024258fea46b908e3f7851270da0da1a8843e37286ee16e85be7129bd61bd86fa6fd9c72833a11f718a11b2dc8f21833d0a64058caa3168d8a82ea0ce09a81ad833ca5637f60bb39e868581ccdca1409c661399c1e33fa1121449c3612e86ee100a0ba00a802e018809e02b84460299bd67189bf62598caa1bd87067129c728469c2a833a0ca81c86a24258a562968fea71a91ae3168d8a383611b0a69c6232a896633f92e236a855238388122959c5e1db847a41d907a3f78fe644790ba26186be2d18eca3c652e37189bd671a8aa629692e182ecdca1409c661399c1e33fa1121449c3612e86ee10084663188c9e3388cee33a9c6a7189c723a689663b386fa71291b670a92e605c855207488120959c5e1a2876e42b847a818cfea41f52e7100846633b9c623389c6a6f58aa629692e638451b78408d924288c5a3fe91b5372c6ee100855a372a06270a4dcb156850271984e6)) (q (ReplayFast.packedGroup 6 0x2781721198c62338854e71a86323a68eba5fa520314984e670783f614487521d39c726fd8ece0a686b946edbd671981aa14492e65f680a62049bf671291b30e795993fbd20214984e670790f61db9c5e224850271983f606a84ba144843e10e859e16985a210d9c4a71a9bd63a68ca23fb9bf684885da57285f217d853614e9be671ba0e271c8ece3e186ba3c182962d1830143dc892149850271984e67078cfe0fd81aa12e851210086b282f86ae3108c523b39bf60049c7202987621208cea119907616985a23f79c6a6f591ce3a6a10d224c5261409c661399c1e33f83f612e90ba3f9907a2249c5e17b876e11e489314984ba1399c1e1409c6633f90ba3f9907a40c90b63f791ce46e81aa144840222495ca17c85f62049be671b9c4a05f8db6153843e16985a210d9c6a6f58e9a3288d4a2748fee6fda12671c8f863788a56296a0ae7184fef43d839e222489314984ba1399c1e1409c6633f90ba3f9907a40c90b63f781aa144889271c87525f285a671a8e9a84843bb0ee823d224c5261399c1e42e8fe641e83f612e85027198cfe11f80c26f9817e00590324308fee46c90b63f791ce43d90a606a85121008ca63b38c5a362854e16785a61689c4a71a9bd63e18e9a2248de2066868940cc3f6176847a11f876e0309c5e18b9be506ac52612e8512100855a06a8c623358ce233a9c6671a9c72165856a1649bd670a9c4a05c854e15485da1faa1062049c3671783fe3b384e67078cfe1dba09906ac55a10081aa712858e6f5809e11990321d49c7140cc55a06a9c4a1649c6a1589c2a36a84021639bd6027846605c85521faa13e718a14a149851232f84e614087261d39c1e28a9c366fd83f682a8ece0a686ba42d8fde40c92020b388863c1614b020874e6fd613f0278a9607841ab156840206a806244041ab156840206a9c6a165a13d851cdba308614348491d506ac55a10081aa84fdbd60279101845c09e834c40244060b7839869182cc2626f950172d18b4a7188a8f25a86ab2a589ad121c96632f8b4a26141ab156a1326fd852612e8512100856670a8daa1aa9c721d784668458e0e834854e1548a5670d85da1fa88120ff829a717848606a825a6f986361899c6e7078d061dba0b506ae1326fd875e144839206a44870ff85da003815e6f986361899c6e7078d061dba0b212141ab0a683fe06a8a8e4058b463f78f1e42d8eca1ae613310080a61d684651aac55a1599c2a1008daa1aa91031d084652a3c2ce06a9036484901d29bca8e29b8c211aac56670a855a144840200a80ae83485527189c361fa896632f8b4a0ff8ece0a686ba42d8fde40c911e0b381a22614527100852615686aa117845a0279bd616390031d09c491aac5263389c6a16585926f59c4a1a8c74281545271aa9c4a1a89c7214980620279bd602b9c620299bf63df9001412d22642d50030e785122258b4a43f91023fa8fee40d90220b3801a83c4ff74009049149c6aa71286a271c8512100a1326fd852671a8cb23e18e9e850872670d83fe3b3829a84f8fde42d86ba1fd9c2a851845e1689bd60e78072225920e4418ffa3fd6147335844e3b1982d850c40211898ee3358ec5483cf060b3903e4834ff7149a1326fd86a271c8b462d29c6225a8ff584fc6a271c86aa712852671a8f8632ca1326fd851247392023c18b462d29c6225a8cee3fdc9ae2958ff5149e1326fd86aa71286a271c85121008ce21178462169872670a852670d83fa1fd8ece0a686ba83590be484909581ccf06295a07184ecd8e33e8dd631691ce48991a584cc4021d392de1188cd63389c6628a8ec684c613718f9c5d84cdc6a3a6874e14498ca5df8d4263a57535d48e0a3098b8584ac63a6f961133458d7583cc26a06960732d18b4a26b9c6181bc96a26b605f03a8bcd3fdc6a271c86aa7129c6a3e18cb23fd8de144ac9662618f0644a91f648257e737591ab1a1976647446ab1d086a271c85124b79c6232f91aa3358ce27199c6a3a6a0566f58aa629697e61679c2a14986a9815c40202785b611546ab36483fa0588a5a1aa51ab1a89c724b79c6232f8966100845a118859e16d85ba01880a670a85266f59c6a6fd83fa0588d922968b4a1488986423922644746a31008cea1a891aa712875e16784597fec0de12b581f406976748a90a9572c5da10085f617c9c6e6f9817e39c559f12984aa00e8c7215551ab1a88e121688cea169840246a9bd671a851202b844a0299c622a99bf6296839e5724e1333a840238446a333a84021a88e131d484591a8ccea10086a238485d202791ab1d48461384dc2a1a89c6a3648cea81585260fe875e16d92de6f59c620588a5a32d86ab81785211a8dc2a33a840216e9c4a1a887ea1fd9c361cfa08a00b84611a8c7521a8452770a8d8617985260379be51a8c5be6f585ba7129c2a0fe8cea144840211880260299bf615e852770a84021768d8617a84ae3489c6d144c4021bb976614487ea1aa8e121568526118802e46a9c72) (ReplayFast.packedGroup 6 0x707852612e889270a83fa36185027198cfe46b90923f9907a11e876e717a05a6f9908e3f790a606a92e319191b546bdc1e14985027198cfe2248d8670a81aa12e851246b95aa1fa87f62009c4a71787424b855ab0fe851e1468c52003801a11fa0961ae51af2249c2a0fea0d646b87f60589c4a16d9bd5506c3fa41d908e11f800e14852f709a9bd5406d22a406510300880726fd44433e19c71005d1021109c36005804a00a88923619c1e70a83fa14984ba10085021c99c661198cfe319847a1da86e1440c44270d8016056802a2248d8670a83fa06a840241e8fe642485223649c6a33887261194443005815a00a88923619c2a0fe81aa100844241e8fe6424851a14887f63649c4a71a8ce2440444305692f611088923619c1e70a83fa06a852612e847a816876e6f99c5e14086467199c6e3a38d96148900384b908d005dc1e14990022248d86056801670d91ae4248fe641e908e3f790a61109c1e70a83fa06a852612e847a816876e6f99c5e140864671991b771b8e8e1a151af2249c2a0fe81aa83585221fd8d9271285ba71a401705688923619c1e70a83fa06a852612e91b64bd801671a85d2364816a1489be6425a06281640174bd91b6712852610d843e110815a01288923619c1e70a83fa06a84ba1009a2a68b940611e847e816876a0059be61b686e205e87ea3db88523208eca3b6851a1919c724259c6e3fa8d9646b8c5a3298cbe7199c6229ba0ae35b8dfd501c52610d889270a83fa100907a3f9909256a52f7707900214951b7149815a01288923619c2a0fe81aa16e9c6a36485224248fe641e91b61daa0c546dc5ba71a852610d88923619c1e70a81aa12e84021b686e21fa8eca3b69c7232c90020fe847e00591b5110c15a01288923619c1e70a83fa06a8526144840211084364bd85027198cfe501941a71285ba71a8d92328852283190961da8fea1b891ae3b28c59506d406149844210d804a2248d8670a83fa100941a56ae0d61fa87f283f86d9506c5261409c662248d86144844210d81aa12e908e3f790a682e8ea2611540770785261409c6633f844210d843e05680522248d8670a83fa06a84ba144840270d92ea71287f660f851a0e1a042424909631d8fe63fa907a42f847e00486ba4fdcece3c49c714bac5261409c6610d88923619c2a0fe81aa12e851216d85ba6f59c6a3648e9a32885224238fde42991ce1a28dda06695a9494c91239944437078526110900333f8502719473b3e19c69110c15a2249c2a0fe81aa36184421fa851a4248fe641e85125f29c1e14984ba8169be605a874e6fd90026f5889270a83fa1448579110c89236184426f981aa098828e4fd44432249c2a06a85125f2816a6f5844271297ce70d873a6fd839e565444314981aa14497ca110a1326fd839256551bb06a85125f2889270a87421c99c4a5f39c3543dc5fe1a1489306a852612e840213985027079c660fd8cfe22487ea57290f636d92521689bd646e855618d9be6030825a11f92e741d9226429868146ed25216890f636d91ba14984e6707852e05f95cd494d0f636d91ba22487ea149850271981aa100855200a81724b950f714984e670783f61409c6606a9c6e3a390f610d87421d487267129c7270d8ca63b391ba36a9c6a3ae8f864baa13946ec74271288921c99c361fb9c5e1d39bf60a6852610d87ea1409c661399c1e33f83f606a84ba100854a154903218b815a05c907a6f982866f58fe6030825a49480723f8802143dc5261409c6671b8e8e22487ea06a851210090f65fa8eba3388daa119802a15450f714985027199c6e3a384e670788921fa95ca144859e16985a27129c6a81a8eba6f590f670d87ee717862e6f991b30a1825a50750f714985027198e8e36387ea14985027198ca206a84ba144840262f97e61ed8f861b78eda71c489314984e6707889270d872643d91b246e85a681a51b3149889270d872643d85027199c6e3a3851246c85a614a8eba62951b3149850271990f671b8e8e2249c361c981aa14484025f697ea2078eba7128ce2119809e0299bd646c9bf543dc89270d8726149850271984e67078cfe0fd81aa12e8db643d9be603085f211f90763f790a6501941a1a18e7a3a69c6a826cce2380541b6f98512168852a6f582860969419501d1ba16895cd43dcdb61c985261399c1e144840205f86361538e7216888326f59c5e17b8fef0a4826a5014893224920214984ba1399c1e1409c6633f8fee3f7907640c91ba169a06a36d85a243d95cd81ac5261409c6671a8e9a1399c1e1449c6e3ae85f661155cf6f585126f9828609685f250150f714984e6707889248084ba1409c6633f8fee3f7907640c91ba1698ec6149850271984e6707889248084ba33f8fee3f7907640c91ba1699c6a3a6859e71285a210f90f61db9c5e14495ce8499c723e198ed573dbd67129bf60e795cd46ec1aa144840281a97c93fbc89248085261399c1e43d876e717850271981aa14484023fb91ba))) (q (q (ReplayFast.packedGroup 6 0x3278f1106cc01670383f2217858206c9c721cb8eda1a69c6a32e842610aa0520219c623398b723c6469b1038eda1e3872e0059c0e0fc9a2a68b8cda0aa842210aa0523318cae7fc9c62719879225a80aa2dca04a26a42ab33680167038062021807e01d9c626fd9bd625a8b721aa41b30fc8cc21c38425031dc1e1a6840e0059c0e0fc907642392ea0aa86ee1ca87221cb9bf67129c7201f8582108906648491d637181b270a93f61ff87f21fe873a3df801670383f201f842241a91f64828cc26898dde1488c4a3148d9a11e847e3c080c63cb877e2f990d248b9191377c0167038cc20fc800e058847e6f58c4e33f8f067198b4a3329c6202890151cec0167038cc21609c6a3e18e9e80741b30059c0e0fc9c4a160807e108906648491d633081b236d8daa1ce95c906cc01670383f2712858201f84224199212407906248a90aa3779bd60e781a66f9817e1548556175863671b8d061a1847e3a3800e7198cca06c4ddf0059c0e0fc858201f842241a91f6482906648491d6418922a42a8cc205c855215585b271a8f8657286366f980c21a0847e0958c4a3138dde3c18a562d281d60289c61572dc6a71b81764bdcd8e37541a7057825a0694dc70059c0e0fc85826fd807e108906648490fe418922a42a9c724239c1e68a87ea26b93f671a9c2a36a8dc63378cca718850e1a1888a2d28e7a0e79bd616c97514bad10a4239076103801670383f21da92ea1e1847633d8c3a3128d06717800200380c271b9be64bd842a148906270a922a36d863605f90aa15587ea1a188f239e8f8e39952f71038016703855a16185821579bd67129c2a05c881e18d85450aadc1e103801670382aa1b686e23198c823b69c7257280167038cc21fa908e0fc93f670a881e712870e1099062419922a48490aa43f86861a089ae39e9c6a38085b24bd53f74239076147851a312800e11f4dc71fa86862228e7a0e78e0216c9bd526bc7ea0059c0e0fca10270a881e7128f8622342ab4239c1e103801670383f2012802e01682960ab82aa0a99bf601f8dc64fd86de3198c823b28ee63b88eda71c8cc21c5842e419906a48491f6475903a48295ce59a85525a29c4a16b9c6a26b8f7a3c149af0059c0e3309a2a68b8b462d29c6226a89ae8128a567198e9a376568b0059c0e1c58cc25a29c6a3e1a072377568b0059c0e1c5807e68a9a2e16c9bd60e782ce2d18b4a7188a6e26b566b0059c0e01f83f21c58cc210b906a47d920a40e908e41d9c2a506851e1488d0600381620599c6e11d9bd66f9966a5a29c4a17290163c188760b3568b0059c0e01f83f21c58cc210b906648491d61709c6a3a78f7a807566b68b97ca1919c5e23283c25a255cf0059c0e156855e1549c294fdc01670393f6572c582157974d4fdc7ea0059c0e6fd807e0fc851e70a881e712a052108906648490fe0e58889371c01670382a66fd807e00b804a423907670783f230f8c4a11e847e00380c26f993f61fa940670a881e712a052160842e418906648a921242a90fe1a18682222888e095839e6f58dc607485b271a54070fc855e14653f730f8d8a0059c0e0a99bf601f82aa0ab804a10383f268b86de3198c763b98ee23b69c721c5842e418906648a921242a901e4fd9c6a501850e5d7977206c9c2a3659c6e1919c5e23283c259a53f73628d924fd95ab1559c29501c01670387163629a2a68b94061559c2a3659c6e3a98e6a2b78bce35ca04a2f49c622d29841501c016703807e0fc8c3e10b9066484901e418922a42a8d8a68b81b270a8d961579c6e146864671788ca2338fae0f096c506cc016703807e15485b215685ae6f59c4a0e781b21a18a5639e8dfd4fdcd923639c2a18d9c6d4bac01670383f21da878a70784be11e478f1cb878e0aa86e14b8ce7a35d52032f48bcd46eccca35d51af02a8b720c051033268dea35d4fef3f99c613fac0ea12c4fe70059c0e1bf87026fd9c723f7c0aa36c45271bb84060059c0e712a0521bc870e70d9c721e28eda7fc401714984e60054893148801e316451348491c106ac3860e0805d005c52612e81aa2249c2a7078d861409c6633f801683e9419005cfde1c981aa14480165f785123f7872600581aa149850271987b65fba0ea3d39c71315c3fa1fc8579005c89270a8d9671b8d9271a8c563f79c1e14985027198cfe36183fa12e85ba16f9c4a6f581623fa801671786466f980c2816907a5018fe60a582a63f89101005c52610e8fde1c99c1e1409c6633f80162248d8670a83fa12e851210087f2835a0da15e90921da9bf63f982a67fc907a323847e02d805d3fadbd63f787262248d861448fed3f7dc1e70d852612e889270a83fa36185027198cfe46b90923f9907a11e876e717a05a6f9908e3f790a606a91ba4b8852610d843e2248d8670a83fa70784ba1409c6633f9c3646b90923f9907a11f801200390963fa90be14492ea71287f61ae8eca4fd51bb46b90963fa90be2248d8606a851256a97ca46e87ea48055ab) (ReplayFast.packedGroup 6 0x48986465069c6d3fbc8ae70a80161579c0d22bc0c670d8016703840a18c9c6e341903241d9226473905e22b8586160858a6f59c4a71a88125f348af71b80c670d801670383f210986ee1bc9c4a204895e22b9c6a05d8cba3638dda10a8a560218fed22bc5ae22b44270059c0e0fc84221098062021807e01d8cba3309c626fd9bd671a9c722a58db15f3cdaa05c85b215457cb190a0b15d9d766418575334597515dcccda383575f0059c0e68a9a2e5d7473b0618c21079c40e1ce41df077802a079575f3318cba7189c6a02a8a6e36c4ab33488db62ac84b55d4c0de12d574f3398f11506cd9650656c771b9be656acd961858166148520b030860a0fc96c611f8c3a312842648295a95b1c3f241d907a489922a41790921098c3e56a56970fa94855a2c3ea51d566b0f9939956ac1661828521506c60e34194194bdc0ea12b52eb2598a5a26152e3308816e29c81e1482e09e4174ddf009823d371c40e1cb8eda1b84d9b467912d2dae0ce41749af3328e06224cc7235d47ff07886d729d8a9a30846cb55683da51f46ab02682f11a6cf92389451b39f92f506cc9c201740c7103801670383f268a9a2e03184ba12f84da7079c661e28d1612c803a00f80e606c86da1ba86ee1ca872e3198c823b89bf671c95ce01f8cc210c906e35f919e274a04a44b9c62080c9662d2898106cc01670380c612f9c1e12e878a10384da7198d1612c80de6f980e603a804600f84aa17683f268a9a2e1fa81b21b886ee1ca87221cb9bf67129c7201f8cc2080858270a8432150905e4198c9a4899212332908e43f89ae71a42030fc855e059851a4259212419843106ccc663b886ca2f387de2f68d7d031c40e0059c0e0fc80c61e282021fa87fe1768d9a70a855e06c86aa37784b271284f61c8869a2099c663718c8e3b286d63b69c722da905e489908e4699406224816671b86426f94b6b0059c0e0fc9a2a68b842610a8716018808601d9bf60179c626f5816e2da8301371c016703855e176840e0fc9ff23719bf671b807e190842a6f9905e059922642385191aac0167038c763488d1671b9c6632b8dc506cc7ea68a9a2e009803e03a80e603781b26f98ee23b686ca2f386aa71c4d9b03182021ff85da0059c0e18a881e71b9c4a1608d9a39e81763a39c6633291b313da1111ffc7ea1e2840e0059c0e1ff81b212984b613d8d227199c6e32b8e8e3719c2a20788327129c5e16085fe3664dc7103801670383f215785ea365851e4259212419842610a86ee01f9ff26fd41b31fa878a1038016703802600e803e03786e26f986ee1c8872e7129c7206c905e4189066489922a484908e42a90fe3719c2a17990170599405371c016703858220c9c5e17e89ae1a09c6a095825a6f585b207447ff1fa878a1039a2a68b8c761b58ee23b686ca12d9c7200980ea03980de2f39be61aa9c2a207883220f852671783ce17e83aa5a546ab0059c0e33083f2179855e059851a425921241984261c59bf60d782f1080c0c61e2840e0059c0e0fc86aa1ff8dc63c095ce1559c2a4058c763b28eda12d84aa71c803e02d80de13d8cc21b69be671986ee1c887c20598426712905e418922648a908e40b91a642a940622487f271b9c5e82e894a39a83a62ad8201405c7fe103878a3c095ce1aa86de1ba872200f9c4a12984b613d8d227199c6e3a38d993c0c40e31c8c8212d803e1ba4dc703187fe1e286aa10391b23c0803e037848e1b686ea6f987223198c8271295ce06c905e489908e4059c2a37192e236651b303187fe1e286aa1038c7231d8d2234595ce1b79c6e71987223a38d9a7125017059878d3c0c0c61e286aa103801670383f212c84f67198dc670a855e3779c4a1c886de1b68eda0a99c726fd807e1c58422418922a42aa0f5224cd9633e8891377c016703855e1e2840e06c905e489908e1e381666f9a01618e9c6e7178d967fd4dc771980c61ff878a1aa8016703862a1899c6e3a38dc671285823664dc77199c6e3a39be6103801670387221b786da3208eda0a9855271c9bf616b85aa1c58eba46c9bd5366c1b2361d0625d986851ffc78a1aa840e0059c0e00e804a05686da1ba872a1c88c766fd9c4a12d807e16081b241790664899212423901e1e39c2a18981726f99bd61fec39e069478f0059c0e16083f2148940636587f284d9c6d1aac40e17686aa1cec03a01284b631d86e91aac5da10386aa12d803e03786ea6f98c8217995a91aac5da31c8d221559c6e17a9c29031c40e70780c617685f236185f617b9be671b9c5e05f8db620c8555031dc1e103801670383f268a9a2e031922641781b271287221aa869a10a80620008006021807e01d9c626fd9bd625a82a60bc83020d7834e2da873a3198ee63b8816e2f3805e27080e22698a7230888220e286da1e183c91cec2a6103801670383f27fc86e61da87ea207847670a907a83085191a6c7220059c0e3309c723b686991aac40e0059c0e1568586157858a6f59c2a71a8172828469b)) (q (ReplayFast.packedGroup 6 0x1c09c7205d88ae34584f63338d765f28ebd22bc0167039c6a32e80c670d870271c86fe6fd86a60fc9c661368e9a22b921241990be470842a018800a02186be7188c4e25a8ce62dca10a35248af71a9c663a6801670384da17690ae1a1447b0319c360059c0e1c09c721a9841e71785da0fc876e12f89ee7198cae33f8a0a11e921241d907a475922648a905e42e842a00280860aa86be7189c6a3148fe63a688ad27bc0c670d841e717876e0059c0e1bc9c4a1c09c721bf9bf61bb817609585da68a9a2e33389ee71a8f223c48b6e3b5826a6f585c2026816e07449ef12f8cba3a78a0a1a1921242b46830059c0e12f80c670d841e717876e1a985da0fc8426417922641d90b611d80121ab441b412905d07fd06a10c41771a9841e71785da0319c360059c0e0fc81fe6f9841a70786421899c6e70a8d96147909248a90aa1a0868e12e84da39e8175106c76e12f868242b92121068a0923bcce684641777198176206cd1646e41ff176801670381fe1a0868e12e84be1368e7a7079c663458e9e46e9c6907fc81a1a9841e71785da0059c0e42b90a64849226419902e442842612e84be1369c1e719840634583aa23d88ee3e4876a71b84b218a80b670a816607f481b1a9841e71785da0319c360059c0e1c09c720ea881a4299226423910a23d88ee3e4876e71b9c1e18a901670a481b176801670386821a384ba12f84da39e8e927079c6671b8d22200ccce35d46a71079c5e17680c670d801670388021fb9c2a71286a618a862671b9be62069bd60a1858609689ee12e84da7198d16311817636c8ede229868e3af90a60ea8f9250792261a7910a23e4edf1079c5e0319c362009c2a1a9862a189881a0a180167039bd61619be609689ee12e84da7198d163119c6a32e817601d87ee71287ea17683f21a390ae484906610c86ee22c4e97334a04a35f4db33af93fd311dbe671780c670d880270a840a1fb9c4a1fa9a2e36a85ae212855200e84b21e683ce3a549ef1079c5e0319c362009c2a1a986266f9881a6f5825a0059c0e01d85860a187ee71283f227b842a32e8cae71a9c6616b84f64f849ef1079c5e0319c362009c2a1a986266f9881a6f5825a05780167038076161862a71b87ee71285da418906648a921242a901e1a281ae39e81763a38a5636a85ae7198cca381481b1079c5e0319c362009c2a1a9862618a840a1fb9c4a1fa801670397ce3b79c6a05d8d8a32e858a206906648491d63768a5616a828e077481b1079c5e0319c362009c2a10287ea5f387ee7128ede31c8c621a9862a206801670384da71984ba36c481b0059c0e1079c5e0319c362009c2a10287ea5f39c6a1628cba1fb9c4a3b78d8a1a9862a05d85da46a89ed1a9c41e71780c670d880270a840a1fb9c4a1fa85da0059c0e0fc9c1e1db84be1a99be618d9c6e341847a41d9226473905e2069bd65f38ede71a8d8a32e858a27b481b0059c0e12f80c670d83f21618076109842a1bb86fe1c08c9e3319bf68479c711a9c0167039c1e12f80c670d841e717876e1fb9c4a2009c2a1fa85da0fc81ea030865a11d8db641d907a489922a4178fe220684261a98ede6f58076057842a31180213b7c40a05c85aa154481b1028016703858657381726f5441b3108c3a0fc907e42f847a10686b1149d07e3e4921247b8e25107c016703852670a855e10745272068016703862212f9c1d107c81a0059c0e0fc841e484909612f9c1e18f863a5b1441f10790be419881a12e801670383f212f84da7079c6618f863a3459c6e6f995aa4289116478852671a95ca3de9c723338db33af8d75149c0c670d801670383f21499c721c08ece10c800a01f80761ae9bf66f587f6712895e1d185c222f45271e5801670383f20aa84321bb852625787d5107d0be20684ba0319c360059c0e0fc8c42330841a71c841e6fd829a1ad86ba1da87f6712895e1d287d5107c0167038cc271c8cba71a8cc6718881a1078c3e17683f202a8db22958a966f58162148909e467902606b881a0059c0e12f825a84a9c1d206c0c670d801670383f22069c1e188863e18e9c2a71b9be61578d9656a90964289212445906647884261bb86fe1c09bf671c89ee3278cc684749ef0319c360059c0e109870271c86fe6fd83f210a806202182aa7189c6a05d8db222bca56376481b17680c670d801670383f222b9c2a2069c6a32e8d9215d90321bb86fe1c09bf671c89ee1a78a0a48490961488006003842a2da8475282c3f2419907e10a800211d49ef0059c0e15d8cba0fc9a2a68ba1024fd90964899212417907e10a8062000808601d847e11d9c626f58cf633f876a25a8ce62dc8db22a49c6626a830629c830228289ee0d380560a88edd206c8ae70a8016703855e4829c4a3fb881a20587ea22b9c2a17680c670d801670383f240c93f61bf87024899bf671c905e5d782aa10a520b22b9c2a0319c360059c0e1bc856e40c4fef3fb90321bb895e22c503322b9c2a0059c0e109920a4179be6) (ReplayFast.packedGroup 6 0x501d80e3f4981141fc40241f513b4879139413d11a41353ff2c692094fdc31e04d836542fd21242f53e33d788ce42652f70c78c36087828e0ef810e048837628d441f30d89421074ff3071805d2d4cb322d44023008919e3fc52c33328c994afc1362c6828d109cc32109523f0d983261f5503326e9031482cbda04d82920a3816a07880a20268a26481cbc60d9517b4689179455d2364554c431028c4147cc8e21e051e330c91e147bcb320b18efa2d54b772cd8b751a6cb361a651e33928fb1476deaa7b8870278546bf24d8c321af516730d86bd435cc368034bdf43690d6468921e459923e2b18bde3e5478311b8781470cbf62fe884d223cc36223442724a842546dc7461f951ab2b58249460cd524865173048810e0174edf55d8ede0f9974a1ee94c945bc8ca0dc877e458c80644bd0d2439d22e439511302281d9394ce5243750ff48d91822e450df3cd8f3e32650c349090bb47f91613b7d5763b783d659950b73cba0093b7cede2e9974a2e890b640b97593b7d5765d2974242d975a2478c364af92c20f983ea53293e20c786be0f083ca1a997460dd821e08485465ce84a601788c604883661f18ede5cf869e7aa85de7c050b73f19755426c69e808509330d89368034c3f80f8c3d423cb3e3084c3f248884e21486d230f4aef2c28aed41fccd6116506730d906541dcbba2f29067240a00d416d21e4355047484920540cce462b8502f30c891e3eb8c1e0f050273d98f62326501702682f201281e1401cb3e3d88ee93fbcc323da89363ee4b7f2cd8c262df4feb2cd8b7d2ddc98a2dd4fe73328e013f8cb362dd4edf0a986d9055cc322518e4a3ed415305480260554e5b3948e5a3264ecb3338f1d3a5c6c22134db338d8e3e326490f30d890e0cd83c1313c37a08183bd311d11a4374c4336a854d30fc5423264a0b1a7871927bd16e48b913523bd21e45c488f2498336803488b3428fa91e3d1a241646bf0c7a00d1a9c37a0f0442b02184291a6cc262628b791a0c17218aa065147c0fe41d9226401447b34a8d262f3444336d8e65109cf6a107cf423eb42ab3298f4e35141771018d2a3fa40c710187d61e78bce34a92f5006ca9a07840070319c360059c0e0fc9a2a68b86a6001855a157858a161858270a9c6a6f59c4a1028daa5f38172212882e1b5800a6fd807e1bf829a006817610b905e48990b61ae8ece5dc9c7105dda2e68a801670380061629c6a1579c2a1609c4a156840a36a884a1619bd65f3882e1b58c9e383401b0059c0e001858a71a84da719855a68b9a2a1579c2a1609c4a1028daa21285866f597ce20b86d63328e0d002c09a07840071a985da0319c360059c0e0fc817611e8682707800671984da109905e489908e42d800a1ae801a50186bd002c47a0059c0e0019c661368426418922a42a905e489908e1a09c1e1a985da0fc8c521479c2a18a91b5001c47a0059c0e0fc82aa0018c9e33484320219c61001c47a0aa86a61079bf600180c670d801670383f211086ba00284323318cc27189c721d588ed110c0c670d8eca3b39c7207fc7563c4400705d847a0aa842619f81fe71286827078256176801670383f243091f6476909a1108c3e10c806200180761e39bd670a8172074862a16c9c6e3639c69110c47a1a09c1e05d82561a985da0059c0e0fc851e70a86266f9825a6f5809a05c81d207585b22959c6a32e8dd9107c17611e82aa109867e1a09c1e13d8d161a9841e71785da0319c360059c0e0fc807e0a6a07610c9c6a30e8c3e31086ba43091f635d91f23a9869a71b42ab11e868270784f607f9c4a345840605d82561a985da0319c360059c0e0fc905e4199226484908e42d90fe222888e11082aa6fd829a0e7a0be1ae9bd61da8eca31484b2147802600e804670a81d214c8c990aac1fe71286a611e906648490fe223844241b919e44b868270784f634580167038f823df9c6a71c82aa1d588ee3c88d7e7188b46274896633189811afdc2a189a0b1110ccca333844271a46b3468904507fc0c670d86be71c8ece0059c0e330847a1a09c1e13d8d1610181761a98a0a13d8d160319c360059c0e0fc9a2a68b876a1e6879e1ac8e964309c6247d808607f46bf11e868270784f6345874a3338d7611e8682707840605d841e7179a2e09a82626f59be619080de71b8ebe12c8f92170879e3ed97f511ec17611e9c1e10186be1da89ee34584f6282c4b2037a0b127bc0c670d801670386f2712817609586a617683f271984da32ba0f642b90a64849226419908e10a806200180765019bd670a85aa22bc17207446bf11e9c1e0319c360059c0e1bc9c4a1c09c721bf9bf61bb86a617683f222b82aa33689ee71984da32b842a417906e489919e42390b644b88ee3c48f227188c823b28b4625986be261801a295940638385ae70a49ef33682aa1a9841e71785da0059c0e34584f635d8d7e23b8f223a989d27188b4671b89663318f9226088f244c911644448af11e9c1e0319c360059c0e)))) (q (q (q (ReplayFast.packedGroup 6 0x1618be20e848e377d94c25549506537837e3e488e215783c678194f218d9dc984bddee22094c284ac9022586127245821e0f261232e88ba640b5d531a788661c658532fe8bf62479be65bac91e3eb56cb3928eb527ac9b627a54cb5328b555a7c31623290b55a6cb5645ed17a1c6451723185167c04f2b3cb8f2a64f55173f48fc665c522317e85fe17b9d51485d21615785861609cdd485d21672a858e78b521b157858a1609f21485c5661589cb143fc55e1619cf13fdc0a6354ccea11949df2778d5223a88d65b24d535a688da61449df27588ce239969d275c8de23188e25ba434b2cc89d645a917e35490fe3fd921a0d289de3d450433f195152d6c0aa81b49d72cc8b5a485834a4108ff643f9222275521727689e243f92163d44a1328489f22f3611f3448d0e2f3611b5a383da5365f571629f55844cfca63a610f33885be119610730d8c322566103841a1012d4c97a2d4610b3be9425841c3ee0f794bd840d38e0f693d583fcfc651b60fb00a854d83dc7ce1f082f923bc87e3bd8b5645f88ee43392321c7858a3e260eb16c8c41838c8fe14a8851836c53a326517b45e90c9282c86a282512f2e983c11dfc69e2338f324f8912e1df60c383090a90c1ce4a3ed42fb0c1802e0be60d72c58285832c02a05160c708e8af182fcdb618a854d826cdaa82660bb05c854d82ccafa2ba58373f0983582ac906828ce4a5d749d72758f51825ce462b8608b2468e5e3ed449b126805d81dd0263ea60473f6a04535ac09e1194d5f3578d6a32660733678c9981ac6c2819cf6a213605b1908e69814c9124098fad812c02612c60473f5983180cd13241c602f33789a508bc37a08b83bd806c9ce2f3514f80e914e2d36013333a012805cc763c4600f3b58f11802c16a0745ffb3da8fb97fdc9ba2b8411704583220d9518f28e918d7fccba2785cbca0d95c732c58ec5268c0a22685c6f3068aa947ec9b647e5c6b086805d719c3ce08cc22a08c805d718c0de1ad5c5f2bea02d1b4c6d23ba5c3733ba06d70ac9ba2c95c172f08af1703c9420f05bfb0c383496fdc0a22695be72f283c16f5c2c23bf8b5568bcf422508fb968ac0ca0515a2724d984562fc146629c03e0bc58473da8fad415d0ba415513f02681d12e4c12e2658a2527acb9244f89e960fc04a0bc58134378fa936bcdae2b68a51292ca4a2a8580f26d8ac1602ccda38057d304e8d6e0a4828e28a80a20cec16a078432f0ce832d45dc0a20784abf4308abd453d14e45d49ef25e89ee2d4559f0ca805d3c8cce62694f173c88c663c553c77fb97661a552eb32b9fed48dc32a0ac522f81e9fed106c41a0ff522b3d08fad489ccd2269521f05c81e1484cdb615451ff02b8cee11951fb28e8abd47dca6630851f3334899d44ac08e0258b790cbc32e017457b32f91290fec3fa15e51e73cc91f1315c5e231550332c090312bbcc2e2bb442b3318429474c40a567451b3288519472ccb64ba401b17080192acc40a2ac51a71329bf91ccc7325f451a313493c5446c3fa83244770fd84751adc40680543ff0ff86b51aec3fe1ae46af0ff86ad11fc3f611f45230fe852125fc96625f49832598981261c9662614b5b2cc8b5910cc3f210c4b572cc8b552d3cb322d3442f0fc842d108c3f210850f344690f1433d11a4335193468919140dd21240d500b4849009448d22a44850fb48a90f9418d22a418519f48a91d1453d1fe45351874879185431d21e431518b48b9189451d22e451518f48d918d438d236438511744591f9466d11647251334459131403d19e403510f47d910d40ed1f640e4c5b4898c59465d226479510b4899109316d1a63164be74668be5464d1962f9518f4638be5462d1922f94b934628b91461d1862e457f733f84830fd84812ddcbd23098b755fac31e0f0488b30c88894fdcbda4fd46a730d86a5121c0821215753101975156ac3fa56a57df1019ff91a0c40a1a057db1029c155f3c40e822473f1cfa0e95f2c40a811575f30ca03139cc40a39c44671008465118c402118499f25a899d26ac96a26a4eeb2cf8ee9212c40a21242b32d082b1116c402116445f100845d115c40211544b310184b112dc40612d4547102854512bc40612b44ab10184a9129c4061294b872cd8b852decb362de4b832cd8b81294c97229449a325a89a1269c96a2694ae730b8ae5273c96e27345571028555152c40a15245531028551153c40a1534aeb30b8ae92b8cc2e2b84af330b8af13eecc323ee4fab30c8fa93eccc323ec46e710386e51bac40e1ba46e310386e11b6c40e1b646df10386dd0f2cc360f243bf30d83bd0f0cc360f04faf30c8fad3edcc323ed50073cd90055d6c40a5f3575710298095d2cc3680657470c683650f3cc360f3574326f8bcd1f4c88e1f4573f313805d5cec21e5b1c37e24b83c730d83c5599c08a050488b3cf8889573cd0e35f55cb6f49cce1349d0d313cc36313557727e8bcd449cdda850912527bc9ee27954cb4608f51506c206084805d) (ReplayFast.packedGroup 6 0x8afcc368aed6720f595818adcd225f74b8f30b8c362e362b31768c2e30d85e217e9b4a6a38b8f05f80de094477b0f694791ddc77a2e387758abc17e189854d8aac06a7fb62a703a80de2b962a381f8dd9453ccfa4536297058a295453ccae453a29d816cd9e3488eaa2b5a0598a7c0767fb629b281a0ad8a5cd9617a868a83085218a3c0c28a3629318d854d607d81e06b628f33f85f21a2a0e611f4c3b30e8c4a376501344c901123bc91623b47a72f28faa3eb8d2218f87a612d61d70228272875628b56983e653762873678dfd77eca0e334809626a52eb1569de277e85ba1709d9a727807613692e98a0c2a205e805d89fc0de86d4f533cb8d423d4627b2f581220b9836589dc54a155817217549a70258cd228389a589ccdaa33885a63816213168809e0785e8f169a1ed531d5720f994c578ac3e652e527378a956a0f994bd493d24e0fa9271587c40a101840e8849f0217b9e8d561d61e34e958534dd58a34d95855dfd77e34d97756ffc4da13384e26ff4ddf37781d589bccea1d48f1989ae26a7c7855e799626b158858278e626736da0b9898e26279985867436263163858272f625f3918b223b1625b023814d895cea646e62530108046437624f8939e761649e59893c5821629f91892cce2117624718a84a950ac3ea50a624333a845947bcefa47b623f0c387dd88ed13a1f762375fb869e60062331659f3147bd1ee0b1917e433871d88bde4215a9e8988adcc61659e89889cdb6152622315a9e09887d5d257f869e57b5e2b0f583da524550b15f85761a783d6574459b5af950a5b4457f0f595ed15dc3d657f4573166857e15d857273f457f794857e72b459b7c39e2a1669cd9885e21615a855e794621b0128301885df0e1629e29884c5e21779ea9883c16e85e81d1882c3d656e62073f88301880c5661579cad87fc3d65a361fb736858678a61f7849822239a61f33be94c987bcce211661eb0268301718cd227184d0f3438f49538ca221428a2551fc3ea51f513b1f087ce5389139879d6be3f496c1856d8f23f098f5538e15a1f094e1878cfb23ed8f3e40961df2479419876c0a2875c16a07561d32c8a1cf3b18ad63ad61cb101840214361c70298b8544bcbfa44b8b81870c0a602b8b7986fcc6e00c8c920bc8f123fa61bb3188e6986dc4b63cf8d223ee61b3049850e027829186bce5e5d761ab3368f11867cfe28678fe9869c6de3b98ee23eb61a33c48ce62de619f02a82f1866c52a17261972c68d6e28c61933928fb63ec8ba23cf8bf62de8fea3399025863c47a12d618b2ca8b261a6cbd21a661872f48a31860c54e36d8daa3af617f247896185ec09a0288b792afce2226d8a3a2af8f95506c32a5066177332850d506d41a28dc32a0f283c60cc8a3585cd0de3ed616f082821601761670498112017610f027a10d452c16a091430f45287c20c3a166538616b4098e533eb8e523ec6167452830e856c7c23f4a159858cb023918ec1856c3e657554f73da89063eb514f352919a41c514b1f0830e1f3913b53d8fd253e513712d850d279c97a26d914e80e914a44e8f4e27949ef26d89ee2799136451839280e614b0df83c583dcba62f18a2d538c3e657446b7272821a2b943a31629e310d2c3da556430f1ad94e285283a283d87c21ed8f163be82c277f830e0fb834977fcfd257c434b3cb8fd20d28fda59496264ee8b1a77f614b1ad87ce0e89e073f49495754c3de4dd5bd73208f19538d4e23f486b5538c3a259246b71ad83a259146b70e886b6596432b0dd832a0f046b71f383a252487b657b94e283d87c23bf9bd63c583da45f83ee55a90ce4ed8a0a57f837e41989020cc83c677d821e56e85ee17f9dba7818d221ad553b3f0954d542c69e5b8550380c897d52dcb1a0a454a7241896148dc37648d517b23283165a78372436878e0eb50430ca90650e8c3d60f987ce0e887b654094be41088c2245891e24094ee553950e3cc93e23d7869e43a90e6416923a1de85f63e550431f3904255283c60f28fc23078bca3eb954d410c7c21f3a0f61ed9502538904254c821e53b8f165528efe77d8fc2231954e853950d410c3ea4e343a31ed87ce0e883e645e9042240a131410d53a3be91ee0b1950a45f90424339d5145ec91e24194b652994aa1c6cefa47b82c6219869e45e43a31f387b6258885e8528efa47b82c645f90ce1c683e60e8a15a3f4a15f541869e544615b8538fd253043a30f9896221787b61f3a14a3be82c647b917e433871a542869e0e89041855cd4a03fa15340391c55f4cb1a5f4614f3da90763eb522f1a58cba48b90ad54ecfc654e614b0f9a1433f4953584fcad62c9613b05ca13702281d52b1ca3a2b1550b3f19509551cfc63f6954584ccfc6531612f10f90dd567cc163ec54e353896460b09491538c2ba0b19531413c3325674be3240889e25848ef08783c5238c69e23291625a743a30b18efa1ed87ce47b917e41390ce83d87c23c5a12e217895e227871e2388fbe53888ee)) (q (ReplayFast.packedGroup 6 0x48884aa12985fe34580de0349b96841885616885a60a08eb651847f31fd874e1c98e6e5ab85366ac8c3230d990a25587c61fc846e6c09a960e59a09642cc06300884e6429b0613385f61779b926e6a2e26cb590b30c8c3617b89d62779b026be87ee64245ff17f92228ac5a7b0f6948d5abc7ae5ab5a0b30d9a0752599fb0f6956d61bcc3283f94655abc5361ec9616502c3e654847f76ac940a61f96ae12fa3626c587f639bc53639b47f718085ea69c87f66bd56af6ac940a8d885368d58e6d502c4ba50284aa1298d1603496ae6b798631389a055abc4ba13684d68de540b12e87ae1e58e965029ace13684d66e4a36e68854e730c99b23f199a9502cc3230d9a8e8cc96ad488cd2212a4e6f30c989a256cfc662447f330c86c364d8fc664f46af31c8dfd14dc6ae6ac86c250285361fca37261fa2d28c9817e17147f705fa3251fcc5366ac86ae1b0940a69c84be8dc9a6d14ddab21ab85361b0940a30b8c321fc8e6e3018c021eb94e62569a7248884be1fd9a6e1c9884d539cc2e30c8e6e6c1986e6e6495b6ac86ae14d86c25028c2e30c87f239b9a7a1b09ab21ab940a1eb8c0630087f6213885205fa3261c9987d1b0c5361fc986114dc6ae6a099fa1b09b6214d895a53959fb1ab9a826ac84ba1eb85368dca386288c0de12945376ac8c063009b6225687f6213885214d87262e3a32661f495b17b85e26c08b8e6c947f31ab9ab23018c021fc940a2569a7212f9a6e1eb87268dc9a8621385ee1fd495b6ac86ae1fc940a3018c02256a35e28887ae1c9a3722139b961fd85ee68284e26c34a236aca35e113844a30d8c2e09284ba8b4a326032827a05f85d237e8bb62fa8b9a1f187521d3814e3faa06e288495b30d87f23018c0230c99fa8b4a32605f85c6256896169ec5ee17f9b1567edab21ab87f2502987e1bb8c0630087ae1c987521d3a36a3e088568be85be8419b8661b9af66c19a963159a4d61bc5f68e3540b12e940a61b9a8a34587ae12a586f12e84e267e87ae8dd540b12e80de1eb84a51fcdab212e940a61b86c269e9ab61fc97de3458d223b0827a6e596ae17fa2b16e5da221389b916addab66cb85de8e25ab717b96ad1fccc0630088526bd87f26c15a7b61b9ab22e3817e69e47f31fc9a8f30c8c365ab96da23a99511b0dab230c8c3625486c214d8b8e69ee3268da987f61f84be1329a0561fda0a1359ab561bc6ae61b86c230d8c3225586ae6ac879669ca36a12f9a6d502dab230d987e5a883de502587f30c866a510cfc2510586f6a1986e5ab85ee6a3a2e669c56af30c8c3661f98663a596ad61bda863018c0269e88521789865618cfd68bf58573638dd95abd6a223998551abe3128e4a3963018c0221486ae53987f730c8c3627796ae61b98611abe3126ac9b621ab9b0612f9ace1d487f51abe3128e49b2e6d89ab21569b966e695aa42590be1ab87f73df9b9d1abc4ba1bb87526b387561cb84da1359aa66d5a37a0a687f61da86ad6e5db626ac8c2e30ca3627049b963e187526e7639717e85e66cb63938c481ea6aca36a8d89a8e8e3cc323f08fd2625638b30ca389539c7ae1ec94e53a5cc063008e95539cc365a883da53963136ac8c3230da31225586c21e5a36a8d7a2e28e39b16180a3898e3cc3217ca38b3f0987d8e1daca12f9b018e0db123e19b196ebdbae3e19bb98dfc0d212b63131f1a3118dec4aa1298d160349a358ddc0d2129631330d9bc33f492716e1db863df9bc16d2e3126d263733018c0230c8c368da895b1eb872621589590fec7f60fe636b169a3698dbc0d26e3cd1612b4f833e09b8e3de9b818dae36a6e08f7a1d49b8d8dac7523e0cf823df9bbd8d9db763df9bb98d8e362172a2e28b9a35d8d8cc2e30ca2fa704a35f8d79ab61369b0d8d7c4ce12f9add8d6cfc23f197bd8d5dab617d9ae96acdab28af63533f097c18cdcb6a8c25a8f6a385fe8cd5a8f6a385fa6e662bf8afa34f8d383d60f687ca521634f30d95620f987ca52b634b0118c998d1c8e623396d9619cc3230d98665a888da61f63430f596f92e3c6262e3633f02fa2f58cec8ca6546337176860217d9a862e39b058ccc8d223597018cbc0be1205b4b6d285e66a362d330b8c3605aa2d18cac62a8b9632730b8c368c8c0ca094631f36585218b4c2728b4631b3a3a31733e8d498c4cc2e30d85da17a85f61809af669e80de05a82518c3c796255630b030861e8bd46c330c8c361b089558c1c0c28bd6303034805d61bc8ca61b62ff30c99a63f099a18becd0a30b8c323678ea639862f7341847d8bcc3d658646c31b08951277cc3230d89dd43ed0fa42a5ab31f087c66ac62ef4e193d20f493a58bacd06030a0ee11f62e730b8c3236d8d2239d62e330b8c3236d8d0a39d62df05f8e711b0cc0630086c221562db352a2d746690898b4c0ca09062cb0f5967d6ace2ca0f59ab18b2cc368b295558b3e2ce52783ee4f062cf0f683de4df62cb30da2c70f9949d8b0c3d651d5ab30f694756abdab23e19aad) (ReplayFast.packedGroup 6 0x27599162589ab208287520a5987e12e99161eb88e634584b2037803a0098cce35d89d6106862217285c637e8eb20a381d5082c29664589d61069ab21fe820a171987e0fec622258420b1fe829664587ae275841a6ac84ba3018c022ee8bbe2fa8b9a100844a11387261d38eea0ac8fea0829a1e13284e26c09b7639b8d1642f85d1082cc062fa87fa275874e2e68fea2ef87260ac8bba3008eea113844a10084120a599161f187ae10685da6ac84ba1bb83fa39b85d242f8d162ff990a18e820a61b84e264199f542fc4ba30b8bb62e684b20118c9a37a8dee46ea06e28b8b1e00184e26ea4e6f14c852e64290bd0fec3fa1698e6e132a3823154e6f68f9a3a3e18c550fece6e13299f66849a160fe99fd39bdaf66939afa0fe9a951fece6e2758f821fe50bf8d284b139bc29664587ae6ac84ba3008bba2fa8b9a16f987e10188e63458cca12c8d7600980465b38dea37e8c9a81b8eea1ca8fe9239c8e668d84d66b748e713698610a5ce6e64587c61eb8c06275841a6ac84ba2ef88e60a587fa3e098fe8be85be100844a1c9874e16982b25c096ae050820a01790be4959aa20e49a5d495c39a0e59a4142fcc3649583da49a47fb64587c6315429764587c63159ab212e8e6e645829642f87ae03484b2106863a1fe88e62758f8263f874e2ffc4061068c062ff8bbe112872616f82b2063990942fc9d664587c66ac8c3649c8c568d984ce3d39b19315da0a30d83d62e3c3e653047fb2758c0264587c61069ab22ed8bba30d840a14c862218ca35e34b844e1c985a63ba8f8232692664a683d24ad42972398e6e64587c61eb841a6ac84ba3018bbe61b84ce2e382966b387fa6c14b8f64587c61eb89d61069ab212e8c062ef9aca6c087fb100844a1c9874e03482b212c995214b99090a5c8e639b99161eb8c0230189d6106a0e26ac84ba0a5a2d21fe864a19580d2233cd2212c47fb16885b26bb928a6b842976ac8e6e239986e13399161eb89d610685da12e855a315840a14b88ce8d79a4a0348b8e18a84b269b9aea31e825a3a3868e42b90aa42f901a0a5872a68880721fe42976bb86ee1d99ac20238ece1fb805e0a586b9233c41a14b840a39b99161eb8c0230189d68388bbe2fa8b9a11287261d385a63fa82b2233a3824a1a301315d9161f187ae275841a6ac84ba1bb8c062ef85c6100844a1c9874e0ac99526a59a4e3159af5654c0d212c8142348990a082865561bd9161eb8c0230189d6106a0e21bb9ade6dd9b921d399726aa85a616f9951239ce6e64587c61eb89d61069ab21bb986e10484da23959736eb88cd239e35e12e80d212c8d226ec9a62176855a258a3663a4862223985c63b0808a09f814161bdab227599161eb84121369a6212f8e6e12e87f66c68f7e65ca2d269c826261b827e69a59736459ab21eb841227584be1369a6212e87f6693839a65c5a6312ea3861fd9b7539bd9161eb89d66ac84ba1d49a628e19aca1fd8e6d69adb0a12f9ad5698dab264587ae1d48756688839665c5a2312e9a9212f84da6a587f66aa597364587c630d92723f49a09654db3e3159a61641cc3609a839a4e583da4dd48e730d88e65c9528b3e188cd43eca1a05248e70f783d61a390fa22548cf30c8c36233990665c88e65b948cf30c8c36233993e2329735233c8da23396d54a1daae2fa8bfe25a8aae4a29bbe69a9ba6296839e4a1528b25a8f866999ba20e78b4a4a2591730c94e63f48fc266b560b58294870f583da521590b31e84a201758ff6b28f7e6bb57038be96ae19496db34584b15b3cbb62e68d163ac8a2635f56af03480ca1944e6f1369b75126c52e12649d722988a227589de30c87b25828e6e8bc560b30d95f755883e652b4e6f23683d657d49df30c8c36277a3468ce9701277cc3230d96ce64588da63f49d727587422288c3630c88a62539ab25ab8e6e6ac84be58288a230d8c32229894e1e59a4e27785c26c456af275960a1d088a669285c26b889de275874222888a630d8c322538e6e6ac560b1d088a230d8c32229894e6ac960a39bc79639b56a30e481a5582c7422288c3630c88a6253876a6ac87461c887968d78eee2fa8b9a3fa88a66ac855a1bb987e77e960a01d8cc212f84326be9a964178ece0a6904a0ff560b3bb8bea2e68fea6a49ad20e495b32d2960939bc74a6bb84be6c649df3de94e5275c9d61d09acd275dab212e855a1bb87461c8874a6a99b566e7807e3b3829a3308432417904a0ff876a13684be1359b926c19a221fdcd1619bc0d212c45373648521106c53622988a26ac855a1bb87421d187221d2841a30d95b20f596a1106cc3630c895219b876a1fc9ace6e79aa66d58cc201f8ece0a6841a10c47f330d87f223a88d65b647f330c8c365c088d2654466f30d8c32254866e27589de645466f12e9ace6e79aa66d58cc201f8ece0a68432417904a0ff846e6c1922212991d26e680de6cb86166a145ff5bf83d658545376ac84ba3018c0214d87f65ab8e6e19a866e1c987f2))) (ReplayFast.packedGroup 1 0xbff41b900e03e49d731c8e051fec5668a5441b29698150a5cc364f483d64e9420b)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,27963232264),(2,14041897835146),(5,27960610824),(6,8353908593595524),(8,7298155903778819076),(49,1050361397348501205110422),(69,14866129954951),(84,13766483845257),(85,17556547395231),(91,8811378329066123),(93,26757124263),(105,9432439138818564),(106,6838640511356036),(108,3627909143811658884),(119,27425579149),(121,6556824223960715),(127,32946899093),(128,5840788570236004868),(130,58550957),(139,27824827531),(140,3500961729889246852),(146,14179607584911),(147,16524007542981),(165,29980958736),(170,12674429190720552),(172,12252775786643),(190,28501422229),(193,17556547402927),(195,55673513),(202,49888915),(203,6838365632402564),(206,14041896262276),(210,12390725859353),(232,3428728344696871466),(238,3446882592060413062),(239,21381065870),(240,25543128214),(241,25543128206),(242,25543126158),(243,13078081645710),(254,13288137905831),(255,10774259140945426),(262,1885176834432374691853),(263,34291150495),(264,10277415978813956),(265,66942647),(266,10278584209918498),(267,10280715587439108),(268,10280715588487684),(272,8953355323399339),(277,12392635386500),(278,15692245061797),(279,15691170269828),(280,15692244011652),(281,15692245060228),(285,10347922430381574),(286,8142874722520726),(287,10351220965264902),(288,10351222039006726),(289,22280833894933),(294,917830133377864613569668),(297,12530342776454),(298,15829952975015),(299,15828877659782),(300,15829951401606),(301,15829952974470),(324,203625),(325,1755653235342194531885),(326,12815647582245420),(327,5316783586016496644),(328,10492233332577802),(329,5318195852086902318),(333,10492439491008010),(337,12805221734026),(338,16105367754923),(339,16103756617354),(340,16105367230090),(341,16105367754378),(348,4257672570829038637),(349,24995984415),(350,1145809833996674426884),(351,24459111455),(358,3357094069227513374),(383,50412668),(411,15829951401609),(416,16447085301389),(422,28642218644),(424,25411275405),(425,25543126155),(426,12389946041485),(427,16524544690380),(428,219929),(429,14321487258247),(430,10774259677816338),(431,34274623129),(432,34139076662),(434,12390752086044),(436,8813030826407607),(437,4511953607518925965),(438,12806297577106),(439,16655125670067),(440,16654588274322),(441,16655125145234),(442,16655125669522),(454,4263158111562269),(460,8633183212749973),(462,4511425704497862283),(463,16860746438821),(477,21311373730854),(478,11840162643484),(479,4472477100292630),(480,5588619561847771670),(483,219935),(489,17557064855174),(500,6768274186518168),(508,15350261906991),(509,16036109831817),(510,3948283317723149),(511,1182781566487173585507460),(512,16868545252520),(518,16524545183911),(529,13081982624938),(530,16105769883291),(546,34291176167),(547,49114783),(548,16524276779176),(555,11842739051140),(563,16448426692230),(568,1127433245840100310554),(569,15972892217385),(571,13286388872337),(579,25952075418),(598,23387240494),(607,11406618723912196),(608,11406619797654020),(609,11406619798702596),(615,15696548434117),(616,14595962014349),(617,31326309001),(618,15696547383940),(619,8460567143602344),(627,15833181032070),(629,8460566881474732),(631,15350261967935),(633,4263160801694220),(634,2129363844435553288),(635,1876493555806275613),(642,5552840766824147476),(644,4439755275993715350),(648,12530342776463),(650,15970888681608),(653,6838846670838916),(658,7754883076790411),(660,16108059989642),(667,4511953607518947994),(675,8354392731622020),(681,16245767637132),(684,8421595273057959),(687,1173570162493812407343),(689,22967089928718),(696,16383207118022),(697,14321487285390),(698,16383207117966),(699,8495816743920270),(700,16383071587470),(723,45664479812),(724,23376050819604),(725,45664479764),(726,15696548432533),(730,151333),(733,32805067465),(734,15147331848340),(735,16796599294612),(736,16796599290004),(737,16797136160916),(739,10878110940189),(740,3898618669983945349),(759,5606954475387124750),(760,25953131167),(761,29703210046490),(767,5279627789579062276),(782,12814822678501420),(783,1088250721305269230191770),(784,16309915047562),(785,222007),(787,21380014731),(789,58536060),(790,7011619336587609122),(835,17487962428086),(845,4330504077833424924),(851,12674635349135400),(852,16860476164740),(855,4367733621030212258),(858,15692245060237),(864,32273436840),(865,20149851150376),(870,207685),(875,1130697148568463250890378),(876,4602202831495201954),(881,32931145362),(882,16524813650088),(887,3681070253720017546),(898,32274487468),(900,32928518309),(916,4602483407068946082),(918,4602202692570930850),(924,16448965138058),(930,8601373761398897),(933,7859196958437045),(946,16868813678772),(951,23129511976),(954,17212950832818),(960,8281133738187943),(965,64334004),(968,16863704746628),(970,17479207285367),(980,13237654550507049),(992,16799286261885),(999,1206236493492571726492822),(1002,34291182830),(1003,34291182782),(1004,34291178686),(1005,34290130110),(1006,17557085609150),(1015,32936921749),(1016,16797136956100),(1017,16524545479340),(1018,16797136956052),(1019,17556546614943),(1020,1894291770786889143430),(1021,16860476164757),(1022,208749),(1023,219983),(1024,20562168010792),(1025,34289608370),(1026,203529),(1027,207625),(1028,166665),(1029,7190004537305741),(1030,201485),(1033,8989294401258658),(1035,17556534804118),(1036,8988606127248585),(1037,203541),(1038,204565),(1039,207637),(1040,25953123987),(1041,203637),(1042,199475),(1043,6836922120737924),(1045,171807),(1046,215863),(1048,201509),(1049,25953123990),(1053,33202468511),(1055,16035842445477),(1059,8812821709165722),(1060,34274623126),(1062,5660817893913029149),(1069,5588725115503012374),(1070,217935),(1072,196431),(1073,215861),(1075,222005),(1077,25550470806),(1079,8989020060222626),(1080,211771),(1081,213819),(1084,222011),(1085,10703760611104808),(1086,4204719950711295108),(1087,8596687921633829),(1088,1145002833490141137686690),(1090,199487),(1091,204607),(1092,7189451020506249),(1093,208751),(1094,20486200776205),(1096,201541),(1097,5858627669931890732),(1098,15147331818117),(1099,4403303646150344340),(1100,208709),(1101,2143972039743123820678),(1102,50680372),(1103,11839786261130),(1105,213837),(1106,7259957204163206),(1107,1035020965675075127821),(1109,211791),(1112,5606774698519847962),(1113,25550470809),(1115,1127379202644571078166),(1116,3500503712831706249),(1117,14045259307658),(1118,4261370867760654),(1120,193365),(1121,28946758929430),(1122,28672417895450),(1123,14539540475451930),(1124,29497051616282),(1125,199535),(1126,208745),(1127,201581),(1128,10351427123430409),(1129,15964965982759),(1130,8423450695245967),(1131,16862759955090),(1132,32273451175),(1133,13219550802069),(1134,16524545215656),(1136,15212555105970),(1138,11407238272129540),(1140,6556823552086183),(1142,2253931786957059811878),(1144,17557084273839),(1145,10915890115400214),(1147,4263158245247005),(1148,16040145817797),(1149,2310120247737570400922),(1150,22967089928777),(1151,26488166565),(1152,4439367629423348886),(1153,14870156486792),(1154,7332395190661777),(1155,300367173411734900641637380),(1156,16448964613770),(1157,12942121703469),(1158,16243074030117),(1159,14041903602308),(1160,16448428265639),(1161,16039071025796),(1162,34291154103),(1163,2021450758655057924),(1165,23932512403),(1167,3897877869583739016),(1171,26216570920),(1172,2217922979063415008942),(1180,41496696),(1199,16588411839118),(1200,4367839247170372770),(1207,26488164517),(1208,1182643179879544151153284),(1209,20278431207440),(1210,2697502224299576031252),(1213,3753832705850946193),(1265,2021134099306258436),(1272,11056628142729757),(1277,13833995626641),(1278,6556824359491749),(1279,8493479469593233),(1281,50419756),(1282,25809713181),(1286,6838846670840452),(1290,12801181512733),(1296,17480554707472),(1311,12389920550929),(1313,50409503),(1321,34276210875),(1325,16588409739400),(1329,17475993402398),(1330,4265433517566484),(1336,7614145052117161),(1337,58556540),(1341,34290107067),(1344,10315903189158404),(1346,6556824343963167),(1349,34140123706),(1358,17475181015064),(1361,17486999253528),(1373,2273154701721233337481),(1377,4330504077833441308),(1383,34288015038),(1386,20493313791503),(1388,7472296743942165),(1394,2143214869714853450252),(1395,17005043355816),(1405,25811300382),(1410,58556568),(1415,25544123439),(1433,5921439235773062),(1434,11564209943056),(1442,11565283684369),(1445,25809661969),(1446,4087236384810004),(1447,10915478337514015),(1448,9432438199294468),(1451,16378768200327),(1457,25144671886),(1458,17555875025071),(1462,16036109831814),(1466,17557085586079),(1486,25144671889),(1487,1792258112351080090756),(1488,4439684908055106198),(1489,14863981160072),(1490,25543124622),(1491,32946883252),(1492,16036111404687),(1493,27295045803),(1494,31858448013),(1495,34288008379),(1497,156453),(1500,16868142848172),(1503,2217218513295158569000),(1522,17271987721866),(1523,16861283575442),(1524,8493479469601425),(1526,16311526184591),(1527,15828877659791),(1529,1145719587597310253096),(1530,25543128217),(1533,10351428197436934),(1538,16868546303148),(1539,22962927866382),(1540,4602484099642393762),(1543,5497068583478629380),(1549,17477865369644),(1551,12389946037892),(1553,34290105531),(1556,34283553439),(1557,6561189349643294764),(1561,7859334125485614),(1567,15346766516265),(1577,12389946035844),(1583,3609223354269110916),(1605,114368),(1662,21238921241),(1665,21246310428),(1673,34290103967),(1674,7047339143139972),(1675,17557083483807),(1694,16513104887324),(1746,8389227854764591),(1763,16035036089990),(1776,41496701),(1781,16867872843956),(1785,33201667738),(1786,4401293662086260232),(1789,15695473642125),(1790,19248842024968),(1791,11429480550953),(1795,17548070171798),(1797,17005708940430),(1802,8458639105166992),(1805,14595961211524),(1815,8495681052187332),(1816,32125832847),(1817,917894696594268122326148),(1818,1912738514860599219332),(1819,8318658068952716),(1820,16593130199697),(1876,10464695957528),(1918,31328406153),(1919,24459373596),(1921,20432828440),(1925,17002741966984),(1930,8455127409114141),(1955,16310720090277),(2005,4258024950323501605),(2039,7471475747514896),(2041,32242981481),(2042,14038809516682),(2043,10280714513697284),(2044,33191962760),(2045,16383207118025),(2046,17556546616507),(2047,1995713540420252805265),(2048,4367733418491965492),(2049,8706509853774489),(2050,11839114910340),(2051,33752991924),(2052,16868545237172),(2053,32944015540),(2054,1163827537165161588665478),(2055,6561611630827821099),(2056,5660817893912503325),(2057,3429361804456779272),(2058,6801462057259038),(2059,16313948932740),(2060,166693),(2061,27836912270),(2062,22825489696780),(2063,8847113526539938),(2064,1088250721305268557792410),(2065,45146668),(2066,15829951401605),(2067,4511425704489727115),(2068,2356399519531010453154),(2069,13012184418957),(2070,16455819415183),(2071,4439367835572841607),(2072,203559),(2073,8985096865277082),(2074,4600369595023190682),(2075,15696548432516),(2076,4367909821669803170),(2077,4602343361617167522),(2078,203557),(2079,187173),(2080,11841933744778),(2081,26486067365),(2082,17556538491567),(2083,203589),(2084,207629),(2085,8988604248200390),(2086,16524529194661),(2087,199467),(2088,17555862943407),(2089,28506688165),(2090,17555863729839),(2091,27432946341),(2092,8495816745784462),(2093,20287290101776),(2094,16103756617357),(2095,16447085301386),(2096,156459),(2097,8388132652801695),(2098,7047339142091398),(2099,199463),(2100,15693453019780),(2101,8493540665006216),(2102,2236207379969595496098),(2103,32943204531),(2104,4510403155589946010),(2105,156455),(2106,16309914770058),(2107,20287290103848),(2108,9432439138292740),(2109,15969947823752),(2110,16103756617349),(2112,21246320760),(2114,3247666818773723664),(2115,31856872077),(2116,16516866961460),(2117,15693453019789),(2118,11840996306988),(2119,8213862748890262),(2120,34282504863),(2121,13286388870289),(2122,25953400479),(2123,2356417672327721208482),(2124,8947708620717080),(2125,14038137640073),(2126,14041762306697),(2127,8460701361315983),(2128,14588961925144),(2129,4241209726855632538),(2130,25550470798),(2131,17549420492447),(2132,185097),(2133,271296174662301883736263684),(2134,34138550324),(2135,3357092140501198360),(2136,17555873963721),(2137,3500750621911618697),(2138,4601779719627169442),(2139,3500961728144154244),(2140,4602061611485199522),(2141,8354455671621768),(2142,15147331820165),(2143,34276210847),(2144,8493750723630730),(2145,8177439543233672),(2146,8458914655447184),(2147,2051487103508289498246),(2148,2356308847067133723796),(2149,4349083704390656648),(2150,8316456219269796),(2151,4403268670215762066),(2152,4422057400200423572),(2153,8985096595531955),(2154,32946903732),(2155,17551299540655),(2156,8177090702156421),(2157,4602480794114018950),(2158,8460704186473646),(2159,3970782157907767442),(2160,15147331832453),(2161,8600133714397829),(2162,31182898824),(2163,16593130200719),(2164,2227092236094366883983),(2165,27417975433),(2166,14045251968653),(2167,4600510672747176580),(2168,8988400770710690),(2169,24200636446),(2170,14592727393421),(2171,16310720352421),(2172,4265431901956628),(2173,1135576565280464180945551),(2174,3212555566740691498),(2175,11840987879453),(2176,6274107029609003),(2177,2254473557982238286980),(2178,23385365535),(2179,1182643180091755000307853),(2180,14041767811722),(2181,8315766739854381),(2182,14592727389828),(2183,6556824343963164),(2184,3068299637014416420),(2185,16448965138603),(2186,4403828036941666852),(2187,4403828452479752740),(2188,4258094769578988557),(2189,3357023145610208812),(2190,13287333900340),(2191,14594480892056),(2192,16860476166309),(2193,8424894881419431),(2194,16309645560452),(2195,8316593789500461),(2196,17556679805063),(2197,16455825738920),(2198,7048439730082438),(2199,2356309764752670822544),(2200,8175715634696237),(2201,16447354001037),(2202,8175716446294061),(2203,32946890917),(2204,16524537583269),(2205,4259644135578359460),(2206,14657823253125),(2207,4602480794114018959),(2208,3500503850672786564),(2209,16524814698700),(2210,23125358636),(2211,2021310021167226895),(2212,8425168417136266),(2214,14389802781321),(2215,10280714513697293),(2216,5282166917628467244),(2217,14321487269511),(2218,10280714513697289),(2219,16103487917711),(2221,16447352950415),(2222,25813924904),(2223,29980977704),(2224,11565283687960),(2225,5921852599843869),(2226,11566111019037),(2227,11566118412328),(2229,185127),(2230,5318195439232651304),(2231,16448965138063),(2232,16455286217899),(2234,2021521265375858191),(2235,13215385853968),(2237,10351839440555526),(2241,10351839440555535),(2242,20218434833935),(2243,8950050331381406),(2245,6489131755068493864),(2246,12674015933009960),(2247,10492576929961482),(2248,7259959083209865),(2250,32136582823),(2251,10351222039006729),(2253,20149715357199),(2255,10351839440555529),(2256,25811283997),(2259,29980977833),(2260,17477328498728),(2262,44105256),(2263,15972892756009),(2269,12530342776457),(2271,15828877659785),(2273,7859056560601129)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s35611,get4 s35611 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s35611 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x900c7ca5e663ff0898e4e2bb63fb03784b18fdd74601747830c588de1e063f33378cda3f863ef1d1874a3fa551b0f695198fac1320a463e736a88498f8c0ca0a263df04982818f6c0ca01763d707a92bd8f4cb1a28963cf2c582918f2d64a589897a58c49a329f89a18f1c10e6d582893c2cb162a9499b2668b853bacf0a3ba547b2c5828951dd47a10d94758f0c03e0e263bf037823d02cc99644aa17a87080b18eec1ca0a463b713fa0558ecca461508dc18ebc16a0a4574f2de974e3fa63ab2c68ec58e9c52a17357431438282173862612d4f473d197418e8c5a27eb492b3d0892a7fe499f337899d26ec9ba2c19b098e7cdbe294637b7e78a5a74258433bd8ef261060a324ca0a1638e37a63898ed06cc96e06c639b3d0893e0c163973d08fa9462d18a41450573328d71147d1a202f851d284ca1235f4ac707e83ae4158ac5708ce46708639331b8c923c4638f3188df615585cd8e2cdf633a85cd805cc5e805638331a8c8e3c4637b6388efa675637312d89c63488af18dbc47a12c636b31a8c7a35d46af31786ad8d9cc7a3238f4a56163630898b1d8d6c026076635705aa34f032823d52dc13652d5c3702b9c358d2cdaa15563473aa8fa9224cc62224633b1d3a33302984618c9ca1a360631318b97d98c0c0a681a62ff05a823d8becb9a3f862f384791b98b9ced23c48c5e3d262d312984aa03984798afc18a15549c327092018accdaa1546297100840a171629310d85d534ece7a34e977d489ca02489628f0a9872a1b862870a9884d897cce21186257333a01635d624b3b58f75047c9c20478a2d891cc623208f1188ce0ea86a622f032814148ac91248a62133d08fb5853cb9a3086107122864983fccda3378b8583acc663208dfd838cdaa152606b3388465813c21a0a35faf05c81d971ac20e71a5d534b78a2970accea1185c232c28ae9293ce462935c1339382262ba5c0f2448961604c52a193503305f8659293d0328588c162938d626045bd7241975d6efcdea3265bb38978eb5126c65a12686556ebca2e70a8a296eaca8e28a5ba703481496e8dae24695b9f33a8f116e6cc323daa04e21458e33bc8ef66385b973189bd5386d12a0d94ac73868ac56e1cd5a35990256d8db623bd8ef262e5b636318efa666558725b8b3a2f34d375618d4234d5b5706e81c201757472f582da5d15b3f2728b1d6cbe22e162855e7d25b2716585667cd5b1b3188c7235f42b30c682b16c5c32203b448f08589c21235b13728858a7235b0f159a231481cb9e4815aaf27080ed6a8c1366ab9aa16c2ca322898cd281b527f032808a052413f2f6836604f87d549ecb32462410b49f927a0174107041800204250c34308ac56c1c32204683656c0c92e4355afb3d08f361b8493b0cd893a0f25867133a28d238c37223841832fc81811fcc7f26195af724da14d6bbc89e8384b932f48b916bac92a81a5ae3342a2556b7cd2289147a703987a56b5c1728845ad30cd9c0d40ccc3240c442b0fc8429472c07a4724ab318a8ab11ccc40e1cc50670c790653fdc7623fd5ac33cf8f364098db23ec52032cd920136bcc22060c18236b5ab70df83bd6acd3523f493496abcc7a31a8d7e6a18d756aadfae7f48a5a7465aa725a8c8e31a8bd62de8fe20ba8f116a1cb1a6a151a76ff91a678784d67085aa325a896e2f68a2d491c3d60f792456a5ceb209f9bfe89a483720d8c216a4d60a2585a8f89d85c9693cf426935a8b75985e67c55a8725a896e69cc1362f68a2569bcb0a69a53574d28fc64d55a6b25c896e82552bb0f592b9698c3d64a45a5f3269a433f69a41693c3262f35a433f5936968fc3d64ab5a3b23f8961688e28637f8da23ea597324c9845641c17e36da29161bd86e6c985826af586f1589905582c17283a88fe5d64f8330ca35a6888fd25f04e9731c8e012efc03a07449575d68655253d86e16085926b842970a5820a5018f824958bbe2e6960a25399720d9494f0d5a2be08294063e08e96253987e1ca89550a5c20a501a2be19d829565cc27e65c4a8f0288cde2a34e9708294063e0925668e9aca15885926af8e966b85a3b08294063e09256160855e61b9b263a5c17283a975a2488e95277c3de4e1494f30c8c3625389de6b385826d8597365c9ad5539ce4238e8c993e0e34e082875268e845e3388f825395a3b1d380922ef8b9a0d9960951cc02600a82514c1d3024c18c994ded37a0fa947168dc3d60f69d51605c546152802a6055a2330c97c78d697c5687d9e667acfc267a5a1705ca0e9684ceea3265a0b3708c99468c3f6468448f12380ed67fc0d205059f731c854d255cc063008c3230d884e215879625559731609b6d654c27e074590b1028552321805d641c55e6b258ff00c81e161bdb821629ac9618c09e8925817318845d5c0c17215156cf335809e117528b1e5928734584a91aecece1ae52574959a5e1609a49495c5861639ac942fccce35f4e6f3358e6d255c6222554e6f141809211747f713e87f5) (ReplayFast.packedGroup 6 0x31f8c6e2378f1204289763f492d24c192962b1c46e2199ec5042c0320138042042931a4c988663bd9fbd237d0661ee895e25d8fd2237932525dcfd24ce48df3248c8a31f8c6e1a78fd2587930515dc3ae100840631f8c6e04d87ce35d91a64b28fda4b143af0eb87ce6a843af04d974615d9b562b187ba1f381c206e81b2064a3ba0eb8976237499322794a525dc3d625da16e4af931525dc99277f81362f693162c68a2625d8fd256f9642564a03a9298c4645449933f49631237c3ae04d974615d9b562f68f020ba81c206e81b20c887ce57887ba2cd88de5df813656b8b1a4af80de3f496d65aa967e11b89912b1cb0681348df849a16e4af95ad0ebcbda04d974615d9b563c082ea07081ba06c83221f395e28ee83ae849a16e4af95ea0f5857f5938fd659643af1ee87ce2cd81362f6977e2b183ae8b484aa34588e61e043af0c8819204d8bda6ab81ea09d821a28989761e0857e61fa4560eba2091e0c3d656343af0c588de1e090d243691461e383ae0da963e80e962d5dfcc36084a2d26c54ac70c887ba1f38b3604d8bda80a96d25a9846e2b1a2d212a8d162394ac76ab8276264dc1e1359e1915dc1365d1a3ba2f694b60a087c61f38ac685b8992217889e257941a577857657ad72e3f5972115dc7ba1f194b615d992e3f5993515dc1360a48b060a081ea52da3ba0c58575577d5de56b55e73f4967d264e46e05f81b257885d636a8dfe26486ae46e8a2d578d2de1188cd628b55df0f593173f48fda594505305f85552b1c1362f6899689e82e62e0a25683d457715d985a64088d24c5457715d986a62488ca41445772378576672965a66e99e60da8ac515dd05215d550b3f59961414cf5a0dca4de41490e6542880556bcfd2508cfda5c953170f595e656b95e257a95de0dc8ac54c4cfc65a0530f61fa2f2469530b24d837e611975e2f299060f3501332a89e2041901225f51e789785d211549b31a9831e4c3891e0f098f23078bfa419930a26c95d23c5887647993126b08fb21079c6262788c644e978211b9ebe7b888ba3de8df67b7531363c8fd663a51e70c795d2612a1260fa942142ec092386ccd611846a73868fd24798b8a41989620c783c230786a60ca902e3cd8fb247893164c488ba36c90ba08491726d5941a7fc9427029a38d490c8ba25851e73f490c33f698ed42ed5d60fa9425386c91e2e24d3b05f85452f7cb422cd83012e2cfc63f498f92afcd3a5df8d4263249b34c2930e0c78abe2e2942250688c224798f626ca1112e2c3ea5744acb29e85d12afcbd60b98e1926cc9b21ee989d26cd06662a8f5e0c7a126612930a4c38f322afa4e207a89b12afcb162af98d926ccf324c2930e43098da2c5a4e208898de3888f962f7924242e8aca26c8b8a26d98ce2f6813686591e65e050c34c2930e2afa4e208898de38890c23e564e30c78c4e0ef828e0dd91712afcb0a2c698de2af98cd937c3720c588ca0eb63331d8a331936ccaa468897e4489079921ccc64189122921842d92ee4ba175a31217164bb029a25e11885d2318817e18b855591ac02a09161b792ea46940cc54a40c85515a1e1b689f83320f340b32f480b1565d5965a164d736e8551868cbd62dfcc268688b7d934cae22ba89ca08f64cf00e84ad70ac75270a629f136a29d932ca5a931c15e06b64c303085f211f64bf03484ea05364bb16285821619d1191ae4ba164a46992edcc21639e6992dc47a80664b323f89221f664af36e854992ac2a20bc4f1f2cd8b3e3c764a73cb878188ee23a1f664a31098f421558dba3ea649f2f183bd926ccca35f6453393a451925c31e0f264933da8fa9923ccce8058d7d922d5c60f596b191dc79691d64870b08981920c0663288a5a91fc9e225f647b20c8e7191dc63a13984a591cc6da1b7803e31d84b536fcdbe15355970f595958afc03a155623f010804e08f5b0788f87d9123c13a12341833068181478c91a47846cf0e086cd1b4cf3a1b4527f09c927d3c0cbda6c147a336fa2bd079c7a218888320798f02155620f2cda20d86fc05686f60533d0a051705dc163ed4dc32918dc17fec9327fe646f174a25e171646b1659cb1266cd522668465919cb422cf86e1667d9aa3f5999d918d9ae3f2999d917d9ae3f099a967cd45e3f59465553d54e3f2953d67ad9f23f599e967cd9e63f299f1673d9ce3f099c9911cafe0a14c3f248a44630f4e073388436381645b3588d56326584f3be984d82cce4682c64573c989c11b3c6ce0ac64530898afe913ca422ba449f127864d82cca4282c644b2a28a762b8644712786597fdd12246f4af72908af67fd644324c8e51423cc9a80f908d90fcf422448fb5825ca422bea09590ecb0a82564370f5928190cd00636c642f21b940590ac03201582f1909c16e0785ac36b08fad908ccde81b641f0298301906c62e09c85c5905d1164224f232de8f223fa6413029845547ad19e47a640f14a8649902cbda0b980b1901c4ca8cf4847103840a21163bb2c4a3b9)) (q (ReplayFast.packedGroup 6 0x78b55eb30c89123d08bce3038fad578c10e04d835280655df13d96d9031e2d21e680c538ac5f638a55af0238301516c91625854575158fd251655773d688760db8805532c41e52bcc1e6b4546f37c8c993c8d12a3c853e315388fe1544feb83f8b863fa8a962f49bf54f4c62634597dd4cecb3a2cf8c0a3039a094c6cba61e693050c8e4623f683213d1c3262f68f454c3ca1e55d4aa737e8aa54c1c17612c80e62f352d32838c7d4b2d87a3f498754b1c4be8cd842d462d18a0f583de4e9518b55883ea4f4515300e802a05247131698e6d1c3c70e48283920e584be733470f1c39c8e0e69d911c3c70e0e684be76b470f12f9c911bcc712454918a1c386f2776523b4e783de556520b0e4839672c4713482871279c870679147131bd8712795520b7639d921be9da5462d152773870277b51531c5870a1bf9f5d410cfd23f195513ddcf763e5cfc63f4946d3ddc3de0fba1313d7c03a00a81413ccce866154f2b3ca807e0219ddd3cadd920209e5d3c0c79e1fd4e230d88a1e05443ff3b383fd36bc47e0038521358cc1e0f34d0f02a920931fccd235f411b2f681b2017811a2894a4b29294d20f9958d292ca4a1e0c78259e4a4b31f8a4a4fa4c7f5e587c60c7a1265da90665e392ca4b387ba5e188c65ef97821a78c7e5f0891e877832a89e86da5eb8f163bf9f6d31fc7ba5e190665e38c7e48e90e64f8958d31fc31e849976a419978e23192ce4b28f5e3cc8f963f28e225ec97aa0888b0a9384c4703291492edc27a0dd83bd292c3ea563469b04d8bda309898a1a68b129028a260b681b206f8a492c1c95e1f649df1e186d90b2c29a0b2477f27794ad15dcce66fd44c33338f110ebc03e01282450c8cfc66694183009803e0c08f01042c2a20e240ab042830e0eb810a04da3ba6a880aa0c683226d594b60a082922c18bca0c7832607a95de67a95ea53d81823f599d2658992e67199b62cc83723d6a4de28e9189060c3d659640ab04281368ee8bda0d987c61ee82b6060802600a802e07080a602a94b60a082922c185761df8c7e1b686a66ff84c23f68fd263899d664c8f2e53244c33c58bb665a99e664d98f21a78e9e7949c3a1309eb52edcfd663a99d2658992e66d869e3bf9f727408a5a7e1477f04d818207094b68ee877e237c6ae46e477f2f681361ee8182009836602a857607094b602991a61a9c77e3f68fd25ed457705d84b23458a2d060c7ba1f1810a04da3ba2f6818215d88de2eda4228978df628b8baa05d930e1a94bb723785768ea857d26ed64e3f49651237c5760608c6231781362f6810a0d987ba1f19aa20eb830200f8b4212c89ba2ed8c468ea88dd311e25e37d930e1df4bb704d810a0eb9aa22f683661f1818231885760c089ba31787ba00f84b22d08fd23f68bb68978df64c397b52edcfda3f4a3aa27cc3d65c949bb0a8904250683be26e895e92e82766ea49bb0a8804a410941a84983be257a4ba155827675485c915dc7c61ee81362f683660608c663188c5e8ee810a26e9aa20eb8cd63588cca0c0803e0128b420a884b229485762ed89f20a38c7e2948c2a3088c463dd4c7f419889e8668251311e1de2d64bb72f683660a88b421ee8bce3438c2a3e7832a2d6cac615fd31615f4ac731f88df0f595e91dfd7b23f597bd15dd87e3e041831f181362f68366042a3ba2d6846206089be28b8d1635585761dfa11e30c987e0da958d1dfcb420c0457734587c60c08b428478c3630c987e311836b3f68fc65ee41831f1846204da3ba2f683660428b5a26e82b61ee830200f804a2d082a20a98182227895e30a832a15d8b1a52d92be6c28a2a17082522f08bb634c8ebe0c18dae3d588de3caa15a0da83d65cb436b0da9926677971a65683161df436b2cc8efe2d599ce1918fc245a836a46399bd237cf1645495d2596a21e5918efe7de457704d87ba12c8d7646988dd060c7c611881821729aa20eb81362f6836604283020a882a6810a3ba2d68b421ee803e12c82b630a8f1615d8b1a37a8a2a3268d324018ac64a3d1525968fc259751533f48fc65984ac72b18f2b3f48fc62e28f2a87c99e12b1e15a0f586464bd8ac63f0888264e996e1a79f512b1d7be64d98922b19969191d7323f0972d15dcd7637f8a2e3698da22ed8c21060c7c604da3ba2f6836604283020128b420a885761ee803e12c84626a883ae16c91522c692be6c28bb630a8ebe2588db619181824238555454c1368ee8bda0d9810a2d68d764698a2a09d83be2374c7f0f595ad237c6a62378fda311c3d680a48df0f596751a9d58e3f6958915dc46204da3ba52d85d691b8daa37f43af04281368ee8bda31b8c7e00c80561f3a06e1f183ae0c083650ebc1362f68bc683da3d235d410b15d92be2c681360eb87ce5d1810a1a98c460f588dd311cfd24a548df3f492b11a9d2aa0f5928d042c7ba1f18c92322840631f8c6e10390660c7a126042931e80093324b292fa1a7846e7ab410b0c7a1261f186a641987ba1f18c923228406) (ReplayFast.packedGroup 6 0x83c52475bf96f23bc96f947ed48657d51db2518e5e08e959d424c5da12a90e907fd0920f581fd456cfd23f19371424d29a3f491d93fbcb1a35f47633f887622de4a5f25a803601682f28e08b8107fc1fe2974b534248fed07fc1fe2d4932e4d5914768990932f290912d4d1da3f481fe4cf91da3f18fd26bd9371297d24e476438f47e915a4518a3a25e8b5249e838e29751db07f933669892ae4a483e64d290664974f0f1b8885907fcf0e491936a4a49ab23f0936e07f9a3d3c3d24669093624da92926ac87ea00d8c86323805a25b8c7a31a80463c38fc24db92ba0f592ae0c7a12224795ea4bc86ea4c884b64bf88c61f387c64b38462800846e47652bb4a483e6497524749197b107fc96a3238c6a614a1223f881fe2de524749192ba0f98fd2499524749192b94b6c31e84952bb3f49299491dab24d792463f192b9491dab21ee92466ac831e8498c364d79a868d9804631e84b600d8c6a1f387c60d88d7e11891a63f192d94d7c7ba62f891e61497fe6a987c626c935e3f4871a4ca58bf0f5924f3f492b5491d2466ac98be0c78c3600d8c7a31a80461f387c61ee84628d984b22f6836235f924d62fc05201198bd636c91e5fa524f469924d62fc91e4bc82465ff57b33218c8e3258c7a31a8fd269793654d7cfd24d7526b7c6858278d4ac32f697b12a9cb160728aa526dca3a26d91fa1808ac1250c9421078336358524b1908245491d24649283ea49a583b60e9e321599cb542ec50642e589b3038c022f358973638cba375a07e8aa583b161855e738546b36aa2ad38cc3d65cc4e2f3e59469312ce2e3128e3160de45e3f499b160ccdf66ef582f029875a115582b32989e2080582713f9c29608c2626f8581b0c0802691a580705aa35a45258032478916256d8023f08959600d8963f498995fecdfa3af57ef70284ca784521330d821e5ce88ee8499212304837a2e98bca4c18c7234885521955213087973a23b864a196837a48457d7251821e92557c30c79b015a4d69217985fa7cb569375f85e27564d538708d511e9c7a6817a4b55a3c90a8df475f1d7a241569c08e62f55a305a9fe9565e07e10a54db01b98d9500c9128848e3e81450eb11b90e94bbc63e488516f1e592213cbc3563f78a2d3c9c32a1b69ea91dec77a60d4d0f2c68d0d1decf2660e8ede3cb8d423f48fda5019baa5fe92ee60b981a45b98061de969224795a64bc97d65fc846e23183ea5008b1a7b652f324791e20558c1e6f9477b3cb8fd2501916e60183a64bc95960f587794bccf2660e8ede3508fd26068fda60b9baa5fea4a643683de0f6878e50094da8f5a4dd45bdaf65a483d6569516345887753cbd5a23cb92f245b54df12a92223498fb54bcd4066bd94dd45bd40656888ba1f183e65364f2f5018962247a1fd3c9cf2e5698f2e3f495a11ded5a660d891a6ea97fa811968e478830682889623d58c1e2f28f2621783c24bc916e1f1877945bcfd20c5980288d916d5a3cfd260a4f2f60d94063cb891e5374f2f3cb94df0f592f35f0968d3cbcf2e5379836501985284897ee8fb89614bbd2ee3f492f15ffc3ca0f18bca30796e95fcc4aa28884a631e802628d57ef50198366bd9241537d8223f4982543ac8c67aa505b43a905a1dd4f2f5019baa0f994da1f18f2d536d4de3f494d93cbd7fa60d8f2e0f597ed3cbcf2e5ff8fd25fc57ef2d18f1660c97ee5a388823bf9af624788ba88da1a67d75bff31d8d7d5ffc2c687c57fb5fe8fd25ff5bab50187ba60d8f422448fae3079baa3d089123eb8c1e6b487ba3f4a1196ead4de6b49bfd60ed83a6ea94056ffc3da5a45bab1f3a28960ecfd250187ce6ea583760d8fd23f1983960dd83660c5bab53683e65685b633328ea63805b0b20387221b75aaf9348249489ca7e48952e302892e16a8ccd26fd5a4f2f3879e8db5a2f2f58fe1682c4d233f89e201b8cb693691a2373a2d9080c08208059e73099901033c0ce0d481411aec29a1ae410346f91c6921900e04059cf33f989d672c09680b55272968b4a54959c78918e0d66dcc82383599f1d78f1164cc75e354592f2d28082483c29a3b38706483515780c84292d4d1562d4590302ba1c563edad23079a2d24ec21e24e58f72228d7d455d16a45591f963bc37e30858e3397959f5679c155e4c03a075568364c8fd264b4bb70c78c4e2ed917159bce5e3ec48eb1659c51235ca7e87648d323a88d2235968123ad66e23a9791637ccea8cc58db32aa47d632c37e3da89362144daf3418d961838dad627c47e8b58d4561accca37f585b3f09469615d2161719405613c23218b8329612c0de18984a5610d99e3f48fda66857c33f49691010c04201382455add7b65ad57bf103840a21657bb5ed96bd5add6b65b057b75ed972e3bf97195edcef63be971d5adcef25ad57b330c9a4d3a5cc5e3a557877f7978651557af6d899aa6658efe63057ab101840a194578f610984e62157873bca1095dfc42692ba2263ea56772c59225597d21a79a856a))) (q (q (ReplayFast.packedGroup 6 0x1728a8a875409717188d2173401319c8012025827a6cd4097004836a156807e0239b3a32b871610c906e824867269d9b3609f96a269440130da855a01f808e6ce8cae1c584320049b321c280966bc41af05681ad025c08e6ce8cfe1318672025905e833836a1048b369309a7626782d226a499f31b8cde77685cd1c2c67202584f2034814a0b4ca066cd420333f8d49004c36a156807e0239b3a32b871610c906e366906a40e905e83386721048b3e2cd8b422d28486080945627482d212e84f26bc8cfe9309a761c29a2a0229a5206682ce004829a5fd9b1e1da86e21c885c51c2cb360c387ca62e42d32958b360b49455023c6720da855a2cd850a77e9b320218cc6267808e6a6870a1cb9b4e2d294561c5843241b8d9a40f84860808a5627482d305491520d082d2066a136694472f1d286b9023c99e19c850a3048bb20d5808e050a22e0349af20ef84be8b3470b6c8899e19c8b3677e9b323318086142836a156870a10c906a40e9b3628681520d083960b282d26c78b4a6d3872e1ae499f0da84122ca85c6104836a19c914e6a68b3677e9b3233180861429b36286827a2678d7a69d88d23458d0a6d39af26d187164b1514f2cd8b420d5808e0bd4b2b19c827e6cd499f09f85cd19cdb36683806a135842241890aa19c89d22679b3a4538eae2ca9a7609791b275f9af146cc36a15685f21a291b23a79b4146cdb3a34290552cada0e19c899e6ce914e3ab89d201a84d6108906e403a0920da855a2b59e562ca8b1e6bc825609d8a5602f9a5206d83e603e514f68386722679b3a274806a1358422417a0ce6d198367249af209784f63459a7635e9e323a19b4119cda0e01a84d6108906e403836a10480ba69d867269485ce09980fe02f9af24539b3a3328eb246c467368384d601a842241b900e02e9a7609d86726ce9e7e7aa9e323aba13d78cdb3a6839e326d15eab39ea13e3a49b4579fc36a1569e7d19cc4d601a842241b900e02e9a7641c919a417a0ce32ba31a6d1924a6bc80be33f91a203f8672352514f0da855a1049a52173a05a6d18e8e453499f0da8412268899e1735e7f2958a7e5409b31795c4f657d5e3301a84d6108906242a905e833836a156983643d9af26ca863a4a25d7f3ab84f63605c9301a84d6108906242a905e833836a15698366bc84f63458d7a6d08e861a285da18097de69d4d7b3328eb235e583717da405267cb3627489e26cc8a7a26744230da855a7fb84223308cae1bb9b4e1ae9b39268cb3626855af2cd8b421d195ad581c74678655eb60da45d4cbc9e27244ecb3f19605234c74a75f46bb2cf8b363b2436b79f836a6d3874a75f95ea6d0436b1de85861629a526d0836a12e84da12f84d66ce9af2683840634587f68df9dda795842f1e586550dade7e7aa8b362a39b3278c8cc23048c0e3028bae2fb842e1ae90620c3895e42a9b2a3eb93f27ad889a1f19272234932e0da8e7a1a45eb72cd977a7869eaf2d29a997aac6ee1c59e1a6a646bb2cd8a8e6cc9e323309e7e10b905e41286ba7869a9a2d298b91aec7221d19b1e6a686ba1fa88b579fdb221608779795cb3e2ce8cca81c5e332cd808601d9b322a39a51268c9d22789b322689b3502ec0ba09780fd786c09a2f75ddb0228b3a2d0816a8f65dcf2e5a14d760c5627445cab72a8586165856678f5cab72a9cc21579ced72ac56a1629ca975fccda3c75d5b011805208f58373f19835254cbc23e98ae1252c94a8e5895120ec42a2089fa520dc83a20d5d530dfa065753c9e2260524b05a82762b580de492531b2f29319740cf6a91056a301c96a1724c06e936501301b9011723c07e9215503021950164bccbe64b57ff24797fd5dfcf425df5c3b161a29d261ccc6261416715a8165707c5a6826516f18f916d1aec7061ae5b633679b616c2c7866c248d709d88d5705c2728d54e231428e21080ccbe0805bbf024a4bd4a2c4f64a244c33b484c16eac63291e582702498256e6c5ae8f9586316f9861062c18a8e74dbf0628dbd69ada6a07f5a6f69b81fd6bdc66250157ab18997de31ca2ad30fd7aa30f449b5ea8499266cc262665a630e19b99690c13a865475b1d680a60bc498702189855a3cd1613e968e1fd59530c7a27a5064f6f022a0091b4cf6e1b458bf022817265457cf1409c29540ccc654084295ecc0a61d384555bcc0a22a38a96861a02d57dc6428ad482332e9fed059c5e605985351cdc73620882ae5f3548f0fb95f54cdd3364e283ea52353370fb93355a2d6520f9954159ad5be0f994f157dc3e64ee538351f95f64e0547f51f95f70fb83e64e755eb16287794dcc4ce72f93727a0548752184be1339e7d521dee61369e194fccc363088bb20f0537f7239da24dcc5961de536b102802a014817e28d535f1168456318802a154535734e85460de83c54cfccba8aa53370f993b14c8d3224cbc3ee5a2532359a937d4bfd2fe7be860275352ff17d85f276052bb4fc8fc24fb527b5758fc2576525f18da2dd493c392) (ReplayFast.packedGroup 6 0x23809603c874242e40f30049aba02580920238c0a2cf8b362d08bee6ce80f26cc81a669498266d395ae1d084fe6a6a25e2d29b422ab8a5a5e998d613387066bc9b1e1e286e1069c1a60049aba025a3b602341a70049aba1d0808d03cc0126ae808e33b80f216da11503ccb360049aba82980962819c360238c0a2fb8aaa16e874247f409702380126ae8c0a2cf8b362fb9a0e1d081a60d081b66ce80f2138809616e9a526d082663a682c26cc9c368298aaa2c38b1289b945e50794563be9b4d0b0ca5a40441b70049aba02387426838c0a2cd8bee335872e14086fa6d3a05641f92de8ce802669485ba6cc8aae6a69b422968b4a5e998d613287066bc9b1e1e295dd069c0126ae808e1d09a0e3028b362fb81a6335872e14086fa6d3a05641f92de8ce8062694855a16e9b322ab9a9a0999b422968b4a549848663591320ae902a06d41a70049aba02387426839b3a1388096694826603c855a16e9b423288e9a0699b32278a4822968d9a47791c630e8d49069c0126ae8c0a2cd8b422fb9c3682980ae2aa82fe2c38b126a6938a50782c251540f36ce80960049aba02387426838baa2e591fe6cc8a2e27881a6234a3026d380f26a641a76cc9a523028bee6d08aae165841903cda0e0049aba023874247f9b3227884e22cd8b4a5e8830e65d409768384e20049aba023874202785b6268a0568439e1a119993247f84e66d09a9a3279b4e6cc9af23a6982a33f9ff6352408f0049aba025874e03c81a66a6808e0259b220049aba3048c0e2cd82ca10d940616488726d08a8e6cc87261d488566d38b4a65142cb03c80126ae808e0279b226189b423e19c2a6d340f30049aba0259b220b29b4216487521de84366d387266c780f26a642cb0699a9a02380966c880126ae8c123038b3616f98622a39b321c9875213f85026c788566d39a0e6ce867264b8b4a278a42e65541a76a680966c880126ae8b361c987520c39b1e6d380f30e59b2202380126ae98626d085923e1877a32c80961bb8b3664b88966cc910670d8ffa29581ca37893ba19f9591023c0966c880126ae8b3669480f202387261d49a9a6c79b4e0e781a66cc82d282941a73df992d03cc0f22cd830e68380126ae80966c89a5216380f2069844e174826610082f66ce9ae20b29b466bc983617d84ca4b942f76c89a520049aba025874e6a6839e03c87c616384e20d194750b2cb3e2ce8d1644041a70049aba3b784e21329b3a6bc8cd634587ae812845d03cdb22694858e02580126ae80f21129405056c7965b640f32cd8b4203c82f66c89a526a6839e02580126ae8b361d49b4e56c9b3282982d22cd80126ae9b226a69a520e780961c99b1e1d49b4e56c9b3270d8a5601c858e1bb9a0e09981b640790360d182c903cdb22694858e02586ee0049aba2ec8b960d080f26a680720e787266c782ca40e90220699a760d980720049aba1008b3a2d080ca017815a49340f302580121d39ab9025cc123038b3e2d0809621488561e186e1025db222cf8b421b99b1e03c9b2a1fb836a0259a0e0049aba0278b361be9b3a19c84e2268978a0c399410dacb420049aba2cda41e6949b222cf8b421b99b1e03c9b2a1fb9a9a0e786f657040f32cf8b421b99b1e6c880126ae80f21da8422694858e1e59af20da80920299a0e6a684ca0e786f6566843a55f436b69480126ae91e61be84fe6ce9a0e09980660da44236c7809668380126aea10e6d0809e1da86fa1e59b3a6bc84e23a68ca226880be33fa2da5fd40f32cf8b421b99b1e6c880126ae8b361088b3e2d086e66c780f2694809668380126ae809e6c886fa6ce84e21ae84311bec50238646bb68380126aea10e6d085926ce89a219c97e210f8f1e6348f866d346732cd8baa2e58a2e28c8a7e70d40976c880126aea10e0259b426c880126ae8b3613f982602392de6d39a9a6cc8f862d298e5025c0126ae84fe02540f30049aba06480f2683809213f91e503cc1922cf8b421b99b1e6c880126ae80f26bc867213986ba029a46e5ec46bb0049aba1399b2216381926a6839e566957e91b84e200996da6ce46730049aba139809503cdb220648b3e2d086e66c780126ae8b3603c84231bea26e6d340f313280f20049aba2cd8baa2e5842210c830e19c9c3682991fe2b28a3119cdb3a03c8baa2e59b3228b89e262c44336ce80f20049aba2ea8b964b79b3228b89e25dd44230049aba2cd8cd610885021aea33a6cc977a7ab9b4d108c0126ae84022cf8b3a2cd9c3682991fe4b78d5e37b85d10dac4ca02f80126ae8b365fd908640380fe27489e28299b31025c0126ae86f61be9a9a6379b4d023c0922cd8b421d383560bf40130049a9a4538671004c08e6ce8cae19c836a1048c122ce8b422ec807e0049b4e10c9a760ef8096136826202284224179072833919a1319af210184f2034805e6d591524f089d20eaa31a6ca916e6d144c733fa4c110cdb360049b4e19c836a1048b3e2cd84321d288d21738f1a31b9dd910cc5c6)) (q (ReplayFast.packedGroup 6 0x28ec69e30249ab00998a5244c3e6528480b0c28fd219c8c1e20246732ca8671201c3ea4f546730d283ce0c288762e586fa2fb869e3da8f621b783d63f48c1e6368d1e5a98f662018fa219c48070d283ce0db8f560c288762e586fa2448bee1a78f6a3d886de0f58fd230798da34796a6231880643c8c0e4aa92ae39e8f667d39b5222e8be615689aa36c8e463278df65c49f6628f8a3a3de8dda7db91d63c59b9e339a08e2d19e4a2619f6126ac9aa85c4d1f0d2830a0f388761be8c1e63689122e583d62fb8fd23da8c0e4aa92ae3d9891a39296ca85c8df64904c0f4aa92ae1a7836e3d98f562fd9b8659e8c0a5a9891a392830685c8ba219f971a5ed82c65a64c0b231846e4584bef0f58c1e6368fd25b44b970c2834a1be8c1e63683d63f496bd2cac7ba1be4abb0f592a1244cc1e1be98da0d2830a0f589123f497212aacfd63f498e9282c3ea4f346fb1be834a3078a0a1da87d9282d1fa6b483e653f499f00a983d1bec99e2fd8f621be82e60b68bd66a9834a0c28a0a3078c163038bf60c797ea0ef8f9e03883ea3f4943a4d1973d267cf6a22c834a0c283ce21d8f6230797ae3c58a0a6b486de7d78fd22674a0b3f4a341267d8c21a7990d0f3c3ce0c28f6a3f4994923bc91e3d88f663da8c1e2fda1de6b488ee848832a5ff89620099b06867905222e9b568e28f11238cf662fd891a23843cf0c2834a2308fd20f583cd238ce4a19fa171230c3e60d2478f25b81fe69b9d5a3918af10f3cf6a307950e63696e10d2c30a0d28f6a3f495fd0d2c3ce0c28f623da8c1e23088e21b7834a63689121e38fd257b478f21a8c163d5869e3f4956a593837223288060f790ee4ed878e93781ea708963e07e95ba2468e4a7da9b522ae91910d2c30a0d2899d238c34a0c288e2267cfd252449133f58309238c7ba0f348c30c28fd257443cf0f38309145c5166c1434b0c2834a0f3cfd2584434b0f3834a52b83ce0d0a2390f3c30a3f483cd225c50e1f7480b6b492711acc3da55a43cf0f38c1e6b4834249c43cf0c28f6a57f886a0f383423d88c1e3058f562fd95ee0f6956a247880a3bba0163c49b9e3398cce33683c20ca8ba60cc974e0ad82f2282a17a44a90ca4318aae83d86b248c962e5889bfa3e283ee03d8a4a37493b65d08779202c3421bdcc1e2fd83c20ca8ba68674517247832a848a19d0f3c3426c1830a3f48c1e0f69ad255a430b0c283ce525851630783da6b4956d19fe3f22aa45170c288963da96020f3949657c83da55b869e3d886de19f92964a696163d98c1e2fd948e84897fe0f0832a23ba1de03690522f295be6c187de1458fb65d3a19e870a17a44a877a267a0163338cda5d0467f0c283ce525961624799f90f3c30a3da960258588963078f56636956e0f388c2244891a57c95be596869e0dc917a5a790d243985e620243cf0c2961630798da55b88963da8f561ee965a58095f2238885e258430b307830a2ca98da2258f6a653886622c8b2a0f38f623d98f5663e86de644869e7d686f62308946808867e61e46f72ca86f60c24b2b0f388963d88f663da83d65bf96e62198b2a244891a1b796d65aa869e19cc95e7d685ea18086712cec3ea4f64b2b2258f6a0f596e64ad96fe4ac830a0f38f662fd972e1ee96d61c6971e2f5a1728fc8fda5c98aab3ad8a333348cce3f849ab37d8eb50c2c3e62258f6a307951254883d6530891e55289aa5418a3243483ea0f093920c288ee42d88c653c4a333da95120f594c23078f564398aaa42649ab0f594ae53043cf0f98a320f385730f594c10f3cf6a3d88c1e0f39ad21b743cf28c89aa0f98f9a3e888963da8c1e0f3950685785710f3c3361ea83ce1ed95f515cca320f9954a3da951222589aa3e88f622fd871a54da1225ff832a5d3925e867899e0bc9b9e336a17a15c8acb17387792aac8c653c88ee0fa939128ccfa226a8c1e5fa87ba28c83d65b54a333da8fa230797ea28c8a8f0f596e528ccf6a2258fa226a8c1e5fa87ba3d886de3e68c0e2fd8c321a783d64ac92b65cb871a5c78bd61be82e60b683ea4f687ce0d383565798bce347817642496aa85b89620a0864a16a88b926ac3e63e88c1e54883d65fa96fd268c8c67c085de3c9499f2fda1be2978f9a3d88f12409a19e347829e626489730795d6225899e5b097ea0f994f9267c3d6575489757598c624788530f596c11fbc5c61d2d2161de472f0308cfe17c989d19fc67e416470b45c83651becbd65d346f730797e9182c60a1859ed11aecce285d467f187860e19cdd5e4149efd175c92e71945b71f291f916bc62634e44873ea95e910ec6021a2443316b8779108ce863638a5a37643971028b3e2ce8395106dac61369b710e7c39e13684d668c439f68084e26b6439736a92c10dac4ce13142ff17587790bdc4e645b42d300e8e710b2c8a2501409701c80950b0c79618e8a2106dcd2218f84b5069cd960238e8e33e90a24458e2503ccc0e2eb8fa9025d09e824924d023c5ea8c740130049aba) (ReplayFast.packedGroup 6 0x3138709579cc6a32397410b7c946392821e35842330bb82de08c4e5325b8972579480b2028e515efceb20a457af07f8b0a46457a718a8e7524bc37e24b97be17549972658b815e8e1ea0a0579f1c887265e4e2761bd578b2e887a95dec1fe85b57778fa87d55d0d0d225ca0c607f573f00e84b55c9cd6e8ea412f04b850d5c7c0ca1be571b342a1ba3724d633ed8fb22f28d615c4c94619556a324d837e216569f0229152075562f29a8a863084c1300f831a806478f25c878d08dcc120ef422f08b823601755e337d8d663b140ef08480ed55fc936852553712f9e61268d62e54c89a241995e140be3ae0a349a355f953256695e254d831e63692f224787ba30783760de902e5ff8fb239c8f3689f86ea1f189b25a7869e26898863f498815a7d92a3f499255a6cb0a70446731f1867159bc91a59b567b0099791597c7ae592553354c962d213cc16306884d592c15648a4c0f3039ac158fcb1607282920d58dfa2c58aa64fd963d591cbf63058aa158fd63e0a4828a77e925e3ae563f82985cd54cc3e654c562f5928fd2591546f379946d579caf207f55e30f5971e3f4971954dd5363f08fc66764ff306f8ff156cc8a214a98c954ce14254c559b5668fd63f499d1566d9d63f699d955fd95e3f4995954dd9de3f499e1549c18a20d51570628c21261d156261551330d86e21b6a4663b998ed543c6e21bc55070278e1953fc40e10086f153ed8a263188765714aef0a3808a0a24aeb39182222c28aea2bb8c1a927526b5e58fc65e748572fe8855476d1da160858674651db79c858e73151b31579f2915bd26a476856e46c51db4769e613d2ced23d254eb0d895e1539c17200254c772b859679454bf3199bfd52ee20287e54af288a3760a054a33e1856615a949f74b870673f549b2788ca53e6cf863e654771f0845d515d8621f0a10d507c4ce131c5f213153db82d91a1131e0b613153c312c92e7009803a0784ca702f8cfe855472f3298f4e1cb4ecb3b295fd4b1c55e76f52c3859850d4addf261809d5540dc97240d52b33aa82914a8dc267c9924f60d9e91490dbd27459836733523313b8d168fe521b434864d476c56249a51b31579f19464c96e25c8ae207f516b1de9163597921a158859278f514f14096cd427d09e1de4ae725b897207f8b0a2b94d573908d563b0513305c906d2b9cae26418e4e36f8ae544adad60a0510705c93e1440c3e60f6955543cd0d23af50ef3af8d0a3b150e7782856278450e3160855e7a4503725b903607f50d339381fe53950cb01398fd431d0c674685667ca50c7163856273c50b742d84ce1329bd942ddbca1389cd1428c2864978ebd427d09e428856676050a34279f221639ced427c592165856a737509b012802e078506f02281e1244c5f27a446cb24486c9416e056115903f0248281408cfc653183d640850372c28ae50c0c032015830140ac03e0098301408c3da526501f08c8a35404c93a484821e8f74f9f3ad8b1a6c64f9b77185967254f8b73c85967d24f87159856a7284f673548fe11ffdcc61599e410abc02e0ab87fd3d5ce8e15a9da13c7e11e35f4f1b012802e0744eef00aa2190e8c3a279d855e7cc43a315a83a13b7ccea35a4e9b02484553a3ddc61629d89396ccd635d4def032824a091837a5fa8f5d34ecdee34e93c137bc3d60f7939936cc6ee1f1913a0544d9b3058fa22bc44536d584528e347831e08d5f55596720f9949e357a02935ed0f245f47830e987820e98d5f3f4a2ca5644d3b0f783ea5554d1f026a26606a8be50ebc3ae6064bef08882892f9cf6a216477f1df83ee8bb43871538dbe15283863084b2b1529a6215349d724d9d51230c6360328ad609e86f9225ccb601e897d1bec17e09144df32b84de7fb451f31789d50f3c06614743bb1029baa68440db03683b90d2d8723f698750c2c1fe39aa16a398422b15a825e17981668308689055c30a0d2867205583ce08a91da0f98bed08ac6720d2830a08a8be51bdc5ca5978779145e19e0be422b08a8c1e0f386fa2469be63ed422b1be83ce24689623da889649783ce08a8f6214581fe39688ba23085161be83ce24686723d88c1e2fd83c21bda1224139b9e336974e02685cd230c6723079ad26c148970f38c1e1be891a0f1480b3d88f66396a1710f3c15619c83ce0d2830a3d58b2a225880a0f988c23f49531230c3e63bf82c62d58fd645a94ea5a090e23474897230889605586720d2830a2fbc3d63f594b9225c6fa24786723d894ae3078bf60f0832a1bd8ba60cca0163c49b9e333974e12d82f244a8895244c3d624448ef3bd9271055c6721be8f623078bf62fb891e05594ae145a1220f083c62f283323ed8e4607f88ee091899e5d39b05055c6728e681566c148e3101840a19341571be8bee0558ba247681fe19c8bf686f88e1347c8c64264c0f3d88f6636ca171145cf621be8bee52b86722fd8c6e3c48515302e00a00991492fbc6720d2830a2f9c3e60f58b973f494bd2cac672202a239)))) (q (q (q (ReplayFast.packedGroup 6 0x9786021499ece1dce0b660d452714985af2c59b29149c25e0c5c4f64e641eb1de9b1e25395821bd82fe05c827607a9ac679a85ae3639e1214991162ad8c0907ac77a6c7894e56086f60bf817201a858a6df9b7a7e98cc616b9ece60d911641e8ab6448897e2768c0a60d908244385f607a877a0bf817218b85268938d8a28f8e1e154980e1fa915e23d88f20c5877246145af16ba2ae59c837e8514caf0408a560bf8a7e29a8a86072843a1569582693443b15695821bd82fe05c8e866b29ac679a9e5e3638cb637691ce3fea0ce42c983610e90f67849d3e32b9e593a1c55a56086f60bf817201a883a4179072418a0ce3fe90aa60d843a43d9a9a1469b7e6e09ece7e48caf59c862620d83b70ed98e5146ccba3cc41033a1851a1de81026cf49831629fb5040c77a3ad86f60bf81725609b1e0409e666949d3e041917679741031de82fe1bd858a7f08cae33e810275c825e18081067e9869242b85128c682aa27485767f4410727899d1040ccae162806a09d9fae02680a277a9fa6278a31a46f91c60409122723900e02f89820419a322d186625ea86260c39871146c51a79895826ae9fb559cc6268ef451b1568e860bf95826bc851a7f39fc679b8ca259c451b560851a79a9d727f0843a5d984dd146d58236398967999d3e3288cfa180843a42b90a642a8512465919e3518e263ef8519625d58232e933e41c906246690aa10e9d6e6258e7e27489e215d9d65693dfce6939e6d59cc06a59c5af30bf82765608e863ad826e4ec4e870bf8e866bc9b3a6d0c77a6cfdfb61629e616cec55a6cddfba60d907a4189b33798933e7ed5b2b13d95896c8c25e75a5af356082fe3a18ebe56284f67b142ff86d82fd3a1ce864899ad25609af211a5b1f7f3858a79b5af34899ad2694452734185da18ba33e149a24d65dc40a80fa4d54bfd582694846b11a997675c92fe7f3825e82da30965dc77a1629e6e74f983617d825e82d51171de86f66bc9fce60d85f665d908a36291161538c4a18b8f928935af31629e6e6b6cd8e65d5ad31569ada3a7855a6b49adb7f39e6a60d806a2da88396b4c55a6ae9e6e6b0d83617da0ed6aec55a69350bf17b86853a1d5823a190be5624e873a1877a13d9a3368c9e113a1d0be3a195825624e873a184f67844e87156806a13d9ece7b48e8632e967309b93c5560ce9e3a49fcd42fc6f642f967279b9e1213d97aa74f860255e8622258958159cd0be1de894e1bd9a3213d8d165ea9a626ae86228938bb225883ca0ea96716aecd164b984ad698c58a75c5a5309d81dd68cc58a7b350bf39e855a6989a5242f9a316a6dd6675d9d723318f3168cde127b39ed2752933e5d9843942fc55a39e92261bd8d1668c85da1889a9a79a9e5e79b9d3e6ae8d8e32d806e42b97e64028f7a02e9e7227490bd6a6c5da01a9a9a20e906242a9abb09786896a6dd6675d9d6269dc42a5d990f568cda3279b9d3e180957968cc55a39e86f601a9a763278cce68c989569dd2861e78d1612b80e605ca4a269d825e35f8b1a4ae5a776a09a7e284589775c98963de9d79694c55a1bd93d26945a631568e7a13d9a537849ece693d33e41890aa09b8695625dd766259d7168cc25e4f14c3f13f986113eccca1029a1603487f613e808a5d681aa30f44fb13e93d1657c25a61950f3032995d35dc0d26838d161fda37e052814227e8a1e0c98bce35d8f3a43c5a130d5a259683c0d213e90f9470d1c22a8430b18f8309678cd2236d8ad64979c621098e75677d12653659db2ad8b21675c5be45359d301b8caa02ea1528c659c71e78bcd66dc0ce05289f62859a4d43ec08a09f90f9667c2768748b2d65dd8369058e2910ec25e10e4e7f39fa315657c27a052595b3458d7d655ccde6fd59473358d7d4ebca5a4eb59432518e4a358592b032808a4528b0268a41b70b481b5649ce463668fa9644cdba41458ff246896163bcdaa1e8873b1ce8555639c5ca6a387a28514f573198c823804e8f3d5855e3a34a470bca4aa8a1484f29197564f8884d635c88e47e58d315688b9631cc6666d4d532f591fe3549a2d630dcc21c09cfd50cc196068943151ec1ca51e57f78df82851adca422bf86b65fd45d70df85d5365cd9602f8d0618398bb11fa41638958b389ea3f5629c1de309a20d350d3f60b681b127bcd4225e89ed561c72248d4af330d896e25c81fe56182222bc8fa60f258a32cd89c26cf8bcd1ddc46e1dd57bb45191f95ade3c60a3547f095947d38acd0638a55e75ad97b94bdd5e64bd4f733dca3b14c6ccaa753493b24589392eccbb24c655e725b95e55a8cf6a5a854e716a94e5137c06a137489729688953dbc2723db589f037a475626ccae70e52270289225621ce3e38d8e4607f8c994dcc4be4dc410301f81013cbc35e3cb521317ca2e924ec93a484588333a999d5fcc4065fc587b33699c5613c40a613583f7798392743581b251880908cc946392a19208c8d615fdcff20a157e348d87095d0e17a87085cd1c2c31e) (ReplayFast.packedGroup 6 0xe804a014816a1268eb60c493b1126c4ba34596da12b849a24283124e943f350f8fd250e43377148f7a716415b000809e8e89582075803a05a80c20cd958a55e8eb605686550cdc4e6000431309b98210b3df9a3de9f91079cd162ec879e28440f77099c520599be1030d2b617a85e675d40237c79c4e7f0822a75b400300082fe008855a03080f668c84be07981f709f9e61079c2fe02288ae1bd40f700080220309b1e156958212e82fe1bd81f609f80f60799e6107dc08a22b41e713681071629fc103dc2fe09f8ebe1fd8d168df862289389628848f9266940c300886f6000807e04088f6135831612e894e3458bb215697aa8939d3e0f28105008d58200082fe1bd877a03081ca073802203d81e607b86f60bf8002560877a03081ca073802207980f63afa44e4ec963a19a95b6583865a600956607d9d6907bc2fe295958229f81f279a9e6e74f9e5e23c8cb607b8f3107cd58212f9ed27b39d4a23c851a07bcffa09890b21a341e712e80d205081e63ad93b219a95b60fe960d079da0e1fd8ebe1ee960d03dc0221de82fe03081ce072800212e86f605c80ca49f8af607f86fa6138241008c77a0bf80c2072958200084ba1bd807e04093d20089e6e7029d3e09793b20c58ebe2c39e5a4ea8f9203d93be4e9937619c8fb1008c4ba4f48d3229595820fc84d67149c566869be23638cba37681e6180831647391d64778ffa29f9c42442919682390b27118f9225980863128e261a3897e07c81ee07d8d0200888fa0c489e9030c77a1bd82fe05c80c20cd82ce798433700086f60bf817212f83360b39ec50cdc2fe000958287584da12e83361069b767ec83b7034808a09f99b50cdc0d20bf808a00084ba1bd81721029a0e1fd8d164648ebe8df805e14a86225d2a21259595fa55988da7e340c300080c279b84d671540c300080c279881e71359c49040c10270284e2799410313684d671340c3000807e56084ba0bf80c204081e679a9c0a74f8d8e138825e1809e664898d167978cb61a390aa4678dd63de880279c41e7040877a030800201f95821bd84da1359c4e6f886020c59c423e495b6583965614a8d6290f95fa55988ca5a04103030800201f958212e82fe1bd840a3ad9226345810279a9c0a7979d3e3638cb609786020c59e5a3e4868e42990aa465919e3128dd62ad8f7a07f9e723338c0e35f8b1a38b41030bf8eb6030800201f84ba1bd817210284d66f883167108f9204081d65eb8a36041c9620ea9561040cd16009809a5b684ae6fca39a1e2961a70c87ae1bf95d9030c00201f84ba1bd82fe05c8276189967261280de12b833631c855624990d501fd7ee13584be70640030419e62000810626040030419e620419fba0418ebe560807e56281027128a567ed8cba3cc91ce475a0ce81e882200085ae13c9ec501fc1021bd82fe05c807e156906e23d407f0419e620419fba04181e62768ebe5608a3e095958a13c88f21a290ae818807e7b3a30675c407f32e88f27b19d6a0308d8610a88227e7807e26983b528fc2fe84e86f5276e1d60bf43b77ec9ec677899ce3f78f4e7ef41e70409c4a041d58204082fe0418a5629f83b67f39e6e6c79c567ea8cba10a9502261905e41c89d22d1a0ce3fe8c3a3788f7a7f589da75d81e69308eb67b484f256249db0bf827e0229a2a49f87ca3c545270bf8a3e3ad43b70bf81021bd83b6156852662f9c09149c55a0bf86f616298be71443b70bf81062a18a6a29f8a5656081021bd81721de81ca1499aca6b19e6a7029e5e3638cb63768ffa42c90f679688360ed9d3e18086850edc62e0eda34d149c1060bf8a7e295958204086f6276843a5628c0a13c8b6a75c85267b34c0b56284f22da9ece7e985f610a95b6418862e42a90f67e44b6b14691ce475a0ce81e842a2089ec200085af17da2f510eca560bf8a7e27695823ad8b0e6838a3e23c843a16b851a36191ce10aa0ce8c29d6528fc50a49f49db7149c465658519041c1021bd82fe05c810671582cf022827e07541e74899a0e7ea9ed210a85f241890aa0988689041d58204082fe041825609d827e6f89c0a71486021628d8e32e97e64f18f7a021807e7169c463f79bf1041d58204086f60bf8172276855a0758062026808a0289c0a7149bf2711883a32e906a41c906240e8ffa46690aa14690f6710810670681e61889c321bf829a0b3897a39f928a71349db1de9fae02288f7702858a71448f317d860275245af75c85277e9a30a2da842910edec2752842a1808d850c5c6224a241eb07a8d8610a88227e2800243da0e68bd41eb7b09a767af410717d8685040c1067ee810204195826d08a561569e627ed8d8e32ea2a24cf410704082fe2a18a6a29f8a560c5843a1de81ea6c785267999e5e0419d3d149c58a6989fc20419fa510ec2fe2a18a6a29f8a5615681ca10e9fc679b9faa27895010c5d58204082fe2a18a6a29f8a5632b877a6c781ea1499d3e09786020c58772784431716b8315149c77a1629a62)) (q (ReplayFast.packedGroup 6 0x1839ebd2c0c0f230ca2123ed8ba28b4461b49f8b02311461318686127a4461f2718b21185e4d63ec460b1829ed27a48616752460b187860a1839d75187df261879d5547ad59256f846e57c51df77f95ed41ccc263c54ffb0bf827e14349e7100840a1bd473b1bd8db65e4451b1c9a431062c18a5498739111d57e47e4003000907211189e61be8519279d0721118502146c33226e444727984462259072000928e4658c3238d8e4a3918e3e302865e1de8ffa27689623e9890649785560a0828a51e803a00a98268a68b1a0539a1253a83622e0851a2684ffb69b8e4a38d84020278ffa70a9c0e2589222241891209d8ec633595065e7a431279c446000928e4658e4a302866a27944470008446392928d111c89641c800247789da47a928e10fd72636d9a6e14084fe0c387ce1f08ec62c5a0ae10f8906497828110fc1561008c0e3eb8cea10f84462e88b822918549005cde200551eb00091de2768db641c928e3918f3213f825e27951df41c80023fe91de30284e6140891209d8ec5477c00241c8ffa02788964a38e3639184e614087c23b18156302891280291aa452843e89496e941cd28e225907200051975638fd256451873098a310eec40a05583b9457d15e12f84ce799515f78484da7b2511708a9e91443df1a1779ec5442c42649750f7258909f241925d420c91a208507b246979141cd8fe41bc6f636d94a65e449c33a79fb51beccd637243333a78ea27f0411f36d86361be906a39d83320478c3634689c270d50534149fa141ac63646a505375998667b0503b741825a7594ffb168a2653e5d44250f4f930c387c226641070419e650eece4607f8e3e38d90de0ee8c0d32dccb64b24f771c9875290c4f3b5df8ab11e9ce4607f8e3e38d8c3262190de4098b3e1e94f3307f8402641a12e0929a264974e2f3a1825a38b4e8774384ce7334e7f0988e2f75b84ce75249132449d561779d4938ad9ba3f099bd389c25a17c9ccd244c5e62444e1f6f885e67094de30999d091eac7aa3ce90d1376cd0a6514dbb18c896136bdd3e75786fe74d4d7720d8961358cf768404d076c89c490dac36a7994d037849d3e799872e79c4cc736d8d225e94cb70fc866a2364caf02499fd312c0525eb81d5236d79a3f49795056cd0662e400323680023ad8cd60568ebe2c58b0e2be84021408d7e3458c4a2254aaf02780ae2ab4c4b07f928e303928e246891e09288f2302d5be3f495b92eccd7e22289812e7d4123f494152dad8f657a48fb3f19735056c15a23e4b5f01980fd2addd1617d9ccd24fc93e8844a372e78ba222bcd2e81d442305f9671056c15a560800210889a628d88ae58a85063358d825938a1e609a33a6aa8b825948ef22684a37000842242e8506024815a2768ebe28688961f189624a3814e6c69bd6246a2bd108c42223648af560960d108ca36108800205689da3af8b1a5eba0ae2258cd61008d7e6c6928e3458c0e6f5891a2229816414815611288f222b9579280ca022d29aa928fd9863f09989280ddea7268a5a77748f323c9ed217c9d7527acbf680f8dba8928b85225d6123f49615108d58210888962808ebe26e489728d84222748ab605689da560889609b89620c589ea4e644230008cd628da0ae05689da1008d8235f95ce3af8c7a3448d161088b2228f92ba27a9bd27149c46296944e3f1945127ac4ca7339ece4eb9ec1108e0ae56099da27a9bd27149c5623a9c467068d8e32d8e2a47a84212b3ded67b08b4a76b4ab76108a36000815a27695823af8ab62c889d2280889609b93a5225dbd27149c5623a9c462258d8e2968cb64494ab733584022c08d7e5738c7a34495ea28fcc0e3ea9926924862e6444a371408001284dbd27148a5a71149eb0999d167449ada733425f0979bd20969be1279d3b63f493b9259cc2e05f8ad218b89660368b5e2f349db174909d23ac8ea6f449833e5985a519425f0978266721497f0999c55259cc2e18b8ace20d9051082d53a552415b5608002056820a3ad896609c9ad603095b61959652583891a5958fbe59349670828eb6056800202795828e881d6875803a03095b6194865613a8f5e583890a12c8c5e1f18461082c15a560800239b85a2082827e09c8ebe03095b65ab86521958796577420b056800239b90ba08285a233585060279582100a1d65a780c22868ebe56d86526da8d75056c15a23eceb6236d58226e4823208988d056c15a00095826b589ba000809e3af967609d80c214088da22b865255e48db3af8b1a0008cd665648cb66a999a65f99922799985056c00202795828e8815a075816a19480c256d8ebe3ad922622b850255e44e313884ca7b248af12e8e1a33588ae7119c2a8ce87260cd9c5a6fc992e70c48af12e8e1a33584ca7b39ec201b8cb670aa33a1c99ed676b9ea62d28f7a48348233f4988919cda1e3f48fc667b45af5188fd2517451b6e29b662d29a9d126dc267159c1a177868642b90a6818a09e36b415b000809e560815a07781d6) (ReplayFast.packedGroup 6 0x32e9c0907cd58a07c8dca3b18b1609d9ad63634dcb45381f3562801e07c8dc33fe8ec507cd58a1bd8ae605c89e600783f642681f28598c3b1de84ba0a688f507cc1f289943f72c583f63af447f02f868642b90aa818919e468847e30e9fc136cc09e003891211ac46a0084d8f24485323ad4d873ad8ec600786f614388c257a8e4a1ce957e46245373ea8dc2437453357a8e4a4b2400f7149c26177868642b90a642aa062827919e03d853605a800e075847e2958c39149c01e6ac89e657a9b861bd8d6e35985263ea90de14c88f24b24cbb39e8eae4899c5671185f6361842932cc7ce4cd4bff01a8bfe4cf4c5b10a9c45280ce22033a11d27cd8fe23646fb79981068aa443b09b85de3b1843a709401f00788da11c868f258857b247878114bcca2278806e32944735f18fd28d4446b83b91a110ec312258906a240925d07bdece68c81ee78441eb7149c0a23d9c5680981e90ffc9061ce42bf4fa8fd24fb429b0bf8e7a3af82764899ad211a41f71628cba8aa906242a90be7e341ef01a922d057dc0a3af843a71540730bf80a26b4401f01c801e05781ee457982655e41ef057801e01ca3267b1415f0078072279800205784ce0cc9fc2133915e6099fca3de94624d999a245780920fa85ae87789f1057c01e01c815e42e8cd627998421bea36a37287ae5a0946211b9082878415f007807212fa326798401f01c80020079c1a01f84e2335a33a76b98420a68cd68ce9ece3a7809e5b3950607d9c2a1bb87261f19ed67a98f7a11c401f01f801e050c4ce1329c4d007c002335a33a1329bf205084ca7148e9e00741430e49bd101cc00205081ee14b80723b1915e8ea827e73383920ff9dad01cc52e07b9ece0508e7a15e80923358e6e42e855a1bb982607da33a1c99ed67339dae7a98f7a05780723b390ee4b482bd057c25639e827a3ab967675288f27b0815e1a3807a296981d15ec2fe09f9ec514bc1ee0509c1a01f84e2335a33a76b800239e9ece07d82990afded67b08ace296857907dccd68ce809e5b3950616881ca70a855a1bb87267a49ed67a98d923de8cb23b38dd647590463c18b4681b8acd07bc14200081ee13381f60af8ec68ea827e0ff983d0afc1f607b90ba1c986ee39b855a335a33a6098092050800214b87c631682be744839277a42bf0958e7a00082be09e8b163ab967623c868e42b90aa411919e2808f7a7468c530e49ded280ca020f9952d280daaa32c8dd63148d8e3c18a027ea42bf279800243b8ebe4b48d7e3c2939a2878b822688db23de9dee0af8fd254a4db366e935a3f1a4326704c5b07d81ee42e81426098cd639ba33a1c9852e1f189e609f827216889623af9036244a4322dad802285d02249c452f2799ab257aa4323af827e09e8b1a27688f22da92ca307a39a14b87e2148c2b245c41f705081ee12f81f60bf43ff1d39a120d589a90fde18207cce4a57a41ef39e800207c807d050c1427b381ee0ff9c1a6099ed63de80023a085220fd9ec9148d0ba36c8a1a7b143ff05081ee1388cd68ce9dae7b38e7a00081520ff8e1a1179c2a1bb87261f19ed67a98f7a0a684737b58ece32c855a76b85a27a4a01e47590463c182be09b93910ffe33a76b8002027829b0e49ccd054c26e0fc414356281ee0a6815227684ce0508ec63ad9fc2230982638b9d6e7f2898217c8f7a3929415050c092279800233590ba6098db21c987c628681423af804690c95b5054d58a0a681ee02480ce13383fe3b18eb66dc9b766099fca25881522c38a1627da1d62f38e7e3e98981054d69e49f815236c8a7e39f83620d58b825e143ff02489e65b38cd654185a26098db21c987c6286966688b8ebe011891290c895a192891635843f73d383ea519429b07b8e7a00081f307c801f0fd809e13384ca7149c4e5b38cd65419c2a15685a28ce86ee1c983367169c266fc9c3232c85de364a01e0a68ece473a09e41285220ff801e11c8c59562c0023a0c3ea0fc41f313384ca6f49c4e335a33a56241ef0bf86f605c81ee68c9e1201f915e02281d62959ec62c390f23ab81f107bc4be0bf86f605c807e02281d215681d61339e667988b0e43c8eae07b4b5f02f8b5d372e3261be8e81182ccd63728d82181860a2bd891e09255db1168456318a0f956dc3ea26043bf0ef91f9482d20a76455972fe9c6d562c3926fc54530e49dad513d4522085343513934155edece7b29fe67b554635188671558c0320754547349973e15155273489ade12b803a1098e71540d5423f4953d518cfda67a46176f58615517cfda67c54533f68fd662454133f69411183dec67c6860e7ee544f3f5934d3a0dfba3a09fb5290ca428a946137098612715544356a9d3d4ecc4aa1298c5e009845d4ebdd16733860e73753ab6608fd2661539b8de9fb54ddd76a3f4976d14ed1d212984aa14ea492317a2514adc4a612a803a67d528b3eaa49292b520f5d7a4ae3ec4d9b2c8814a0358d99184c60e706460748386127b486067c9520f7c49f96))) (q (q (ReplayFast.packedGroup 6 0x260843a25641af00382fe00784fe03d8ec60478afa07f8a563ad800e0bf89da0548002279801e12e825e0c387c22cd8c2623a8cee29891fe156869642a901a06b8c0e26041af18c83d608085f26a09be2721883601981ae39c420360093c9047c00e27680f63ad8db63b182fe054801e080a1ce18d8b223cc830e2f4811d080c0f600382fe054800200784fe07dc4ba09787c223aa0ae47f89d2156869642b851240281f62d79c866199d0d03dc46a003c15200380f6080824e074c33200787ce4cd827207281d2258424f00880f5080c0f600784fe007815203d850a0cca1d6022800e12e86f605ca136078825604e855a25882026fd8c62518890641e42031a5905242ba07a10a9e666199d3d07ddc527138ca208040f7054800e03d833200787ce00081cf0f9950103dc0f6003815200781ce09d8962140824e56081f607281d107dc962140824e560922609584ba07d855a1a59ad242ba07a316424f1bd8d0a18c906e11041f71bd817212e877a4f888f636d92fd073c01e14081cd074d4620428906246970224441cf03d82560038152279801e1bd830e1f387b61f0913a07381ca3099462055888a0938a9e25c8dbe5d59d0265c8ba246141cf27089e612e81ce1568cba25a8cd2074946241b891a20241cf1bd817227084ba1de909a40581e223d829a07d9b1e17d877103dc00e054801e03d833232c40f7007850203d410b420946103dc00e054801e1bd830e1f387b61f0913a2cd80f60da8c2607383fe4898a6a042946230c815641b8c22397a4aa862410b29a8c262cd86f605c946230c81563ea8fb26f58c222e8891e0428b790ffc9c24cd424f262824d0eec1563ea436b1bd80f61568172075802e028809a0a6836a2cb8b2602c8bd22fd8b8251884c23ea966e41b436b02684ba07d81d10a6cc66333950d07dcd0a35c8b9202c94622f08bf63eb891a41b41d36cd9c4903dc17207781d244f8c2602880b28048b85003c01e00380f609f850a3b140f7054801e00380223b18eb603d84fe00740f70228e7a12e86f605c98be230830e1f387b61f0913a84d855a3098b0e29f8146569803e3ca8b863718dae17c868642ba07a818883a0da4023142801d003c15200784ba0088a5603d8ec61438b1629f809e0c387ce1f081f615685a239e800e11f85de7c89f167c78ca201b826e52641f70278f1a0bc899903dc01e14080f5057c172168a08103dc01e3598d5a0088e7a05489e612e86f605c830e1f387c22cd8c2603d825607281c62c5877a2b98ebe86088f6253997636d85da434863202f85528938a4605792e220f869242ba06211d876e7d59e45057cc262a78b863b6884d03dc30e3098b362d187c21bd8a5639e84ba03d855a07d8eae489815e6b09faa2619e6d07dc6f63598d5a3af829a25a8a7207d89823418636497a2e235d41f735989e66e181f50a6c6f63af8db67178a9e07f8c1607d898239d863634141f727991e20ff8c0d03dc172074913e0288b8689180734f88961008ce7a00784ba01c8ec61439ad607d825609d89121a4802242b90a6818a09e46880f507ddad602781de075855a05a8db101cc01e140807107adb863ea407300784ba01c81ea3ab8c3a156829907ac072095801e054913a1f087ce35b9aa239e800212e8ebe07a855a32e41eb1bd8db605c877a405a2664f888f63ca85da02f869242b900a03e9fb60ae81f67644073007815244e87c20c386f605c8d6e6a88d6639e84ba07781d600b803602683ba3ab8b2201c81ea1bc883227741eb2cda00e89184c23ea8982259831101cc07207a43bb1bd81720078ebe054913a1f087b60c386f63598d5a27984120ee8b861bc89ea2fe9baa1b69aee256848317b9f8d104cebe000a00e13083ea26094f6478873907cc5020cc418730888360618e71054d84207c82fe00784fe00781525c9825607c82fe10489da39e800212e8d8e3b18eb62c58b0a36da0ae14b88ea6418636497855a10d869642ba062823900a28480be01980fa0d087da1da84261208cf639d4a137148a1271191ca66091ee62d48eb14b88ea414869601e90ae42a900a4068dc22d789e27f0a4ca75b4dc3713995e6f848eb23a85960689fc275c9fa617c932d14bdd0e7449bd214b9d0528fcab682d9bd260d9d15054c1f20bf801e13f81f2363801e0548ec62be89da3ad8db60bf83f209786363cc95e927fc3e64e1415300781f2363815212e800239e89da3ad8dc21568db63b182fe6f49c4e6579be287386363cc8b2228f811e27f8a11370c77a64194327219d0e6f4825e17c93d9363c1f211ac01e111c5020bf415b02f815907cce7a00784ba56282565c981f215681ca11185a23638ec6667827e244802211a98666f84d8f0078502111d58a0078dc256281f2072855a00797260958e7a12e9aa2111827209d8cb9111d58a07c81ca007855a363813209f8ebe14c95ea17684461ce4d8f5c99aa20958e7a12e829a3ab8cbb1a590ae81e9b32316cc5a702429b3af829a) (ReplayFast.packedGroup 5 0xbf84ee335811e3fb800227682fe13b93d2059825e3e5416713b8a1a0249ba503dc0023ad84f657a80f605c8eb600081669289285059c1663ad8ebe00095ea2c688da03d811e3338b166b582762c29a0e06486226508fb63ec8ba22fd8a3223283360b381ae3de92460ea9d7106bc4d679c41670008eb613d80f60008eb63af9a0e4f481530c483f1047d3d23948d161019026303a396188928503dc0023ad8ebe34586f613b8cd63fb8eb600086f613b809e33580f6047896e07fa096312411f345840640985368e5967a5b640f73ad80021bd84ee0278e1a0a584063458cd64ce8ebe03d81e648c40f73ad80023af9a0e0c48f9502ed10a71840875498441019cd22933a0bd008c0920348cae3d18149007cac247e400f0098bbd000c01e00882fe13f800e007815200884467b29ece73385960bf89da3a7800212e9c1a099830e1a590ae42aa08e402901a9209ec20199d4a021957a2dc9451021cec63ada1ce06b863636d8f3226040670198266165a4c602e89d2047402300780f613f800e07b802255e9ece7b28ca203d81523a7801e12e86f678481d268c817284d825604e93c615d8085008c02203dc1ee054800e7b38e9e00784ba03d850e1f387c207c81f6168816609d9ec507dcede55e41f33a7933507bc152003801e07b808a0088ec609f84fe07c41677a4856a7528912400816507cc4ba1bd9e1268c81720c381d62d18a5629f89867b041ef054800e7b38e9e00784ba70680f61439eca3b1830e2d181ee09d8b167529ad644541ef328809e0579e9215a8d9208a9d4a05a88d60759ec2295806e4499319054c01e05481ee13f82fd07bd842054801e07b8ec609f84fe36140870219ec107bc00e00781521419a321de85263ab9ec5054c00e7b38e9e00784ba70680f61439eca0549cce61082661658ec61a590ae823a4827b083f206bcb165c9a0ad054d84200780f6143809e0039ece7b28ca27068e9e12e8ec60549e9215a8d9208a9d4a05a827623581d67b08a56677415305c9ad616883f6057411f2958a5a82b9ec103dc00e7069ece3a7801e12e850209b81ed003c00e0bf801e13f811e0038152000801e03d83321f381ce1f087ce0cc82560bf89da00084ba3b18eb65c98b162c28db682b81f614b817e18d9906497843e156a12a39d86960948cf680590ae26a851260f82aa314411f00382fe00781f2047815232c801d047c0f600382fe27681520078ec63ad8db60478afa06b88c218d8f32)) (q (ReplayFast.packedGroup 4 0x782fe1bd862a8ca873a03d8ec603e830e1ed8b3612d967a29a8a8635d40fb18a8d2212b952659e8afa33140f73ab84f618a9b8e549967a2908cc501ac0023ad8ebe34580f613b8cd63fb80023ad801e01a8eb603d8cd600084ee3458ebe00789da54187ae5b68d7e2c3967903dceb600780021bd806b0c58961007c00203d801e3b1816657a8e4a0748b1606b99e201a84ea44a406b03d95ea392800206b8f3a156801e3b199e20748b168ea825605984ba3488e7a0bf873a09f957e10984b602d82fe01a9bf615d8c9e079869642ba07a8aa86fa79a9e723de80f9079dc4e716833603ecf4e66a406b1a590ae81e900a31691fa0d080fa01b806a79741d303d95ea392801e3b1800234881d2678918a250957e0b484b5074c0f6059801e3b180021bd89da13a924a05441af000816613986f5059c01e3b1800203d8d2257d95ea39284ae12a95262508f421bd89da462a3aa2c592e6059844e05582f63eb41673488e4a12b803a3918e36294803e57d84aa25084260e28f4200981fe101846232690261e986c67738eea30a401f00784f6000401f00080f657d840657a8e4a6e3928654980ea25086f633598862cf801e37640f70008eb63af8d1603d89da) (ReplayFast.packedGroup 3 0x7b81f6000816601a84e607441f31519289074cc3210181e6074891a24f862607c80f23948fb6055a1e22e88bca113a36e00e861507dc1ee059801e00081f625842031958b0107dc2f662780c204241ef1bd8166000806a07b87ce1ed87c244e815607c906e1bd815607c9bd63ea979291c8d263cd8c6212d89aa3c486f107cc62a2468fb107bd8fe079c1d26f5a43e47441d318a952506bc7c20554167007984103dcd268fe406b518801f03d806a007800205984e61bd862a13d8ec62c2906e33140f700080f61398167000806a007916e25840fb18f896103dc00201a8d22))))) (q (ReplayFast.packedGroup 2 0x61541f732d81d3236864e194807e074a41a09c874907bd5367b141d307485c601f86520008dfa87541d3194864e1de921601f816a032927e02281da2bd824225195e906dc796258406b03483521ee83628db401f0fa9439000c00200781ee01a95820cc8d2213b8e59059c62206d406b) (ReplayFast.packedGroup 0 0x1f703296ae2448349074c8da074807e07d92ca2448272)))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,61962300),(3,23123270279),(4,55399466),(5,3753620909464778769),(7,25807613981),(8,1092918035609064217845897),(16,14179608895631),(25,8421045248544935),(26,4006598472695100041),(28,8246431205906058),(31,6626091433228329),(33,4331880536083353767),(35,20493313791498),(37,20553034635786),(42,13838564274833),(44,15146926024837),(46,17555589516943),(48,8386822673037359),(49,2051487104196291416231),(51,11565176787588),(54,6732192562617994),(59,3572702457211719815),(60,66968787),(61,16998182506127),(62,16449908334247),(64,8175715633625129),(65,4259573763862984749),(66,16518628565038),(70,984109663875323186975876),(71,2356309729361594765479),(75,8176609665828997),(79,3627662030991076500),(80,8175711855596071),(84,6768338067329084),(85,66975412),(86,1164166402032514649609),(87,22994559117),(89,8422215361582759),(96,14595554095751),(97,1182800013585708811639979),(98,605569995123468839960796331),(105,2273726899227219466),(107,34291417769),(108,7085755747341444),(109,25953398439),(115,32252157981),(116,1140288950307236609607740),(121,8985301140459687),(122,2356399907251532944034),(123,7331290979268649),(124,2356253853066776893095),(125,1135566583824366688341564),(127,105667),(128,4602058580036767374),(130,34131210264),(139,1912738515754624294532),(140,2356308847065925764255),(141,28361698446),(151,6624438944561169),(165,29980981429),(171,1182781566487657039338122),(172,12252776573075),(175,22586347536),(176,25679711887),(178,13219555797548),(183,17555858996881),(192,28501427861),(194,1135576565282875677429410),(196,12938356226065),(200,66707648),(210,32262675502),(225,2310066204542032763051),(227,2201632750865519133),(229,16317849118379),(231,15971281604649),(232,8316591373581357),(235,3826312857559310479),(237,4006599572206721673),(238,34290130100),(239,13214848986254),(243,969752721797568010761),(252,50405392),(262,8177299410155561),(264,11773486375055),(266,20075359784997),(267,8386479754137230),(268,31859234348),(276,153035855539684160188454122622085),(284,66670632),(288,7331431343742503),(289,33619041472),(291,7084107420476039),(294,576338066003772177596305416),(295,8389780305698474),(304,33216123572),(305,3947870597947407),(311,20080191621641),(312,8175715882127881),(318,1126113366289273293970057),(325,4403268665779235474),(326,1206458305803551935646370),(327,16524544678060),(328,917783781660757141558409),(332,32409223214),(334,2356253711779398242471),(347,14318928742445),(348,10878110939672),(350,17549420744744),(351,122908),(363,32250060816),(365,25817338526),(373,1792709036090150429828),(385,4294124818075777071),(386,42447174754062385284670169129825630255),(387,4294758136773376047),(388,2198555244460176858632),(390,2226603803815463164553),(391,8141979756105360),(401,34132783134),(412,66707568),(415,8495819702513877),(419,17549419958312),(422,7508385767961233),(425,63000616),(427,32274501324),(428,21237872665),(429,1912937800243756735624),(430,16317296233608),(434,24200687668),(435,12875144177811),(436,32812922551),(444,8597929985124405),(450,1995748864086720455825),(451,3392558815444488733),(452,16317833628297),(459,4124282219154959),(460,16861685962389),(461,32932980379),(470,13010166950546),(471,16861684125861),(472,7755433906367141),(477,10911423350201897),(478,88108),(479,25811300496),(480,44121128),(483,17555864247454),(488,27295046827),(489,2356309764200766459554),(490,583832997001668222795728022),(507,25277581452),(508,15350261963839),(509,31320526473),(511,4401505868383803940),(513,10877036149789),(514,8987709011484322),(520,32257925166),(529,25550747299),(531,1894454993979664586378),(532,12390744746013),(533,8811305308611754),(548,32273978024),(549,98332),(555,1206476698258140052409506),(560,16452051345033),(562,3826314510327674892),(564,32945579709),(566,50417704),(567,16524545202344),(568,31993716387),(571,10878111246901),(572,8386822136166447),(574,17475986059806),(580,6626366581143599),(586,34288006839),(587,2309344394049402512516),(590,6802632851144337),(591,34288004783),(594,4511986727751605406),(595,16247776430125),(596,8989016565060799),(597,4295778623152790669),(598,66673710),(605,25007288890),(607,4294050867837936141),(608,66658320),(609,2960719208271909),(612,34276210349),(613,8599858837792901),(615,24199113355),(616,55673428),(618,24199113351),(620,2355442992444243473972),(621,22962928652847),(622,62971932),(629,17548748612767),(630,31724754060),(631,13150431831698),(635,2182738330467455517),(636,17548745461800),(639,13214578391568),(640,2153214836027133334148),(642,6344063994313757),(645,66665624),(652,16042431721685),(653,2356255474714766036130),(654,1126334332071501910554),(655,295085070664657750491966218252),(657,2309272372467189492356),(658,44101672),(659,8988604112405666),(663,14872046561432),(675,12803061609501),(681,16588959996561),(682,32259504692),(683,8318657665518213),(684,16448427742887),(685,4294052933448785420),(686,12391424747549),(687,4330504908779606580),(688,8986473002528409),(689,62995485),(690,16240656586796),(691,2254040225189696141350),(698,17555867385489),(699,27955371141),(700,8986884503841937),(704,8988395665182887),(705,13150835009688),(714,1206365692757855750936747),(718,10877037198365),(724,34288006815),(726,123038),(727,4758337235311401481),(730,17480701259822),(735,8529490094680212),(738,34138550836),(741,10878111202328),(743,23391656976),(748,4511813280995549200),(749,3771846210603000457),(759,28367202948),(761,8985096728695962),(763,14321475986060),(767,1006141595472317387270),(770,45636636),(771,8988606929140898),(772,1163827537165161588667027),(783,31852927625),(785,7259957204163209),(790,1380742186403670657093640),(799,16042560686760),(809,529875304121149771747844),(811,5922472849383561),(813,25815502992),(832,591053125986077886454452260),(833,7331287750703121),(835,8493479475098257),(839,161921789160684080065631732701830),(845,8458015777018396),(846,22590070824),(848,1007721549206760875955332),(852,7755223312452249),(853,16592452817583),(855,22590017566),(856,34132799632),(862,174907),(869,2273762495512464905),(870,316282579638990940700405207684),(878,16449908334251),(879,27291900075),(888,7331287462322697),(891,3717663103425519241),(897,4331810446246236837),(903,3392698039472774664),(905,3392557154341495311),(906,34144841804),(908,17475986583581),(916,62490254),(923,31317904009),(928,50405405),(929,4185966542391890444),(931,8315216174537236),(933,32274501292),(934,12392635386505),(946,34140091420),(951,16860476164749),(955,28501420683),(960,33212944009),(963,1182827106078055689958546),(966,23124058253),(967,2153160793249573589142),(968,3970782161138690185),(969,898968463909232070648870),(971,4421704454950695573),(974,8988462236653223),(978,17487963212982),(981,32677943980),(983,11565311006345),(985,3970782160059717797),(987,23123008137),(988,8390129948653231),(989,2356309764197808687778),(992,58544168),(993,8313701097821716),(994,4403828449258527274),(996,3699754120733075588),(998,8315214024956436),(999,4349860170734850193),(1018,8601302889474189),(1020,3699788614818142854),(1021,32928516757),(1028,1783539707936017553541),(1031,3501490389229839492),(1032,34132799609),(1034,28501420679),(1035,27955369608),(1036,4295673070035752614),(1037,32397664910),(1038,3537446546785204241),(1039,11358212528261),(1040,34131210776),(1044,561868901121167355357976592),(1045,16524545215688),(1046,3411066347609989774),(1049,25953123993),(1052,32941382324),(1059,566865534806481813436712090),(1060,557004808520663331567590953),(1062,27425580685),(1063,8988464791770767),(1064,2227091390084445182088),(1069,8174200583901708),(1070,31320001161),(1072,16516866175540),(1073,8597928905074733),(1074,27425588877),(1076,8531211577286306),(1080,6626366555704357),(1081,3392699692494375972),(1082,1755653094604706176553),(1083,32408456912),(1084,7367300248048260),(1085,8988464790984335),(1086,8212343652946566),(1088,22590017561),(1089,8246431608559245),(1091,7331291516663855),(1100,14041903602313),(1105,66942623),(1108,13766481745545),(1109,2309849960703451027098),(1110,66684537),(1111,8175715909400617),(1112,16243074091053),(1114,16243074618532),(1121,16042430671565),(1122,50412688),(1124,62496963),(1125,44060700),(1128,20217631100425),(1129,15965241806889),(1132,4402139596162357797),(1136,984146665522159260886156),(1142,8597928099768365),(1143,47737884),(1144,17557084275375),(1145,3393051811661551748),(1146,6415535490223644),(1150,50412696),(1152,8670639898856598),(1153,26749511816),(1154,3392487346093967389),(1155,8988395665184939),(1156,3948283451952655),(1158,2236405538076710489250),(1161,31327619725),(1162,34291155639),(1166,12390749988892),(1168,2715965431768772802572),(1171,2715064078520688858121),(1173,15349719308333),(1175,32126883471),(1178,34141720616),(1182,34138515484),(1183,13766481484425),(1185,16036111405223),(1187,130076),(1192,2715965432047140370474),(1196,8495889476032648),(1197,6415536039481511),(1198,17477333438480),(1200,1097381408486153161089674),(1201,3392698441585150484),(1202,50420782),(1204,16042559885449),(1206,13286388871825),(1208,2309849960702234670221),(1209,27425577607),(1211,16449638322343),(1212,17555863723679),(1213,4348800437873095313),(1217,2273100658525699920039),(1218,17548610459295),(1219,4439755275991592073),(1220,8948396620795934),(1221,62976540),(1222,11406963394220548),(1224,22588497960),(1232,63013027),(1237,6697835918612127),(1239,6556685844697253),(1242,25546276491),(1244,4259572664360784423),(1245,23397948456),(1246,10878116183064),(1247,4257461050132154388),(1248,24199110708),(1258,53575756),(1259,2198555244460713729548),(1260,6415536038694565),(1264,4150501799161319053),(1272,8246431608559242),(1276,8811238468959898),(1280,4602166747720937122),(1284,11976545950736),(1287,7710684487695),(1288,16513913385502),(1289,1140205831380136251954309),(1296,1409002165203255289730596),(1299,63003694),(1300,3392557704094956045),(1301,31860279949),(1302,25953394335),(1303,32250061328),(1304,130288),(1306,16309646347919),(1307,4367980190407951522),(1308,14179607584389),(1309,8035324033845892),(1310,16588953952910),(1311,24199063569),(1313,15970879490089),(1315,37812249),(1319,2254760447494271019532),(1320,2254760448048321813035),(1323,6415535501550220),(1325,16588411839116),(1326,6274522591290413),(1327,32676090024),(1329,4257672155267357220),(1330,66940575),(1334,22279223282185),(1335,8985096056557735),(1337,14044185307789),(1338,2273100658112838574729),(1342,13219151247924),(1343,16792828061749),(1344,32252157976),(1346,16517671743546),(1347,1154492870975979347059765),(1348,3970287446398942866),(1350,14044582942751),(1356,55652436),(1363,17486999253016),(1368,14040688564874),(1373,11056491107476509),(1377,13012316268691),(1381,16245767616140),(1382,63023188),(1383,17555464748174),(1384,14038809517709),(1387,28369562249),(1388,8984889764174495),(1389,66658333),(1398,6345167295303845),(1400,16592184367785),(1401,14592729737758),(1402,130240),(1405,32122162831),(1409,28369562253),(1410,16312470165133),(1419,4511425017169654925),(1423,2226658938967373460113),(1425,17276559788172),(1426,34276208308),(1431,66945719),(1434,23393794094),(1440,32260022326),(1441,2356470166586377715354),(1442,32252164208),(1443,16037592256137),(1444,8175853879480367),(1446,16589230005905),(1448,17548612031647),(1453,1921962275026133131918),(1468,4277589541349825160),(1472,12805221734029),(1476,8988393650863758),(1478,8460704583081128),(1479,7259960828305033),(1488,4259153482138080389),(1489,28628559496),(1491,8529765377337492),(1501,3753762820557447820),(1502,3717134510257938052),(1503,17548074113195),(1505,14592726067728),(1506,7648090052447382),(1507,7471479774308910),(1512,3825395929822076040),(1514,11842745355919),(1515,32408962705),(1516,23129574037),(1517,14589766167070),(1518,34275948184),(1519,8495751500208264),(1520,25144671897),(1523,32944507524),(1525,17546996429457),(1528,1995749427243638925457),(1532,6697561039654559),(1533,2125128697014638681228),(1534,16593392343725),(1535,34276195982),(1536,25954172462),(1537,3718155685171633805),(1540,8386962402400934),(1542,8987709007545503),(1545,64309897),(1546,11407790846519817),(1547,13011110677141),(1548,4367980190405057186),(1550,6696735056362541),(1551,4185965305452853277),(1552,123072),(1560,31853726349),(1561,3947871134818319),(1562,16524545479372),(1563,15349720893485),(1566,16868134971564),(1568,32946879141),(1569,8988677405264034),(1574,39219120653),(1576,1163919770885736698555527),(1577,4511425430014730381),(1580,1007656318752479142023302),(1584,2179928143505896008204),(1585,32677140652),(1586,17548748608671),(1588,25416001581),(1589,25818918552),(1590,17549412349081),(1591,32927468181),(1592,17551299534478),(1595,2310120247737564355755),(1598,34288004767),(1599,34276210863),(1600,16797136145029),(1601,32123213455),(1602,3356741605425482884),(1609,4602343564680724110),(1610,2226603802715951536777),(1612,16861684124292),(1620,3843905729190507153),(1621,16313948932749),(1623,3947871134817805),(1628,34290103983),(1649,4006810751189470870),(1650,16313948932745),(1653,31870765709),(1657,16796194523781),(1666,1967268544432590345),(1669,31855302285),(1672,8988952148429004),(1675,16797136160921),(1677,39919647),(1678,25953400495),(1679,26213937181),(1680,8494304110138001),(1687,8530729332982897),(1690,34288804035),(1691,34288797329),(1692,7332188635869841),(1697,16588422853265),(1698,3537448471198988335),(1699,4259644135578360484),(1700,16312469378701),(1701,298917569017931142805918603817),(1705,29583836825),(1707,2198916658883004014218),(1708,100032),(1709,25140472974),(1717,27425327757),(1720,32140284584),(1722,8984959291058842),(1725,25814916625),(1726,17556665624210),(1728,25144671894),(1729,28501960856),(1730,32530856627),(1731,8316591346833933),(1732,4257178474545162252),(1733,6977933679333511),(1734,31602348200),(1737,8317003665267213),(1739,8601227446249517),(1749,3500891359399975558),(1752,32140284588),(1765,32945055924),(1766,31859234459),(1767,32946874533),(1768,4313791507146543145),(1769,7048441742037636),(1771,2217796243169519673480),(1772,4602167302579916944),(1775,13766353039497),(1781,34288009915),(1797,11978432912009),(1799,32274470565),(1802,32927468164),(1805,28507736741),(1818,3735817411837107844),(1834,16240656586797),(1910,14521590422153),(2046,17556546614959),(2053,64343732),(2074,16310720350852),(2085,17555867409094),(2088,34288793263),(2092,17555867409038),(2104,16311526185131),(2106,32677944012),(2111,16317309627028),(2113,6697629893874318),(2152,8529282855940756),(2157,16243072505901),(2159,7755433902163608),(2187,5921439236297348),(2188,16868546287796),(2190,24474890292),(2191,11979107934351),(2193,64345780),(2199,16310719302276),(2211,32528492181),(2212,8316455413437068),(2213,25278367372),(2220,16311525660298),(2228,4006810749039628455),(2233,17487963188404),(2236,2217886914535360123030),(2238,16797540657860),(2239,6132957785692806),(2240,16310720350869),(2244,16312200418959),(2249,16524002021513),(2254,30645766805),(2257,8989227832695505),(2258,16311526184586),(2259,6132957785691273),(2264,4330823221704991375),(2266,32273434280),(2267,2051487103507484191878),(2268,3736100264967216262),(2274,8636763336955020),(2276,64317603),(2277,34291178679),(2278,34288791215),(2281,8316385888651404),(2286,14114515919496),(2288,12803069777031),(2290,7473132532173340),(2291,16588946610312),(2296,14313149502087),(2298,14316374139532),(2300,16317309628629),(2302,15829951401615),(2303,16589228957329),(2304,13218473113640),(2307,6697904772566158),(2308,12392635386517),(2313,2309849960703174187652),(2314,24201998485),(2315,13217241003549),(2316,2356363878522562372770),(2317,50415135),(2318,8988604112669841),(2319,34288009911),(2321,7297272013985928),(2322,8390194910039181),(2324,16589230792337),(2326,4367979984651125922),(2331,3393052018089203844),(2338,25817070644),(2339,16867597052072),(2340,34290130107),(2342,16317849112744),(2344,8988394725660298),(2346,12390349482628),(2348,13150566047384)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x745415b001850203680020018ce2100a36a518a1e261088de246860a51340db0008006338840206681d20b480da5eb815a0938ec228d827e09e8b16244a29a13f98268ce93762e08c0a268983e1338acd093c006056809210081d20008ce203697ae0668eb21418e6e42e986237a87c64378faa3d8a45a8f8814d056c00610081d20008ce203697ae0668f8e39e824e3b08b160d284ba1f0a10e10f81590d2c0da093800606681d2100800233897ae303891e1e0814305084e2706424f00080063ac8502001800203698620a440db000800607480da09384fe0d241a70588566069434b3b0809233884021178dfa37a834a43c83fe85881fd0d2ce5230390de0518faa27d8d99093c09203c8c3233884023ac850639b919237a90de3ea8a0240940db093819a07482d23e38e7a036838a104834a0999c2615984990d2ce7a074819a0b48002001824e036838a0cd8ec22e7834a181877a247878e0ff438b05083aa7b49e9217a8b9d0cdc9120978b9d036c24e06681d20b480020018ce21008eb24648016303843a2e7891e244824a29380da3058bb1074ce7a00181d209583360e48ec209d827a11084ba0ccc3320d2869612690ae818838a7b49f267f185de46844430008ce211ca33a4a395ca05094510e4c19a074833600080063388eb267597be141809239b90ba0328dfa1f1928e269814e8ce98262878b8226884360e49de110ddc9a7418b4a746438b1fe924d0d2c34a1a490ae818924215992a1074c0060e284fe0e2824e0668982074895a4eb8266184438b093819a00183360e2847226083aa024a22e1f191e50eac1425728266706438b00080060cd824e0668eb2260801602490ba1f1a22d093c19a0009456001419b39e80020018ce210095ea3e3819a12e824e0e297ae0ea843a3b0827a2c5815a10d843f37a90de0ee415b104877a383834a1598d8a056443b12e8f8e39e8ce2100850607a8d8a37a877a0d28412159815b7a49f260569c25104dd167339cde3659bd10eac00610095ea0008ce20e297ae093819a02785be09d816a3b081ea37981e10e2c24e06695ea000800633884020e29ab20fc83aa3b083fe1de834a4b2981a46243ff338840237e8dea43781463ea8ad240989be2c843ab1418eb2005438b338840202785be05a9ab20768de62a281ea3b0419b001824e06683aa4b2838a09e860d0e2c0060ea92ca236819a184838a13843ab000800657a8ce26ac8402093819a0ea8dea4378faa055844a40980f230c821685b83fe09e8ec2355814e0c6836284743ff24f819a0009ab233884020e281468ce92061f8438b0e280010eac006000819a2369862338877a1178092225838a3b095ca2c581a24ea438b61897bd066c00223698620fc838a37e88964ea819a3a18eb2742438b19d87790d2d3ae15983a90ccca3e73342cf09b9bd1036cae225489c681d400700187ee00080da07282cd036c38a03683321fb80060d2913a1f087ce258891e0b4a43e6f580020ff827609c816a14386ba61a9a2283aa23236986de1bc895226a82510fdc912513438b03683321fb80060d287c2258891e6f580f230c80025eb83f61048b163798a7606f8a9a3b081ea0558c220158389104c00203687ee00183f60cc97ae0d2913a1f087ce90f83fe0da827637a8ec207aa39290a94fd0ffc91203683320d282d25ff87ce6f096690fdc6ba332827e3b043ab7a485f67c9434b1fb80060cd82760d2860e256436b1fb8e0e320a2460d4d016426950d0d2c332001833608780da1f38a150cdc91219489590ccd84200187ee036800257a824e09d82721ae83173b080020aa97ae37a81ea0bdd3463f4934d093c91219492c9001c00609387ee00082f60b4831629d8a8a5138912181816a2479aad0c5c24e0bd82d200187ee5138912181816a2478ddd0bfd41250342f70019841035e1d6143400700087ee0bd824e001800203687ee0bf83161f3a1d63b0808a39481de37a8df603589f6051804e84d414743788ad035cb22051959e035a25264943170bf850a03642ff09380060b4800203687ee14386ba3ac91920bf816a0778dea55881e90bfc9123418b9d0b4c91a193400700080060b48dfa4b29af60fc42d300187ee03680024b2891287582d214340071fb800200182f737e82cf2a282ab15b8779001c0da1fb865287580020fc850e3ac826e00141eb43781e9093d46203695ea09387ee2568982244826e18386121f39929093c0da57a81d319389161f38d61036c0da09381d20aa937611c857a18142ab194821e1e040db09386a61fb824e07482aa00082ce1de8dea37d937611c8f82244860603c816a247823e036878e88f80e28948bce28d82d33ac860d0b3d37619882bd0aac1d2093864e176980224692ba29283de4c4424f093915e01fa32607b429b551954d093c00207dd15e3ac81ed074c1d21a987ee074822a05a80028e1807e457808a07d90fa464827249fa22e2879342776805e0c6a2f108ac9121948349) (ReplayFast.packedGroup 6 0x7441af70783f505ec132000800600581ee0968d9e2cba13e1f087ce0c38bd205e850e04b8a0637fa0ea513a1aa8fc89122e08bf62678e722418a4505ec4fe07d4133000800607b825a04c814a04c800600081ee0969c1e513891209e81421a9413300580060008d9e07b81322bf8e6a34694f62998a822a28c320c38b362588fa263b8c221fb891e13f828205ea3c20944133000800607b8d9e04c86ae39a4133000800600581ee0968e5604c81ae00082d200141330b4850e04c812609f87c244e89621fb890639c804a27782f283a82ff86a86f10b4cd9e3388dfd096cd9e342905639a8ad680d986907dce0689ca10e244825e0bf41ef63f8015069c3ee5a541474158ade2f494e1035c1a601fcea27ec4017518807e00080160018eaa05180d607b81f6093c4fe0a441f707b82560008006005807e05180d612e8dfa1568eaa3a98e7a143813a672869642ba07a07d823e6269e6108fde6610a9fa107ddcb210a9d0507bc002001801601f81460358eaa260815a13f814600080063aa95ea005807e035898205680ca1718636497817e256823e24084827b140d737e8ea616f80d5051c07e12e80020058dfa15680063aa8ea639e814606589820a1813a67284fe069c69641490ae81e842a7849e661319d3d065c25a742414701f800200595ea16c891225687ce1928916285410b4578142024846101fc07e00080160018ea611c915e05085a6024a46e4a3874e60f84ce5148e8501fc0020018ea661882d1005d5ea000801601f8ce2024947681a407f1de80020018eaa0519216641828a57a810a00080063a9830e1f3877a051921664180163aa8e7a367807e309819636f854e2a8898a0934197001877a36e921501fc9821de8e0e336807e065928d051c006000877a57a8eaa258960a15b410b00080063a982d1005c77a57a80020018eaa367810a33894560058e0e260a0d66419f1a1599d09042c0060008ea614381a501fd15e0cca26101cc55e7c54007000800636a80720519bd607b85a601f810a5f6891a3ed8fb22e88f3e2fd81ae1f087ce0c38a5e8fc841106bc6a646e915d042c07e001800201c81461028e5223c81ae0d28822042865906bccca0e4a1e1052d15e1a9407f001800236a80720519bd607b85a637d807e10497da07f91928228eb22e8915e052830e1f087ce297414b4b58fd24b3407f000800636a80720519bd607b8df61028e524378faa06b80020018daa01c81466f5840a07b8df6394a1e2246855600a803a4378faa3d885a65d6807e45788f24dd407f3948eb2916828a052807e09782bd07bd0322468549051d842001800205185a6338807236a840a10e83fe3838e5200a817211781ea3b08b160ea83f1051d84201c8006000814605f843a37d83fd051c1f612e8002001807236a840a39481ea3b0850e07b8b1609f81320e28df643781463ea8bc630783bd0e2c77a0e28e0d07bc002001840a36a807239481ea1438ec210f8df637e90de3ea81ee409443f1028daa39481ea12e877a0ff81720e281ea1438ec238390de2c38faa09387ca05541eb33281e910edab2104cdaa10290de878a4928c441f700081f623643ff310a0a28ac43ab13f825d01cc072518438b898834a33691da0ea858634043330ea91d9036db0247e4073000800603680720cc8ec22c58daa1698ce238343330368ec2000800636a80721698ce20cc8e0e2a2898213f82cf09a82cd0ccc0da001800201c85a6338845e02481a7050847101cc0da000800636a81a637e8ec22c58b0e0cc850e57a87ce01c824f00ea0c9069c0da3b0833214381a604c827a23c95ea2da824d069c0020e2800616c855a39e898257a8006258826a0698ab618b89590e2c38a0cc43ab733872e721438b001800236a8e0e3368c6657a87c21f3913a1ed89624f8802a01286e20bc86f10ccc0da0b4d15e11c41ef34b89f618740db001800203681ee70780021c485a636a8eb20b4815a57a8982835817e4f8a2b21409e8e821872621391c10b4e10e61887c257a41ef00080060368daa33285a638340db51880da14281ed096c25a75a41ef0008eb207b8471093c65a23c8959069dd1673381a64849c85069dcce12f9cb1066c17244440db51895ea00080063ac80da16c815a0a48981056cde271240db00180020369a920a440db0008006260896236a960a4f8817e0974007001815a13f8002001815a0698c3e066809203691e61f1834a08ad5020f989b9066c15a0368006000850661891ba360a326283838a2229646237415b001800205681420d2819a09581a65158331069c0da610419b056838a3e3834a05080da001800206682d206987c28438412093944d069c15a05080da1a9419b056838a3e3834a05080da001800208a83aa50d841206682661849c260699c4d0eac09e16fa0090d2ce923a89fc5056c0da001815a0d2800212e91ba3608c721aba3ba3f94393246944d0e2c0da518434b14086a5093c61209981d351785ad066c97e)) (q (ReplayFast.packedGroup 6 0x37d8dea30390de1888faa1fb8c16307902606384a28ce81561c9844a01782b21f841b705095e9062c37e47e4143001801605081b652b415b3458eb25fd4143050877a03e80d60058006000815a3b08b1607b8ce287b845e38387ae0098c7212c415b3458cca3ac815a0a1865639b87f63c08396495879a4c38d7d050c0fa035801600180020628ec22c6814207bc3fa1fb414316981421f19bbe0a0418b37a8df639484063458eb232682862cf87f63c0879a35f8a1e27e9b6e2f3415b3ac968e0a141471e5853903ed842035801600180fa518a43e52b40fb0358e520058006101800203e891a90f880a3178ce233286a612c80d204041431fb903e47940fb00183fa035801600087ee1958ce22458282024845e91b87c628540d700580060008d220358eaa0a180d28df84b2392862a1fb8ce202484621eb95e9035c00600580860008d9e1fb8ce2035814203e8d2239aa37e911414302182d21fb40fb0508321021cd2218a8085035c0060058002367896234892ee18f9251005c00600080fa39e80d613d8ec22c58b1a051815a00599560629a165d6a0a257a418b1de84f213984f612e8256030a26a01c818a3d395ea4b297120738cda38385b689141cf46c9e71062c18a46690b21a4415b05180fa035800613d8ec22c584e600087b61f087ce44e8016258960a0568369051c0fa035800613d8ec22c68b161398e7a12e8256000855a00585b265580c20518689066ceb20a34197709855e702407301c9e5d062ccaa3538d462788cfa715414742b90a681ea09e051842a7ea9d6656a9f15051de6e5109e2d035c0fa00180023aa80d501be07a8238c5a08f84de797806e4c6411375b85e67c740fb001800251880fa13d84f20d281462088112030414763f984103ed842001800213c84e63488d9e10187c21f3913a1ed80fa39a84b600f80461ada0ea88c86e226a86f103ec0fa001414334884063978309044da160a0410b1398005035c4f20a340cb1399215005c00613c8281001c00200180160428e4a39180ca03581420448df637c9805044c016001810a3918e4a035814205180023aa8ea603281f60928042044915e6859a6a38f8d9e40990de5ba8259056cc663368df20d4414b4c08fd24be414300580060428e4a03280020359a162448b9e0fa8c09044c016001810a00080d60939861035c0ca00580060428e46392811205087ee5c78002001810a05087ee03280163aa8e4a3678196035854a52983f1035c006000810a3a9814245787ee3aa8196066840a032801669a8e3e3918e4a30c8d9e1568df637e814a40990de303818a0fc87ee1029a6a30381964578e4a53d87c20c380d639c8b6601289de90c4143032810a00580020018eaa69a8e4639284023388c0e056824a247814232d415b005800604280023388eaa04480920328e4a065814211785a62448b9d050c4fe044c10a00080063aa8ea60568142044850e066c0ca0af411300080060428eaa0058e4a1009a6a33880ca39181120568c0e092891e0fc4113001810a0008eaa05680ca0fc8006000810a10080163678eaa69a8ce243780ca39294f60cd85a688940cb00580060428e4a0008ea6044819a0329862685827245789124dd40cb0668016001810a3918e4a07380ca07b820e1fb41ef0668112042801600080063aa9a6a1008ce2024846270a8519066c11200580060428e4a0008eaa3a9814207b9a16066825b4439761066c016001810a00081123a981421a3411300580060428e4a0008eaa3a9811268581f609c819a00080060428016044824f13f81f73aa9a6a3a9850e1aea1ca3dda10d044c016001810a3918e4a0008ea607381f614387ee044820f497817e451825107dc4fe07bc10a00092b2001419b39e82aa095855a06641cf042800200181af3aa8289066dd6a7ec98667b1410b0429841061c196286825d05ecb120a4414b6bf9a7e6969b723a8995d051c272311413b16c819904cd51e0f99611042c006000813a0429ae2052410b04e813200080063389ae201f86a626e810a1f181cd04ec13a04c81ee0058006000944e06b81d205e81f60c3820e2a58146061850d051cd9e342814639a420f43d87ed07dc0023678ce238085be13f815906bc1ae07d9a16258909e0a241f724487ee09c81ca6d8850d06bcd9e3388e02072824d04ec0020018d9e04e9ae237f86a6338915d04ec13a04c81ee00580020018d9e37f944e0748ce21ae817a06187ee05fa17e8d3418785f9c1505ec912685819504ec006000813a6b88186052413b095813207b8016000800636784ba05e81ae143812604ea02e1ab8e0a39a855a035827208387ee258890639c41af0008d9e381a10e093417b0008006367986904cc1ee0058002001813205e8962096891e46a81ae05241870b4800105ec132000800600581ee0968d9e12e817a2958a7a2a28a82299830e2d18b3607d850e1fb88c251381d20618b2a156903a389898674f418730c8fa206141f713f82ce) (ReplayFast.packedGroup 6 0xf9811f0fa93923f4938d044c3ea074410b055841e1f640f7889920d03cc93286b40d7463914280e40cb85b96b502ec26e098826a6f1408b72786fe73d407f1bf9f7501cd906852406f0ca901d008c82e45540170b29949001c29246240030018016037800201b95f601f808a6e3807200898423b0827a18680ba1fb40235f780de6e38a2257d8092897829657a984203c8ec209e8021022c006005806e01c863a61095ea8e680f60c1407f001801601b95f60328a22022807e57a40cb01f8006005806e57d811e000806e0329862001801601f80de5b6810223640cb001801601f806e57d811e000801600186261fb8ce218e807e01b84068fe8c7a20295e901fc006005806e01cc2c2258406f00184f201c800600580de000810a01b807e03280ba1fba2fe45295ea39198fa5d484b63b08d268d195ea0fc81561f281a5032c07e01b810a01c800600580de00080ca05a84f61ed87c244e9c6212d8ec231d8a8a80581d600b809a54340cb01f810a01c800600580021fb97da84a842101fc06e04280720058006000807e02e87ee05a827657a80ca3b08cca0c540cb03780ca71840bb51a8df657a80ba10e407f03587ee09d807d035c0de51a97da05f8be20948b0a01fc4f61ed9c623b0406f61080d60018016037807201b914a00087b612d8d2a718a44a1ab406f6108016035827609580720009a1604284ba00180de13d87b60c3807e12d8b4634a96f215b806e42b8695035c10a01c801600180021fb97da610946202e9bd5032d4ca391825101cc00613c8006005863a19086261018002032984213d84e657a9ab23ed880a2e88bc23378cda37d8a2e1dea26a01c81ce3d39979033d5ea6ac8c0d032c00600580c318e8961022c7962c04017032808a0058006033a37e8dd8d2234a80d64b295ea03080f29288f5e2b09151035c006032808a033a37e348a376005a43e256847219a8981033c00613c80cb03580ca022800204e80ce0978d0668598623ac80c206640cf000801602280d603380ca00183f20448b9d033c95a033898104ec0d6032808a001944e5189842044c1e603040fb317823d035c0ca022801600184060008d2248884ae0119ae203e80d63aa8d060af83f20408ce250040d707481421a940cb022801600080ca68580d603083122e740d702280020329a1600580063678d220358ea63aa8d060fc8b9e38781121ed84b603a96f228a9a8a278814651140d707498423418a8a0358dfe61a8cde6eb8bd20c340fb3678e662608eaa34140cb02280160018406000825e0328e520fc89820748b9e90f9bd630c80c203e87a236a81f21558ec237d8dfa00e804a30390de8dc84b624787ce0c38b2234a833e48040cb09780160fc825e0228016001800226081d204e80ca1de41473f4944904ece4607f840637d8c0e500890604e40cb3ce80c904ec16613987ed03ecd1613b84b61fb803a8d240cf0979a16030408b03e85da0018002054808a03398622368102051841a61085320ed8ec1033c006101801602283f205485da09780d26ac984257a853230ca39a03c84b23178d263038faa1888c1630787ee0638cae024805e6e9831a2f6a36d022c15203e8016001800206581b603481ee618808a5999ba6033815a2f68ec22a2813a195891a2428472051841a8db41ef00181b6054801600081f607b42031e699c507dccae02487c689741b7065815203e800600081b6618810211c8e4a828891a5d6820106dc19605480fa0058006101800209789820af8e4a24681023948ce2303419763f9461056c7ba2334153001815a13c8016054415b00184f20018016101815a0658312260419739291e22468e523eda1e22fd830e061cba219f415b00580020749462341825e2468a8a6388b25051db761369ac901cc19689a89e201c4143097986204040fb005800600081423a98eb203e83f234187f6047c93e57a40fb00081423a98e523ac80fa3328006345801635f811e260818634184fa5a38655047c11e2468201050c0fa000881a00140fb13d8005035ca8a2cb40170008016035986203e81420569a1603081463b0827e066c1024dd4147005815a00180fa0008eb23458145056c14203e800200580d6618815a3b0827e04089f211c415b05080fa40d80020358006056819a13e842d056ceb21fd828d050c0fa00080160018d223aa8142051e37e0a3414303e8006176863e258853103ec002035814268580fa030944d03ec142000801603598620018d228df80fa04086a5050c002035946205098426f5891a2554143001863e258984103ecd2246e40d703e80d6005800600081f60568ec22c581b605081461fb977e4ad414733893b23838da28e5414307d80d6005800606d8b0205081461fb414300080d607d814216980c24b241f703e80d63948016001840600081b68e681f60838c0e18887ee117802602484b2835823f31c8e0d083cc5e33884b21fb803a0ff41f703e81b68e6800200184060358e520508016))) (q (q (ReplayFast.packedGroup 6 0x1c817e0b78aea044839a23240ef4fd82da04d8b1a6a1831e89e8bd631399524bd8d4203b9a421e58235044c1364fd8bda0c78c4e1f282e20b587b208d80ef01781b203b404301c9066104804204482123f4825a0634213104811201c8042419996a4cc87c662a888200083160849429096d06685f831625d8211088c2223f48fda65942235429969010c0720c7841224783ca63683763078bfa0f396ea8488fb2718811247887c639181fe1f382220108dee0af8c0d088c11201c9066104831e24783ca1f189b221980020c598da30791e2088869e084961e05242130c7891e0f282126368c1e3ec8e4607f91e2848837a0dd9066877870a3039b56509422301c9066104831e24783ca04487c626c88660008316636825a02a82123078fb239181fe4788e160de83763e383ce0888fd24c983be114a1dd088c1fe4c79936648991a64799523d6838e268411301c84120f381120c7891e0f298da3078fb271896ea3cfa1220de83764b682221f38af287d86a65c68c6232291721c2a33a46942bf7fc83ea0eb83f60af8a3246944130fa89820f3807241992da1f1895a08283fa0ff869e23188661f3800211c895e11b97f23c943ff545996a3f0996d0fec6c23f486c23f0993901bc91601b423730d8a2208da2d10fdd8de4b780a688143cf1ee80730f980710cdcaaa43098f1047cba23cd974d042c3520cd407304783ce01c810a0e243cf01c838a08183b70f983b5081c91e0ca815669b91e2614922a5ba97fe84887de6c18f36081a27e867a1be6e784c24b043b75408fd63f695490e5c2ee00094fa2208866653438b0f981c1082cb8a85641c3410820901cc3e601c417f69b801637e81ca2a98b163b190ee8a585d205f8c7e4b4898e3038936428407301c951e3f4952105fc0168a440731f0838a0e581c201c83e6451955101cc39601c817e07083aa0f983b50efd3264ca8c0e64f43b75549262499891e30343ab0058c621138df66a343970f981c23f1954905fc17e0e2c016516417f1de81c20f9817d0cdc86e00041c30f981c24518fd254e429b005887600041c3005a17e00580023f48fc221d996d01cc38a5a283ea0a6891e005839607095b201c41c30e2829a0e5837e0cd80162758f6a24788465a183aa0f980164e2925a1f0a1de07094cd0eac29a0e5801624780710e5c38a00580023f48876658439300088861de438b3f58fda0f99549070c1c2112872a1c340732d48072632429b0f9829901ac7ce01a436b18a8f390d4c016634434b00598790cfc0162c1406718a80650cdc0166ba433300587650c5c01622e431300588bd0c2c01622a42ef00588b10b4ca9665542cf24590110abc04a0ab42cb12e90910b0cb4230442b31348ca50aac016416429743890e5097c4d20f3415b43f87fd04ecc2e914a3fe2c2969a0898baa2fc8c160a28aee9094017005825e05699b2005825e05687c604e4287066801d097c01657a87c63f1815a55283e6596425b37e81ca2c5959507dcb0a2fb41b72a492e1056c15a3f080162268fd266b415b3f080160568fd265b415b056801657a415b056855a1fa81b622d41f307c83d60f793bd07cd5720fa93dd073c3d64f541b71f1801606d83e64a341b73f48016082419315688b504ed66204cc3e655440d70359a7a55940d70f59e29005c1321f18015007d56e0f793b9005c1321ec81b658481b68d081b604c80160db99aa3d687ea0739406610813a096801e1c8874648d831e1f297961d0934a4d18aea31381f607c998e45c997a665963e4698b3266094ae25e8192035425b06d990e00581321f2979666a8f5a61081ce04e987611b87ea501928600798760c7934a4d18aea31381f607c998e65e9b1a665963e155998247c897a0e385ea7a5424f90d92a5005c1b6073801504ed7d6007413304e81b604c424b4de83ee0f9939508cc24a0f6823108fc23e15c9495092d4820f594a908fc3e667e42330f9955d083d25e17341b70738fd21de88a206d96164d4934e0f583e60fa96fe548943e07c999a07d997e6108aea58f99924ea89ee90041f71d193f507ccbd60ba95861c241a706989fe4e941ef08c9841079cb165fe41cf07381b615688b658581e61af9409079c1ce06d85fd075c3d65bf41cf07381b622541cf15681b622d81ce3f483d61af96f9073c1b615697ba22d41b71f18139066c3d62ce418f0fa942d061c3d6201415347881462fd9aa504ec8a61de813a061818e55b9496054819a0b787c256f865e564419b55b81524ee92f219895bd054d652523815219995bd063c18604e818e3f4956a4bc95ba1f0865e56341970bb8bd2265418f04e8fd23f5964d054c8a6054418704e83da059de06524413b04e815b229877904ec13a0f9815a05983d653082de1f0817f53c865e53541670f9815a5528fda550415b0f9813a05683d60598fd253b87c219794d1059c2de2e5415b0f98fd23f5953d054c7c224e4147392891a238814339291e224683062028bf6061413b) (ReplayFast.packedGroup 6 0xcdd4c61619cfd0bac0160cd40d700580d612e94620ba80324198b59035d4621a980321f3914603543972db8c290e3c5866c4437316183710dec37216298c10dcc58a74b430b0a081cd0c0c01e382424f01c83d65c3414b1659cc9015db26739401b006805601c9281015c01a093404f1729169006c01a0c240330078315006c01e1de8c92102840231b840e0dc838e00694ba0e687023c490fd006c14a0c08c9200c804e31b87ce0c38f12015801a90a8fe9052c302007814a0de88fe0c5437b05283720de88e2101840a192801e1de840210384160e68f6e4699b620e5a2150e6c40a1008406103983a52e876e78285667294397102840210183a21dba222788414b007877a0de865e052437b49b80720de438f25783010dec3d64a7437719789590dcc17e4c98fd24c74057007877a10284020158032103a2166cb87060bc8e8d0c0c40a100801e1de92164588c6e3228e0e2a5830a324a1aa53fa42a05483010c2d27601c8ab9086c9ca0869b1507fc07292241db87b845602789d9016c4a652b93b203792e64588a8a0a340531f384a5011d5d601c885100dc0364a4807268f403700d8c863238c9631e8c6a697936600d8c8e3258c6a6ac915a6219bd6042929900dcfd23218c8e3258c7a31a8036697936100dd34a00781fe00d89723218c8e0168c9625b805231a80463f0936e90ea09662181da3839bd664283090dbce8e88587066cb430b007877a00d8c6a276a0d272a42f716c921d0b8c0aa0a0420303a82010b7c40a83642d716aa0b907cc1f206142cb0f181cd0afc5627258b4a739417f0af817e0b242bf1eb801e1de82be597928e597888e3f48fc238c42bf042831607b8001089cef23bf95d107ee1b65c0916107bc87e21c95c1079d1fe3d94167309a3f1054cc2668b40ab0899779010d5e60f79785007c1ee007804212e87c21f382d6042816602a82064a340ab49c8fd267e404307b810a4a38042005a17e01087c66f09a05010d28e0ba928e07b87ba0bd801e01080aa4b6831e636891e0f28bfa30683765fc82be54491de1a790ea30240ab1ee91de01080aa0bd81e659695d255a8f5a21a837228e95ba054857d079cbd62cd8c3200787ba4c58fd205495d655b8c0a47aa2d245e81fa5908b0a39186027ba40ab1ee91de07b89a205582f600780aa079965a574956a3d6886a0dc8a3a15f91e230241e74c58fd207995d68f296263be8b4e4608f51010c1ee0b7401f007830a52383ee0b8401f010801e1f381cd007c0420078d390c2c01e07b810a059c1660bdc7ce46541f33f181f10bad64a1f742e33f493b5007c1ee042928e07b801e0b8801663f42e30b8810a4a342e30428156478857d007c1ee007810a0b2c7ae592928d007c2d607b810a0078016257928e055a1a63ec8e3e30291de0b782ca0b7a21e1a78fd2575401f07b8002258810a4a382de24782e21f182ea3f4801d0bac6b252442e30a18fd221a95d10b7d5fe3f496010b5c1ee042857d0afc9b2570429b57d9ba1092ceb246942374379845084cc661b8420f3b8a28d07bcbe2264928e0f58259061c1864ed83de55a41cf68d8249066c19a8b19555066d1028b0418f23b823d050cabe5e098ea34f98cd042c0ee2cd80720428142073818e0f5970a08496c221981ee2f5820e5b582be30c81525aa88c60668d0e5c1800208d90da3ff87ce5aa96d659fa2d211b89b65c58b0a2579ed908dc8c61a787761f3967d084c7c607b418f0508072063420f050817f0f587ba05f41ef01c814208f41cf05080722a341433f4820e0738f5a21d836e0f580ee01c92aa4ab92725af825a3f587ba5c896d205081ee5a9420f0a681cf0f580720b5410b0fa8072042819a04280723f481cd042c236042821201c81e62b1418f0f5818d079c1ca37e8b162a981e651ea3ea4b7820d042c3160778109084c3d608441ef28ea029077c1de000410b0c5877a0e4810a62b40ef0f589a20b782c603b807209697b62418b5645f90ce07b87ce258885e227871e1de841635741ef01c80ee096842607b9b050b7c1ee01c83d687941ef03b801652981ed03bc0ee0f580725b982d73f496e103bc3d608d80ee268807257982be05591e248a82d63f496c21c696d50b5c0725af96d25cb96a616682c6231957635e8b550afc072096c6463f488f908dc3d61f1821301c8b8e01c83e62e541ef1f1838903bc07203b83d65b78fda5b841df21e877903bc0ee077815648a89a201c81ee5a083d65ae871a5c841ef0f58fd601c818d077c7c60ed418f508972d035c0d63f6927105fc0722e340ef0f580ee01c972a3f1972103bc3d63f68fca5cc807301c80ee1af818d03bc0ee010994a3f4994d044c55a07740ef01082f601087ea0e5818e044804205f87ea01c8e826ac81ee61082ea2f58b360c78c3603b87b21f297e20d983aa2368f1e08d87262ed9485063c04257a411301087ea044839505fc7ea0c2a42e00041130108016000a42e21d8e82010984257a9ab20058002)) (q (ReplayFast.packedGroup 6 0xd80c907ac03607a420b00d8a35077c03624b41db00d822d071c03690c41bf00d946d06bc03617541ab00d8c0d05ec03660c417700d9c6905ac036413411b00d8119054c036423414300d9b5504dc0360cb413300da281041c036506410300d90dd030c03680f406b00d8c99017c03601740673f18fd2598804604c405b016824e58d405b0198fbe0164067011948a01c83d652c405b0f99631011c7ce011404b2578859011c04601280ee465404700d805a01287c600680466548781011c7c6007895e011405b0129195011c1de0e48045012c04a035804a12e801e01a8d8204d805a054817a26b405b007805a1f184ba01a907e1dea1b60128892019896101ac05a1f184ba007806a085935d01ac03601687c6006804a12e801e1de81aa05c80c2253810204d91722d0806a0418142105816a1339e11041c1ae041410306a80c2007877a040817606bc5821649e8105dc01e06a805a46987ba12e97aa0a3817604081721f1804a007877a05a8bda2c4917628b416b12e814221e816906ac05a1f1804a12e801e1dea26206a91a65ea828106ac4ba04d8356050841605a887a482416b12e8d365938d3e58840c300d805a1f1801a1ee804a007975a05c80c2043812245c81aa2d08272210816a8d782ad05ac7ba01284ba0078e9619b40c312e801e46997aa0a38a8a14793c1016c7c601284ba00781da0138e0a12e87c600781da1de9216013986e05a81ae1ee8a8a01680c20a341af00d87c600687ba01284ba007810e01a866e2d08ff214741831589c0105ac01e1de84ba1f181da0129216013815289a84ce0a5415346e89ae36089be2a58a8a69c40670079105016e37601640530dca229012c7ba1f1803612e801e1de801a0609066019805230c890682a94f63da975e39189623cd8152071816a06f810e0d581aa2f99afa012a32206b804a0118bae007877a09f82ae0788ec686884c22689b2e03b822506fc0360609066014a0aa53d89065d78e46071801e12e89620548f362e8801a30394de01981be1de41c72f2802e048947289e97a27fc416b00d801e12e8182419805282a89065d78e46258815253d8f362e8801a30394de019877a05a81bf4699ff23328eae8a39caa40b8d1e078918640a416b00d801e1de890612e906682a975e3918962054865e53d8f362eb8f6a30c801a04381aa2f99afa012a32205a81af06b9ca905ac35604d801a12e801e1de909a0ab81be8688e8e92389a26cb82c65e395b9054c45651c82a9014c05202ac01e0ed8209014c252019818212e801e1de824a25780aa4ff909a01481c652f86e20a6a216054816a0028e8e9239b2e1c18209054c182092895e007877a01984ba02a8052054429b03ea499071c01e4ff84ba1de91a649f81531928375014c01e4b988ce12c96da01480fa09d8eb902acb16054828e09281c6006801e1de928e0dd80aa5d180ed054c24a0608252019801a12e810e04d927e01481be054895e0a641533428d7e4b48cce05482c106fc03606f91722d081c604381aa2c5801e8d782723b188260ab429b12e81362c58ec20a6a49a3af429b00d8b1612e8182019810e092813649f80523b0864a00681be45c831a2d08c5e5738d120d88bce6d28959014c05223388fe195424b094806612e94b60928b168f3828a0a695f61fd8ec10a6c01e1de9caa37c801a0a68c76257921a0dd429b007877a72a84ba9269485092c252007877a0199caa52d834a03e824a67283560d88b820b0424b12e82820a4a3fa092425301984ba007877a47f8456076a1ee1d7845a41f982e0aa86a23a6802e3178c66257a3fa1b890b608294a2165825d085da3a5764067019818225888fe241801e0dd8779019c18220b881e20a881200684ba0078252828853e15082720a686a2085828e2c592e60ee80664698eae196406701983bf5b68eb50eec4ba09280fa12c421700d84ba09d97aa08586363b0987e3af8cca38386d62d08ff10a6c03600684ba00794b60a482825ea821618d824a0a6834e62c82c303b928d092c4ba87b82490a6c4ba0078eb641fa48e0a6820909cc0360d58521094c18212e801e1de92b6576825209c99060a28eae3aa82c20ef801e4dc43171659ca50b0c01e1de84be16284da7bb429b007877a105937e88a87065314273007877a6f58375094c2d605c9a168998f9e8604183007831606041fb00d8c0e03d8c5e3188e4a40c855200e84b1060c4ba00781824d781d9060c4ba007877a25880020f2891a24781fa8389216060825209c80fa12a829607b804621e91e909cc03630c801a2c5a0b206f8de637c828e05590de0d891723ea8e3e0b0425312e8272288829a4698cca57383b9060c03600692be293816a4ff82521a681810f2c00208288620ff41ef22181ed07ec01e07e87790efdca61659e210edc1de4a343b31599a490ebe14a4fc83b243543ab69585866af43a31659cd90e6c01e64c802a005a246154425f7cd9f327a89c2e7cf9cee09a89e217b825d) (ReplayFast.packedGroup 6 0x48c12215c800610c801e3ac8ea604f9e9a04a9ee904fc5720b5801e12f81e904ac5ea4b2412315c84320489ee67a78eaa7bc85ea04a412315c8432048812b001801e4b2412317785f67ce8eaa7d04117048849e2348016007a01686a8f163b4923630d80160bb888e1f687d60c78bd604583662f3831e006888e6ad87d604f812a07689cd048c49e23485720018372005801e0488eb2805a1aa3c599163b491fa2f5918a2c294ea48f87be0459135048c01e0bb801e47e849e23485720d88016007853a1b3918a0c982c200682920a294b6043812205da01686a8f162738ed22f58f222fa8bcd14ec55a0d8801e8fa9189127c5720ab82d610c8362005801a00795ea071810215296a23da892a47e918a8d19775124c55215343ef037a18d0e9ced286a40972a091f5001c5720018e4a14d4007001801e02581a720382ed025c01e00180963b88ee63ee95e9025c00615c82ae10c8016006801e05e9b0a48683a612487d5022c49e195407f0308859001c006005801a15c8eaa0ab82d600782ee14e8535001c07e00781a615e81a60d8801e001407f0dc857200782ee1fa85da10c836201f9cba78d9d9a0588096446407f08187ea0ab82d617684320d88016006801e02283ee1bf9f06446909681e858e01f43ef1fa82ae0b585da10c8016006885e0079dc2446909681e83ee163cea6161c53a57a407f081885e626807e0fb41eb3a9801600688da07a95e915ec35647e45770b89189156c01e15645730079841156c0161f545578d88b2d154c55279e870679245531c586fe7db454f7749d961c09df509ed48609e91a5152c01e0bb45470df82ed150c6421ea41a7069801e15041a7069801e5b182ed069c01e08781a5150d7c20bb453b0409ff914dc01e57a45330a493e5149c0161f491f9010c01601043db14983da373951914bde267618706783452b6fa9c050f6c3da54045275bb8dce5bd449f1e586510e9c0160068432127817900cd06600c42eb37c918671c420714c80160e9852a14b90664e0852608182e9149c3a614a807200592790e9c0160e983d69228016149923914bc01614b852a01c95c514cc03214c852f0e9852d14cc52a01c801600c95c514bc016922452b005852e556852a282452f00596b114ac016149c0461b245230408fad147c51e16485627cc451f7e4856a7c4422f08b801d0acccaa27882b1146c072075416f156816d093c55a09345131568e1107ec55a07e450715698c50a6c55a0a6403700d8779079c55a079401f007877903ec55a03e41b715681b503dc55a03d44fb8e98779032c0ca1de44ef1569131003c55a00344eb1568f55138c55a90444df1568f91131c55a35444c3156913d129c55a62944a39038779126d7421de44831568c4111fd5e21de433b156833911dc55a3a6446f156909911ac55a432446715692e50b3c55a0b342ab15682a9118c55a3b743871568385117c55a3c6445b1569355115c55a3f944531569809113c55a5ec444b156893905ec17a1de4447156982d110c55a41f443f156993110ec55a1d7434b156834910dc55a5dc442f15691fd10ac55a35a44231569309106d8121de44171568dbd104e38a1de4407156a0690fec55a8c043f7156a0e1050c1421de43ef4ba87790f9c55a64143cf156a0090f2c55a87b43bf1568ff50eec55a5f443b71569015002c55a002439715686810e4c55a821438f156873d0dec55a4fe437715697c90dcc5ba1de436b15684650d8c5c21de433716a87790cbc55a212431b16787790c5c55a1164313156845d0b7c55a11542d737a87790b0cdfa1de42bf1568e090aec55a38341e315681e10adc55a15342af37d87790a5c55a38042731568311097c52a1de41bb06e8779072c1ca1de416f44f96063bb8c2605b42531d387522e0424f1d881e508dc5ee682422f44e800221e887e2189601089d0c608984361599dbe2d29f15089c58e0af419b34e804606641a3159825d016c8ce0ef4023007877a0689caa42680220ad8016011805a59289063da94f66be885a2fe811e6c141a3207881200880d639e80160068046007877a095805a5929bd606aa0aa0da87de88e8e366418d660b581a20899e22750941e7a04227007877a0c5859671f941e72f41a31bf858a0cd405b0088046093913a4a382ba07040230358016011801e1de822e204881e09487b60c3913a2cd82720a5823626780220ab94c688a805a04e928e068806638a413b0079bd682a8e36153405b0079cb672982261db85ee3de83fa82a985d008c016011899e20a80d6007877a8918396153973a82a813a49c928e008805a0688c563749a650abc5860de4297007877a005822e207881200680d644c90161438d6606a83fa0a582ae0b0876e1629db50b0c58a77c42af1629dd50a5dd96763876e76142732ac84f63ad4253011824f005824b05f87dd08dc01e1de838e4df422f72a90163a342277309016768403700d82dd01bc03601b421700d8235051c03605140cb)))) (q (q (q (ReplayFast.packedGroup 6 0x7a17e1e09a9640b406b0c0817a00785060449456069846e02580aa01a812a6f58eaa15b412b007811251581a60118182070406b00780fa119817a1eb84b20448506515846a6858daa04a806a332821102ac0461f7964a02a417b0078506515811201181a611b87c244e87b60ed86e20bf409705e87ae025417b05e86e61bc4183091858208d83460604247091824a0d192c5092c55e7094247764834670242371589d89069c122005800611b8506069817e1b841a705f8016001811201183b6257835203587de6c183ba3fa82d22fd8bfa0698b8221692722e89a160c19021086c55e77240d303481cd084d1a6066420f0a18ef606141ff01180d1010c0160108f1605641ef105845a4da83760eb41eb34e91664c841a744b8b8505ad0d64da8169068c7ee007953270d830e1138225062c2de0c5802e084417b062817a09583ea48e418b01c818a05e947e419801e081800207b95d505ec17a062c1fe571417b05e804644e824905ec17a4f380724e7417b0f5939d05dc922841416f137801d058c272001410f0438219052dcaa2b2413f114800504ac44a00741230d28005045c43600140ff1e4820d03ac40e3b68069039c0467ff40c70b3801d02fcbf621540971ba833100ed61200ea341018c02a09c404b468908a46690864038cfe02f8caa2788d4a19e80fd00ac43a1ed838e0188016118895e1408096012843e024802a33aa00e891835221682b60318636037ceb603540d30199271031c2820b2409710e87ce09c404b0128096031404b012809700590720d2404b0058462018827210f809262084ea141a3ce0d48ed633aa0de234802a10e8096012835212088121408ec218d82c9025c27200580962e681e60c3406310f809200a8026005842e118843a2fe8c1a30780626e698823b4850613a8aa28d18eaa2c58afa09c895e139864e09180b302e8981018c0d202c8e7a018882a0e6406310f8092018801610b846210e84e6140895e03780566f79d227359d2609b82b1015c56a05280567389cea08d9bcd037c59606840d30348bfa031c0161318f1502ccbfa0058cea10080b21319b96035819220582160c840b32fe80d61cd801610b843a13987da031824e2e9978a10f8bfa0ef80c602c8c1a2ab80d6005843a14084e60378c1e0248462205877e0a0a1b22c785562b58949031c43e2fe8c1a2ab80d6005843a14084e60378092018842e1189b960cb877e09583da0399bde7489cd60319d25039c5666c99f3e7a880c670b40df0df8191034c18a06440c73a882b101dc4fe11d403f05b811100ec0725844013001801600682fa26789aa1cc82a62db849a0174007005801e15c80060ab801a033400700781a601d803a00184320dc801e004803e30d8c323008c068c3885a1fc9acd004c07600e811615c8e7a10c83720d880160068b3e00495ae6809a4605e82663488d166b9839e1fe403f01d801e005811615c82ae00f801a57a81aa401879605e80c61f6403f007803e15c82ae005a00e0e9801e12140c70d3835e11e403f57a807615c81160ab82d60018016006810206a803e071407701d803a045857239e84320dc836200782ee1fa80c67879cbe78e85de09a911a82790a61a284ba469835614940c715c801e0bb82ae0b580160068ea657a810292440770318d32045837200780d20d587be01d40d3031854a00798d5031cd320458372005801e023c7d61f68356143407746988d900ec57200782ee00e82ae0b5801600695ea04081c6924403f30c80163c58b6280588d204a833e12d834e817403b005a01615c8016006817a3b5803e0e981160b08fde234803a34c82ae001801e3c58b6264580761218eaa57a87a613c8a2901dc4ae12a81da080403f0058572045837200e8d3200f850e0d582ae803801e1f6843204f403f00f801e00587d60bb888e8ae403f136803b045800610c8016007812200e803e12e807623480d207680c501dc4ba081801601d87026d79b5a05d407712e80166ed9bba13580c671d835a46d403f048803a15c8e7a00184320d88206007803e01d87027d19d2a7f68eaa7f887fa17a82665d884f271d407700f812200e85720ab84320d88016006801e7e09cfa7c28cc201d81627fb905e827808e7df81c657a403f234812200e811615c800610c8016006801e00f80d203780ea039849605e8ed22f381db2d88f1504ac01a1e581a9037c0060488016076812a1e580dd076c5720ab8016803412b007843204a854621682ed04ac01e001812200e803e00580de046c7be47e40df80584b5034cc3630c8c02301a30e21687f26e4403f2348006005801e034803e80584ad034cba22ee80c500fc5720ab80163c480d20378572001801e31d8ed612a879600fa34649a403f00184320d8969202e853100ec572005801a345817a3ac81160b08006007812a12e84aa12b802600e803e0768fde006a48e04687e5076c6d20bb4177031835e46d413f0bb91fa0df8926216412b15c82d600781e9) (ReplayFast.packedGroup 6 0xfb8089041ccda36a829503ec1be00940f314b80f21c586fe7ae40f376e870276a40bb3b182562c8a1ce02e40ef37c81a9038c01e221887203040cb679830d00cc32a00c8759022c28202e83f1020c08214b84ce032408313684be038405b71e9c8a1c19c81015dd3274e8706751404b0b19599004c01610b80761e1805a00485960154013005842e00490b60229cee7499d226f79cd6178808201240eb3e6820603a801252740eb3e6856a3e287060e840e376c9eb21c19ef5036c0da0389f861bf9e01038c7161c09dd5036de8a768870679440cb7a19d9e1c19e4d030ceca03093a204883de85f955d030ceca011812285f8231022db0e747856a738407f14a9bea70f87166fb403700d881e401407b08189a23bf8efa03b965901bcc26079406b6f58e8a19c402b005842e0188206004802a3e1856a5279d22203808274785e201d9bde0169cd6132804a749805f1408441016c78a139818900ac062004801610b820673b8f8a7258706736880e01d802a110818a1e2805500ac5021398055004c20615985961bb9f4a00a9dc610b9f3632f844610b9f3601d801270b402b1bb842e7cd8cbe1c19f0e01d9c2e00484420629f3e1da878a60a9ea24478cfe134a0ce8cb401301e84ba14084e67cf9ea22788cfe01280fa1998d49003c756076801a3c58b6e003802a01687da46d848a04889aa267827292c8006097841a12680121928e4e0bc81360ca8542090847e09d8411016c756003802a3c58146041402b035800e46d87561f6848a00aa24604f8f162dba016076801a04889aa09ca4b2109825e106814a05d849a3988ada33a813230b815100ac756003809a006802a09c806e02592723f3822900ac75600386aa0a7812200780d9003c7563c58b3680581da00683560d382da0b9812206b802a016800e09c918a07281ba05080ca017806a2c78c2e04380f262882023d2406b1d5801a06c8f2d017e016200848e804405b035857500ac7563c581220b982da016802a5f3805e09c800613e405f1d58f160b6805a0b9801a0d582e2048834e06b814607c405b1d58f1604882e6805805a003c01e25780461ee87ce130800e0f3853e12c8649016c7563c581220b9801a0b6834e06ba01609c8006097807e392808a0168ec63d2879e462892209d84a100ac7563c582e604897c20d5801a0b8918a1d58f160b9801a0d582e20d38b3680581da007895e051802a1ee87ce8b9806a14f805e0308bce4c180e246980ba4ae40c32398f8101ac06a0529306045864d016c7563c582e6030801e257805a01183ce19540c365c95e9022ce3a390809a1d5801a3ab8cce3c580ea030808a1aa834e07780ca462408b0a882da92c885901fc75601f808a09d8ebd01fc07e3ad408b5688eb63dc87560068cce161407f022865213d87d5016c116390801e1d5801a026806e25781da048807e01187ba1f3800e0f3805a192407f026801a0be83b61aa81ce92a82ea0a9807d045ce3a3908756006800633690d203a8ed60458272026895e048885a301a4aa011803d045c7560068cda4348ed63908e3a03a81163aa816225781222168bfa306838246b8aa1040d75e3eb8d9e04041230d48549044cb1600840fb27891be471912240394da0678b5d031c0a62f740bf102801e051a39a0c381f901ac3aa15783b100bc18e011820d009c02600b801e0d488126e6801636a82ba3328ce20af840a01a80a24da91660f1890e05a84820f9862608e80c63b08b2204b87dd028c0a202bc28602acfd206140a30119bc208f402f0098daa00782ba3368ce201a8962476802e0008f7e025c286011823d00bc01e24089160fd402702a806a007802e0258ce208b81120f285121f1802606581a1009c01e03e80aa025802e08b83ca1eb8ce2044802612c87c6144839210080ae01a829a0688002094820a060409702a809500bc0aa01a87ee007850602a806a338811200b80a21d48f1100bcce2044802e00787261b887b60f240a302f80a1044c01e0da87c20c440ab007801625781120f2840602a802a0c387b600b99023208da22fe86e22168351044c01e01a8122056820602b83526f581060118111041c38a4a340af36780ae045820601a801e041804602a815a0d48113419820d041cd9e02b811601a83023aa801e02a815a04180fa0d481123aa8ea6367828a57d812607d91465ce8e75049c27a0664107007895e005801a0818352044829204981060634113073914626081c20f8928d02ac0aa00740af01a8d9e00787ee02acce20ae40a31fb801e64080ae029822626840971fb806b007806a044827e13b81a6515856d01ac01e069846604494560c080fa141817a01a8cda0ae8daa3688d9e86a87ae12c80aa85f80963ea87820788ba22f091a66a580a2289829902ac01e141806a33682ba36aa1aa1d5812901ac30205e801e03e811201181a611b846601a86aa026800a1eb833a0bd84b202580a9060d28e21b83fd02ad456007828e6a58471025d456)) (q (ReplayFast.packedGroup 5 0x9c895e3eb81222e88f3603f8be62fe838200d804614586aa86a814900dc272257812200280160558fae03f8be62fe90762e88c32006803e05281028fc804100cc21a769402f0328025002c016002801e04880362048f162cd825e0c680060cd984257a805a10998463198cce3398ba22f287da1f5808a801a1a20399bb1002c00a09c400f0148471002c00a6e68016257803200382fa5fa804602b400f0038c3630c80d2011802d003c00a0098c262cd803225780766e68daa29b83860039a2e3f88ba22e98fae01a4033257800a01d80266e680321f3830e0198fae01b805501dc82e048406f30d80d1015cdaa2578026309a0fe0158b366e68a6e2de8ba601ac3c203440673098b362e88bba29b8b79015c01600681561484033048803201584220664057048895e292806607a4033048800a005895e009801a00c8df206a8053197802e256973a07f403320780160f28daa08184560418082021975e518400b048800a01880168918f1620b882a20480320088c2601481fe0f1821e07b40532cd801630c8fae0e1800e047403300b842202a809500bd5b64a3400b204803200283e65d794624a38ebe04495b5002c03220482060028052852802d002c032204881e081817200280da3a7858a8528056098808e07f804604e8229002c17201a882e20a8016026800a58184c201189aa0be8c262dd806e0a3962e489a2f901bc50a053406b01a80322048206852806e00b805101bc81220a882e00c806e36d801600681720029606130804601f946230c821606d8cf101bd75e3ad946101ac032204881e08180da1658e9e162a14a01580960988f7a7a19cc65078172789808e0e5975e07f403300d801e204801601d805e00c80de0f9806a0119ff2057984602c406b00d8016007807620a88120f1806a05c830901ac81220a80360f1801e01a82aa073406b00c8036005801e017807610b830e2e08b862f48c260359ad602e8282023403300d8016007805e01d882e20a881213880c600c87ce0c381ce01a83e60a0828e539962e2e6806d01ac2063ad818e01a408f074813a260407f00d801e20a88123ad8ec60f981120b2403700d82720c6403700d842657a405b005801a033984100dc2722078812005801e0cd825e1f5805a61095ea3568d6600d405b00780161f683421f584ba001820657a92ca30c98462e88bca2eb808a12480da17e85ee03c84f286383ee01f80b601680560998bfd022cc3200587da0d5808e) (ReplayFast.packedGroup 4 0x4280c1000c00600080e2004800e00240130018002007886e4a3400f2478095002c006000801e038800a04280c24a5817e06a95f23178c6603e800e5b280be335804d003c00603d95be231851d002c006000822221b857d001c00a00180d5002d842001c00e002800601880160f2840600b95ea00380160028006101809201883ca33883fa00681aa0048192109880e071805e139a4920829e161f64013003800a3388016006895e06a400b0028032004400b002801e225800a0078025004c536002c272002800e11187ce257800e02980160bc832a49c8fd2025400b005800e017806200280223e680ea004802a0de4023257800e018801610b800a1a8842a027830e1ed8c6605b8b8611b81222fd8bfa3c3400f008928e00f802200383d2096400f00d801e00881c204887ce003403f00880724a3403700895e900cd1460484023008801e005815600c87da1f9841e0464033008801e22581221af80278d08fd2075402309c895e00d800a005801a08181560488fae2e88f36008802603b810286a857e059804a01e8031008c95e00581563eb8f362e88122592803630c800a081814a008845e1299afa3c5836d008c01601180222df9b0500dc00a0058156))) (ReplayFast.packedGroup 1 0x18fd20028002585400b0008519001c03a000c00202889020018961000c002)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H4 := by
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
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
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
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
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
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z676:=zu 13 0 [12,9,5] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z781:=zu 15 0 [14,13,47] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z790:=zu 15 0 [13,11,47] (by decide)
  have Z792:=zu 15 0 [13,7,47] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z972:=zu 18 1 [19,2,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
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
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1600:=zu 30 1 [31,28,22] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1609:=zu 30 1 [28,26,22] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1612:=zu 30 1 [28,22,14] (by decide)
  have Z1613:=zu 30 1 [28,22,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2193:=zu 41 1 [43,45,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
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
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2744:=zu 53 0 [52,37,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  intro h16 h24 h48 h64 h78 h88 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u32 := (R u64 (R u24 (R u16 (zu 31 0 [23,15,63] (by decide)) 16) 24) 64)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u48 (R u45 (R u43 (zu 46 0 [47,44,42] (by decide)) 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 (zu 47 0 [45,63,15] (by decide)) 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 (zu 47 0 [43,63,15] (by decide)) 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 (zu 47 0 [39,63,15] (by decide)) 16) 48) 64)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s35611 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 11 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1477,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1477,Z1477⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z165,(zb 29 3 (by decide)),Z165,Z165⟩,⟨(R u92 Z1030 92),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1601,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1601,Z1601⟩,⟨bk49.2.1.1.2.1,(zp false [5,24,57] [] 0 0 (by decide)),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨Z326,(zb 57 0 (by decide)),Z326,Z326⟩,⟨(R u24 Z1158 24),(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1875,(zp false [3,17] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨(R Z2782 u126 126),(zp false [9,53,57] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [22,61] [16] 1 0 (by decide)) u126 126),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1316,(R (zp true [14,31,62] [] 0 0 (by decide)) u32 32),Z1316,Z1316⟩,⟨Z2081,(zp false [18,29] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨Z2968,(zp false [20,24,30] [] 0 0 (by decide)),Z2968,Z2968⟩⟩⟩,⟨⟨⟨bk65.1.1.1.2.2.2,(zb 11 0 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z924,(R (zp true [7,31,62] [] 0 0 (by decide)) u32 32),Z924,Z924⟩,⟨Z1510,(zp true [22,25,41] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨Z188,(zb 37 0 (by decide)),Z188,Z188⟩,⟨Z1083,(R (zp true [11,55,61] [] 0 0 (by decide)) u126 126),Z1083,Z1083⟩,⟨Z1617,(R (zp true [28,31,35] [] 0 0 (by decide)) u32 32),Z1617,Z1617⟩,⟨Z2648,(zp false [6,17,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z348,(zb 62 3 (by decide)),Z348,Z348⟩,⟨Z1193,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u78 78) u126 126),Z1193,Z1193⟩,⟨bk109.1.1.2.1.1,(zp false [5,9] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2820,(zp false [17,20,57] [] 0 0 (by decide)),Z2820,Z2820⟩⟩,⟨⟨Z565,(R (zp true [31,55] [16] 1 0 (by decide)) u32 32),Z565,Z565⟩,⟨(R u92 Z1344 92),(zp true [19,21,26] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk107.2.2.2.2.2.1,(zp false [20,51,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 18 3 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z960,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z960,Z960⟩,⟨Z1538,(R (zp true [22,41,59] [] 0 0 (by decide)) u124 124),Z1538,Z1538⟩,⟨bk113.1.2.1.1.1,(zp false [5,6,24] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 42 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u24 Z1106 24),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u32 32) u78 78),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1755,(R (R (zp true [31,37,59] [] 0 0 (by decide)) u32 32) u124 124),Z1755,Z1755⟩,⟨(R Z2679 u124 124),(zp false [6,53,54] [] 0 0 (by decide)),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (zp true [13,31] [16] 1 0 (by decide)) u32 32) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R (R u24 Z1222 24) u32 32),(zp true [14,19,62] [] 0 0 (by decide)),(R (R u24 Z1222 24) u32 32),(R (R u24 Z1222 24) u32 32)⟩,⟨Z1983,(zp false [6,29] [46] 0 1 (by decide)),Z1983,Z1983⟩,⟨(R u64 Z2842 64),(zp false [17,51,53] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [7,11,25] [] 0 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1385 u28 28),(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2205,(zp false [29,53] [46] 0 1 (by decide)),Z2205,Z2205⟩,⟨(R u64 Z3173 64),(zp false [24,51,57] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 3 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z992,(R (zp true [11,14,61] [] 0 0 (by decide)) u126 126),Z992,Z992⟩,⟨Z1572,(R (R (zp true [25,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1572,Z1572⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨Z285,(zb 51 2 (by decide)),Z285,Z285⟩,⟨Z1141,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1141,Z1141⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2731,(R (zp false [9,20,39] [] 0 0 (by decide)) u40 40),Z2731,Z2731⟩⟩,⟨⟨Z475,(zp true [19,21] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1281,(R (zp true [14,25,61] [] 0 0 (by decide)) u126 126),Z1281,Z1281⟩,⟨(R (R Z2018 u40 40) u47 47),(zp false [17,24] [46] 0 1 (by decide)),(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R (R Z2891 u88 88) u128 128),(zp false [18,29,33] [] 0 0 (by decide)),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z773 u80 80),(zp true [7,14,19] [] 0 0 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 Z1450 92),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk107.1.2.1.2.2.2,(zp false [54,57] [46] 0 1 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨(R u64 (R u48 Z3267 48) 64),(zp false [29,51,53] [] 0 0 (by decide)),(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 3 5 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨Z883,(R (zp true [7,22,59] [] 0 0 (by decide)) u124 124),Z883,Z883⟩,⟨Z1494,(R (R (zp true [21,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1494,Z1494⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z173,(zb 30 5 (by decide)),Z173,Z173⟩,⟨Z1042,(R (zp true [11,28,61] [] 0 0 (by decide)) u126 126),Z1042,Z1042⟩,⟨Z1605,(R (R (zp true [26,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1605,Z1605⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z331,(m.conC 2 (by decide)),Z331,Z331⟩,⟨Z1163,(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u32 32) u78 78) u124 124),Z1163,Z1163⟩,⟨Z1880,(zp false [3,20] [46] 0 1 (by decide)),Z1880,Z1880⟩,⟨(R Z2786 u126 126),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [25,61] [16] 1 0 (by decide)) u126 126),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1326,(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),Z1326,Z1326⟩,⟨Z2088,(zp false [18,53] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨(R (R Z2994 u124 124) u126 126),(zp false [20,29,30] [] 0 0 (by decide)),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 14 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z928,(zp true [7,37,62] [] 0 0 (by decide)),Z928,Z928⟩,⟨Z1516,(zp true [22,26,28] [] 0 0 (by decide)),Z1516,Z1516⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z192,(zb 37 5 (by decide)),Z192,Z192⟩,⟨Z1093,(R (zp true [11,61,62] [] 0 0 (by decide)) u126 126),Z1093,Z1093⟩,⟨Z1622,(R (zp true [28,31,62] [] 0 0 (by decide)) u32 32),Z1622,Z1622⟩,⟨Z2654,(zp false [6,18,54] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z352,(zp true [7,21] [32] 0 0 (by decide)),Z352,Z352⟩,⟨(R Z1197 u88 88),(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1939,(zp false [5,20] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2828,(zp false [17,24,53] [] 0 0 (by decide)),Z2828,Z2828⟩⟩,⟨⟨(R u92 Z599 92),(R (R (zp true [31,61] [32] 0 1 (by decide)) u32 32) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1348 92),(zp true [19,21,41] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R (R Z2177 u44 44) u46 46),(zp false [24,30] [40] 0 0 (by decide)),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨(R (R Z3076 u28 28) u44 44),(R (zp false [24,29,39] [] 0 0 (by decide)) u40 40),(R (R Z3076 u28 28) u44 44),(R (R Z3076 u28 28) u44 44)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 20 1 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z969,(R (R (zp true [11,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z969,Z969⟩,⟨Z1544,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1544,Z1544⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z247,(zb 44 1 (by decide)),Z247,Z247⟩,⟨(R u24 Z1110 24),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u126 126),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z1771,(R (R (zp true [31,38,61] [] 0 0 (by decide)) u32 32) u126 126),Z1771,Z1771⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (zp true [13,59] [32] 0 1 (by decide)) u78 78) u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R (R u24 Z1226 24) u32 32),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R (R u24 Z1226 24) u32 32),(R (R u24 Z1226 24) u32 32)⟩,⟨Z1987,(zp false [9,17] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨(R u64 (R u24 Z2849 24) 64),(zp false [18,20,29] [] 0 0 (by decide)),(R u64 (R u24 Z2849 24) 64),(R u64 (R u24 Z2849 24) 64)⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u92 Z1390 92),(zp true [19,28,62] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),(zp false [30,51] [46] 0 1 (by decide)),(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R u64 Z3220 64),(zp false [29,30,53] [] 0 0 (by decide)),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 26 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z999,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z999,Z999⟩,⟨Z1586,(R (zp true [25,35,61] [] 0 0 (by decide)) u126 126),Z1586,Z1586⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,18,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z294 u78 78),(zb 53 1 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1145 u88 88),(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1837,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),Z1837,Z1837⟩,⟨Z2754,(zp false [9,24,30] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z485,(R (zp true [19,61] [16] 1 0 (by decide)) u126 126),Z485,Z485⟩,⟨Z1293,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1293,Z1293⟩,⟨Z2029,(zp false [17,33] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨bk113.2.2.2.1.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,14,31] [] 0 0 (by decide)) u32 32),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u92 Z1460 92),(zp true [21,22,37] [] 0 0 (by decide)),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u64 (R u48 Z3276 48) 64),(zp false [29,53,57] [] 0 0 (by decide)),(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 5 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),Z904,Z904⟩,⟨Z1498,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),Z1498,Z1498⟩,⟨(R u109 Z2328 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z178,(zb 33 1 (by decide)),Z178,Z178⟩,⟨Z1065,(R (R (zp true [11,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1065,Z1065⟩,⟨Z1609,(R (zp true [26,38,59] [] 0 0 (by decide)) u124 124),Z1609,Z1609⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z335,(zb 59 5 (by decide)),Z335,Z335⟩,⟨Z1185,(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),Z1185,Z1185⟩,⟨Z1884,(zp false [3,30] [46] 0 1 (by decide)),Z1884,Z1884⟩,⟨Z2807,(zp false [17,18,53] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (zp true [26,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1334 92),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R Z2097 u112 112),(zp false [20,29] [40] 1 0 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z2998 u124 124) u126 126),(zp false [20,29,53] [] 0 0 (by decide)),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨Z35,(zb 17 1 (by decide)),Z35,Z35⟩,⟨Z933,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z933,Z933⟩,⟨Z1524,(zp true [22,26,62] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,33,39] [] 0 0 (by decide)) u40 40),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 38 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨(R u24 Z1097 24),(R (R (zp true [13,14,31] [] 0 0 (by decide)) u32 32) u78 78),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2666,(zp false [6,29,30] [] 0 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (zp true [11,61] [16] 1 0 (by decide)) u126 126),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u24 Z1204 24),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u78 78) u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1970,(zp false [5,51] [46] 0 1 (by decide)),Z1970,Z1970⟩,⟨Z2834,(R (zp false [17,29,39] [] 0 0 (by decide)) u40 40),Z2834,Z2834⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1353,(R (zp true [19,22,31] [] 0 0 (by decide)) u32 32),Z1353,Z1353⟩,⟨Z2197,(zp false [29,30] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨bk109.2.2.2.2.2.2,(zp false [24,30,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 20 5 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z981,(zp true [11,14,25] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1550,(R (zp true [25,28,31] [] 0 0 (by decide)) u32 32),Z1550,Z1550⟩,⟨bk49.1.2.1.2.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z267,(m.conC 10 (by decide)),Z267,Z267⟩,⟨Z1127,(R (R (zp true [13,21,59] [] 0 0 (by decide)) u78 78) u124 124),Z1127,Z1127⟩,⟨Z1779,(R (R (zp true [31,55,61] [] 0 0 (by decide)) u32 32) u126 126),Z1779,Z1779⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,17,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,25] [16] 1 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1258,(R (zp true [14,22,31] [] 0 0 (by decide)) u32 32),Z1258,Z1258⟩,⟨Z1991,(zp false [9,29] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨(R u64 (R u24 Z2858 24) 64),(zp false [18,20,53] [] 0 0 (by decide)),(R u64 (R u24 Z2858 24) 64),(R u64 (R u24 Z2858 24) 64)⟩⟩,⟨⟨(R Z696 u46 46),(R (zp true [7,13,28] [] 0 0 (by decide)) u78 78),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1397,(zp true [19,35,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.2.1.1.1.1,(zp false [33,53] [46] 0 1 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3252,(zp false [29,33,51] [] 0 0 (by decide)),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 28 0 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u24 Z1008 24),(zp true [11,21,62] [] 0 0 (by decide)),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1590,(zp true [25,41,55] [] 0 0 (by decide)),Z1590,Z1590⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z298 u78 78),(zb 53 5 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u24 Z1150 24),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1853,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),Z1853,Z1853⟩,⟨Z2760,(R (zp false [9,29,39] [] 0 0 (by decide)) u40 40),Z2760,Z2760⟩⟩,⟨⟨Z499,(zp true [21,37] [16] 1 0 (by decide)),Z499,Z499⟩,⟨Z1304,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1304,Z1304⟩,⟨Z2043,(zp false [17,53] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.2.1.2,(zp false [18,30,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u16 Z788 16),(zp true [7,19,21] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R (R u92 Z1464 92) u124 124),(zp true [21,25,35] [] 0 0 (by decide)),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3319,(zp false [51,54,57] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 9 0 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z908,(R (zp true [7,31,37] [] 0 0 (by decide)) u32 32),Z908,Z908⟩,⟨Z1503,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1503,Z1503⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,24,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z184,(zb 33 5 (by decide)),Z184,Z184⟩,⟨Z1072,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1072,Z1072⟩,⟨Z1613,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1613,Z1613⟩,⟨Z2628,(zp false [6,9,17] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z343,(zb 61 2 (by decide)),Z343,Z343⟩,⟨Z1189,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u78 78) u126 126),Z1189,Z1189⟩,⟨Z1888,(zp false [3,51] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨Z2812,(zp false [17,20,30] [] 0 0 (by decide)),Z2812,Z2812⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1339,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1339,Z1339⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [20,33] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨bk43.2.2.2.2.2.1,(zp false [20,30,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 5 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z945,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z945,Z945⟩,⟨Z1528,(R (zp true [22,31,55] [] 0 0 (by decide)) u32 32),Z1528,Z1528⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,39,57] [] 0 0 (by decide)) u40 40),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 41 2 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1101,(R (zp true [13,14,62] [] 0 0 (by decide)) u78 78),Z1101,Z1101⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R Z2675 u124 124),(zp false [6,29,53] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z380,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z380,Z380⟩,⟨(R u24 Z1211 24),(R (zp true [14,19,31] [] 0 0 (by decide)) u32 32),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z1976,(zp false [6,18] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨Z2838,(zp false [17,29,57] [] 0 0 (by decide)),Z2838,Z2838⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1378,(zp true [19,25,28] [] 0 0 (by decide)),Z1378,Z1378⟩,⟨Z2201,(zp false [29,51] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk109.2.2.1.2.1,(zp false [24,33,57] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨Z87,(zb 23 5 (by decide)),Z87,Z87⟩,⟨Z986,(zp true [11,14,37] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R (R Z1568 u78 78) u126 126),(R (zp true [25,31,35] [] 0 0 (by decide)) u32 32),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨bk49.1.2.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z272,(zb 48 3 (by decide)),Z272,Z272⟩,⟨Z1131,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u32 32) u78 78),Z1131,Z1131⟩,⟨Z1784,(R (R (zp true [31,61,62] [] 0 0 (by decide)) u32 32) u126 126),Z1784,Z1784⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,18,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z455,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z455,Z455⟩,⟨Z1276,(R (zp true [14,25,31] [] 0 0 (by decide)) u32 32),Z1276,Z1276⟩,⟨Z1995,(zp false [9,57] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨Z2878,(zp false [18,24,51] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨Z761,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z761,Z761⟩,⟨(R u92 Z1442 92),(R (zp true [19,55,59] [] 0 0 (by decide)) u124 124),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk107.1.2.2.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨(R Z3261 u128 128),(R (zp false [29,39,51] [] 0 0 (by decide)) u40 40),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨Z141,(zb 28 5 (by decide)),Z141,Z141⟩,⟨(R u92 Z1023 92),(R (zp true [11,22,61] [] 0 0 (by decide)) u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R Z1594 u32 32),(R (R (zp true [25,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨Z2574,(zp false [5,20,57] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z307,(zb 54 3 (by decide)),Z307,Z307⟩,⟨(R u24 Z1154 24),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1869,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),Z1869,Z1869⟩,⟨Z2772,(zp false [9,30,53] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1312,(R (zp true [14,31,41] [] 0 0 (by decide)) u32 32),Z1312,Z1312⟩,⟨Z2048,(zp false [18,20] [40] 1 0 (by decide)),Z2048,Z2048⟩,⟨Z2958,(zp false [18,51,54] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,19,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1468,(R (zp true [21,25,61] [] 0 0 (by decide)) u126 126),Z1468,Z1468⟩,⟨bk109.1.2.2.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zb 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 3 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,22,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1489,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1489,Z1489⟩,⟨bk109.2.1.1.1.2,(zp false [3,17,24] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z166,(zb 29 5 (by decide)),Z166,Z166⟩,⟨Z1031,(R (zp true [11,26,61] [] 0 0 (by decide)) u126 126),Z1031,Z1031⟩,⟨Z1602,(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),Z1602,Z1602⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z328,(zb 57 2 (by decide)),Z328,Z328⟩,⟨Z1159,(R (zp true [13,28,62] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z1876,(zp false [3,17] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨Z2783,(zp false [9,54,57] [] 0 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨(R Z511 u78 78),(R (zp true [22,61] [32] 0 1 (by decide)) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1317,(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),Z1317,Z1317⟩,⟨Z2082,(zp false [18,30] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨Z2971,(R (zp false [20,24,39] [] 0 0 (by decide)) u40 40),Z2971,Z2971⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(zb 11 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z925,(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),Z925,Z925⟩,⟨Z1513,(zp true [22,25,55] [] 0 0 (by decide)),Z1513,Z1513⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨Z189,(zb 37 1 (by decide)),Z189,Z189⟩,⟨Z1089,(zp true [11,55,62] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨Z1618,(R (zp true [28,31,41] [] 0 0 (by decide)) u32 32),Z1618,Z1618⟩,⟨Z2650,(zp false [6,17,57] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z349,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z349,Z349⟩,⟨Z1194,(R (R (zp true [13,41,59] [] 0 0 (by decide)) u78 78) u124 124),Z1194,Z1194⟩,⟨bk109.1.1.2.2.1,(zp false [5,17] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2821,(zp false [17,24,29] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [31,59] [16] 1 0 (by decide)) u32 32) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1345 92),(zp true [19,21,28] [] 0 0 (by decide)),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2155,(zp false [20,54] [40] 1 0 (by decide)),Z2155,Z2155⟩,⟨bk107.2.2.1.2.2.1,(zp false [20,51,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 4 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z962,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z962,Z962⟩,⟨Z1539,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1539,Z1539⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,6,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 42 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u24 Z1107 24),(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1756,(R (R (zp true [31,37,61] [] 0 0 (by decide)) u32 32) u126 126),Z1756,Z1756⟩,⟨(R Z2680 u124 124),(zp false [9,17,18] [] 0 0 (by decide)),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z402 u88 88),(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u24 Z1223 24) u32 32),(zp true [14,21,22] [] 0 0 (by decide)),(R (R u24 Z1223 24) u32 32),(R (R u24 Z1223 24) u32 32)⟩,⟨Z1984,(zp false [6,30] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨(R u24 Z2844 24),(zp false [17,51,57] [] 0 0 (by decide)),(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [7,11,31] [] 0 0 (by decide)) u32 32),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u92 Z1387 92),(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2206,(zp false [29,54] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z3176,(zp false [24,53,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 25 2 (by decide)),bk1.2.1.1.1.2.1,bk1.2.1.1.1.2.1⟩,⟨Z993,(zp true [11,14,62] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1583,(R (R (zp true [25,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1583,Z1583⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z286,(zb 51 4 (by decide)),Z286,Z286⟩,⟨(R Z1142 u88 88),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u32 32) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2736,(zp false [9,20,53] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨Z478,(zp true [19,55] [16] 1 0 (by decide)),Z478,Z478⟩,⟨Z1284,(zp true [14,25,62] [] 0 0 (by decide)),Z1284,Z1284⟩,⟨(R (R Z2020 u40 40) u47 47),(zp false [17,29] [40] 1 0 (by decide)),(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (zp false [18,29,39] [] 0 0 (by decide)) u40 40),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z774 u80 80),(zp true [7,14,21] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u92 Z1451 92),(R (zp true [19,61,62] [] 0 0 (by decide)) u126 126),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R u64 (R u48 Z3270 48) 64),(zp false [29,51,54] [] 0 0 (by decide)),(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 5 0 (by decide)),bk1.1.1.2.1.1,bk1.1.1.2.1.1⟩,⟨Z894,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z894,Z894⟩,⟨Z1495,(zp true [21,35,37] [] 0 0 (by decide)),Z1495,Z1495⟩,⟨bk109.1.2.1.2.1,(zp false [3,17,57] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨Z175,(m.conC 5 (by decide)),Z175,Z175⟩,⟨Z1044,(zp true [11,28,62] [] 0 0 (by decide)),Z1044,Z1044⟩,⟨Z1606,(R (zp true [26,31,62] [] 0 0 (by decide)) u32 32),Z1606,Z1606⟩,⟨bk113.2.1.2.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z332,(zb 59 0 (by decide)),Z332,Z332⟩,⟨Z1164,(R (R (R (zp true [13,31,61] [] 0 0 (by decide)) u32 32) u78 78) u126 126),Z1164,Z1164⟩,⟨Z1881,(zp false [3,24] [46] 0 1 (by decide)),Z1881,Z1881⟩,⟨Z2787,(zp false [17,18,30] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [25,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1327,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1327,Z1327⟩,⟨Z2091,(zp false [18,54] [46] 0 1 (by decide)),Z2091,Z2091⟩,⟨(R (R Z2995 u124 124) u126 126),(zp false [20,29,33] [] 0 0 (by decide)),(R (R Z2995 u124 124) u126 126),(R (R Z2995 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 14 3 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z930,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z930,Z930⟩,⟨Z1517,(R (zp true [22,26,31] [] 0 0 (by decide)) u32 32),Z1517,Z1517⟩,⟨bk49.1.1.2.2.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩⟩,⟨⟨Z193,(zb 38 0 (by decide)),Z193,Z193⟩,⟨Z1094,(R (zp true [13,14,19] [] 0 0 (by decide)) u78 78),Z1094,Z1094⟩,⟨Z1623,(zp true [28,35,41] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨Z2660,(zp false [6,20,29] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨Z353,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z353,Z353⟩,⟨(R Z1198 u88 88),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1943,(zp false [5,20] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2830,(zp false [17,24,57] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u92 Z605 92),(R (zp true [31,62] [32] 0 1 (by decide)) u32 32),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1349 92),(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R (R Z2178 u44 44) u46 46),(zp false [24,30] [46] 0 1 (by decide)),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨Z3105,(zp false [24,29,53] [] 0 0 (by decide)),Z3105,Z3105⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z972,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z972,Z972⟩,⟨(R Z1545 u32 32),(R (zp true [22,59,62] [] 0 0 (by decide)) u124 124),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨bk113.1.1.1.1.1,(zp false [5,9,20] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z261,(zb 44 4 (by decide)),Z261,Z261⟩,⟨(R u24 Z1111 24),(R (zp true [13,21,22] [] 0 0 (by decide)) u78 78),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1772,(R (R (zp true [31,41,59] [] 0 0 (by decide)) u32 32) u124 124),Z1772,Z1772⟩,⟨bk49.2.2.1.2.1,(zp false [9,17,30] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z406,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),Z406,Z406⟩,⟨(R (R u24 Z1227 24) u32 32),(zp true [14,22,25] [] 0 0 (by decide)),(R (R u24 Z1227 24) u32 32),(R (R u24 Z1227 24) u32 32)⟩,⟨Z1988,(zp false [9,18] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R u64 Z2851 64),(zp false [18,20,33] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,13,14] [] 0 0 (by decide)) u78 78),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u92 Z1391 92),(R (R (zp true [19,31,59] [] 0 0 (by decide)) u32 32) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk107.1.2.2.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3237 u47 47),(zp false [29,30,54] [] 0 0 (by decide)),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u24 Z1001 24),(R (zp true [11,19,61] [] 0 0 (by decide)) u126 126),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1587,(zp true [25,37,41] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,18,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 53 2 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1840,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),Z1840,Z1840⟩,⟨Z2756,(zp false [9,24,53] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z488,(R (zp true [19,61] [32] 0 1 (by decide)) u126 126),Z488,Z488⟩,⟨Z1299,(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),Z1299,Z1299⟩,⟨Z2032,(R (zp false [17,39] [46] 0 1 (by decide)) u40 40),Z2032,Z2032⟩,⟨bk113.2.2.2.2.1.1,(zp false [18,29,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),(R (zp true [7,14,59] [] 0 0 (by decide)) u124 124),(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R (R u92 Z1461 92) u124 124),(R (zp true [21,22,61] [] 0 0 (by decide)) u126 126),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,5,39] [] 0 0 (by decide)) u40 40),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R u64 (R u48 Z3278 48) 64),(zp false [29,54,57] [] 0 0 (by decide)),(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z905,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z905,Z905⟩,⟨Z1499,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),Z1499,Z1499⟩,⟨bk109.2.1.2.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨Z179,(zb 33 2 (by decide)),Z179,Z179⟩,⟨Z1067,(zp true [11,37,41] [] 0 0 (by decide)),Z1067,Z1067⟩,⟨Z1610,(R (zp true [26,41,59] [] 0 0 (by decide)) u124 124),Z1610,Z1610⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z336,(m.conC 0 (by decide)),Z336,Z336⟩,⟨Z1186,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u78 78) u126 126),Z1186,Z1186⟩,⟨Z1885,(R (zp false [3,39] [40] 0 0 (by decide)) u40 40),Z1885,Z1885⟩,⟨Z2809,(zp false [17,18,57] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [26,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R u92 Z1335 92),(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R Z2099 u112 112),(zp false [20,29] [46] 0 1 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2999,(zp false [20,29,54] [] 0 0 (by decide)),Z2999,Z2999⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 17 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z934,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z934,Z934⟩,⟨Z1525,(R (zp true [22,28,31] [] 0 0 (by decide)) u32 32),Z1525,Z1525⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,39,51] [] 0 0 (by decide)) u40 40),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨(R u24 Z1098 24),(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2667,(zp false [6,29,33] [] 0 0 (by decide)),Z2667,Z2667⟩⟩,⟨⟨(R u24 Z365 24),(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u24 Z1205 24),(zp true [14,19,21] [] 0 0 (by decide)),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1972,(zp false [5,53] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨Z2835,(zp false [17,29,51] [] 0 0 (by decide)),Z2835,Z2835⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1358,(zp true [19,22,37] [] 0 0 (by decide)),Z1358,Z1358⟩,⟨Z2198,(zp false [29,33] [40] 1 0 (by decide)),Z2198,Z2198⟩,⟨bk109.2.2.2.2.2.1,(zp false [24,30,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 23 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z983,(zp true [11,14,26] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1556,(zp true [25,28,55] [] 0 0 (by decide)),Z1556,Z1556⟩,⟨bk49.1.2.2.1.1,(zp false [5,17,18] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z268,(zb 48 0 (by decide)),Z268,Z268⟩,⟨Z1128,(R (R (zp true [13,21,61] [] 0 0 (by decide)) u78 78) u126 126),Z1128,Z1128⟩,⟨Z1780,(R (zp true [31,55,62] [] 0 0 (by decide)) u32 32),Z1780,Z1780⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [14,31] [16] 1 0 (by decide)) u32 32),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1260,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1260,Z1260⟩,⟨Z1992,(zp false [9,30] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨Z2867,(zp false [18,24,29] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨Z724,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u32 32) u78 78),Z724,Z724⟩,⟨Z1403,(zp true [19,37,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk107.1.2.2.2.1.1,(zp false [33,57] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3255,(zp false [29,33,53] [] 0 0 (by decide)),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 28 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u92 Z1017 92),(R (zp true [11,22,31] [] 0 0 (by decide)) u32 32),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1591,(R (zp true [25,41,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk113.2.1.1.1.1,(zp false [5,20,33] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R Z299 u78 78),(zb 54 0 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u24 Z1151 24),(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R (R Z1858 u40 40) u44 44),(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨Z2763,(zp false [9,29,51] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z500,(zp true [21,37] [32] 0 0 (by decide)),Z500,Z500⟩,⟨Z1305,(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),Z1305,Z1305⟩,⟨Z2044,(zp false [17,54] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [18,39,51] [] 0 0 (by decide)) u40 40),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),(zp true [7,19,22] [] 0 0 (by decide)),(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨(R (R u92 Z1465 92) u124 124),(zp true [21,25,37] [] 0 0 (by decide)),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R (zp false [3,6,39] [] 0 0 (by decide)) u40 40),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨Z3320,(zp false [53,54,57] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 2 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z920,(R (zp true [7,31,55] [] 0 0 (by decide)) u32 32),Z920,Z920⟩,⟨Z1506,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1506,Z1506⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [3,24,39] [] 0 0 (by decide)) u40 40),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z185,(zb 35 1 (by decide)),Z185,Z185⟩,⟨Z1076,(R (zp true [11,41,61] [] 0 0 (by decide)) u126 126),Z1076,Z1076⟩,⟨Z1614,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1614,Z1614⟩,⟨Z2645,(zp false [6,9,29] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z344,(m.conC 6 (by decide)),Z344,Z344⟩,⟨Z1190,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1190,Z1190⟩,⟨Z1889,(zp false [3,51] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨Z2815,(R (zp false [17,20,39] [] 0 0 (by decide)) u40 40),Z2815,Z2815⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1340,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1340,Z1340⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [20,39] [40] 1 0 (by decide)) u40 40),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk107.2.2.2.1.1,(zp false [20,33,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 18 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z957,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z957,Z957⟩,⟨Z1529,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1529,Z1529⟩,⟨bk113.1.1.2.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 41 3 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1102,(R (zp true [13,19,21] [] 0 0 (by decide)) u78 78),Z1102,Z1102⟩,⟨Z1731,(R (zp true [31,35,41] [] 0 0 (by decide)) u32 32),Z1731,Z1731⟩,⟨(R Z2676 u124 124),(zp false [6,29,54] [] 0 0 (by decide)),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z383,(R (zp true [13,25] [16] 1 0 (by decide)) u78 78),Z383,Z383⟩,⟨(R u24 Z1213 24),(zp true [14,19,55] [] 0 0 (by decide)),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z1979,(zp false [6,20] [40] 1 0 (by decide)),Z1979,Z1979⟩,⟨Z2839,(zp false [17,30,53] [] 0 0 (by decide)),Z2839,Z2839⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1381 u28 28),(zp true [19,25,35] [] 0 0 (by decide)),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2202,(zp false [29,51] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨(R Z3153 u126 126),(R (zp false [24,39,51] [] 0 0 (by decide)) u40 40),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨Z88,(zb 24 0 (by decide)),Z88,Z88⟩,⟨Z988,(zp true [11,14,41] [] 0 0 (by decide)),Z988,Z988⟩,⟨(R (R Z1569 u78 78) u126 126),(R (zp true [25,31,37] [] 0 0 (by decide)) u32 32),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,17,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z273,(zb 48 5 (by decide)),Z273,Z273⟩,⟨Z1138,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1138,Z1138⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [37,55,59] [] 0 0 (by decide)) u124 124),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,18,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z459,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z459,Z459⟩,⟨Z1278,(zp true [14,25,41] [] 0 0 (by decide)),Z1278,Z1278⟩,⟨Z1996,(zp false [17,18] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R (R Z2888 u88 88) u128 128),(zp false [18,24,53] [] 0 0 (by decide)),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z764,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u78 78) u124 124),Z764,Z764⟩,⟨(R u92 Z1444 92),(R (zp true [19,55,61] [] 0 0 (by decide)) u126 126),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk107.2.1.1.1.2.2,(zp false [51,57] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨(R Z3262 u128 128),(R (zp false [29,39,53] [] 0 0 (by decide)) u40 40),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨Z161,(zb 29 0 (by decide)),Z161,Z161⟩,⟨(R u92 Z1024 92),(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R Z1596 u32 32),(R (zp true [25,59,62] [] 0 0 (by decide)) u124 124),(R Z1596 u32 32),(R Z1596 u32 32)⟩,⟨Z2575,(R (zp false [5,24,39] [] 0 0 (by decide)) u40 40),Z2575,Z2575⟩⟩,⟨⟨Z309,(m.conC 3 (by decide)),Z309,Z309⟩,⟨(R u24 Z1155 24),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u32 32) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1870,(zp false [3,5] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨Z2773,(zp false [9,30,57] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R Z507 u78 78),(zp true [22,25] [32] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1313,(R (zp true [14,31,55] [] 0 0 (by decide)) u32 32),Z1313,Z1313⟩,⟨Z2076,(zp false [18,20] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2959,(zp false [18,51,57] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,21,22] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1471,(zp true [21,25,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.2.1.1.1.1,(R (zp false [3,9,39] [] 0 0 (by decide)) u40 40),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(m.conC 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 3 2 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [7,22,31] [] 0 0 (by decide)) u32 32),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1492,(R (zp true [21,31,37] [] 0 0 (by decide)) u32 32),Z1492,Z1492⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨Z167,(zb 30 0 (by decide)),Z167,Z167⟩,⟨(R u92 Z1035 92),(zp true [11,26,62] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1603,(zp true [26,28,62] [] 0 0 (by decide)),Z1603,Z1603⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,29,39] [] 0 0 (by decide)) u40 40),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨Z329,(zb 57 3 (by decide)),Z329,Z329⟩,⟨Z1160,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u32 32) u78 78),Z1160,Z1160⟩,⟨Z1877,(zp false [3,18] [46] 0 1 (by decide)),Z1877,Z1877⟩,⟨(R Z2784 u126 126),(zp false [17,18,20] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z512,(R (zp true [25,59] [16] 1 0 (by decide)) u124 124),Z512,Z512⟩,⟨Z1324,(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),Z1324,Z1324⟩,⟨Z2085,(R (zp false [18,39] [46] 0 1 (by decide)) u40 40),Z2085,Z2085⟩,⟨Z2982,(zp false [20,24,51] [] 0 0 (by decide)),Z2982,Z2982⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 5 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z926,(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),Z926,Z926⟩,⟨Z1514,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z1514,Z1514⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u40 40),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨Z190,(zb 37 2 (by decide)),Z190,Z190⟩,⟨Z1090,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1090,Z1090⟩,⟨Z1619,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1619,Z1619⟩,⟨Z2651,(zp false [6,18,29] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z350,(zp true [7,14] [32] 0 1 (by decide)),Z350,Z350⟩,⟨(R Z1195 u88 88),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u78 78) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨bk109.1.1.2.1.2,(zp false [5,17] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2822,(zp false [17,24,30] [] 0 0 (by decide)),Z2822,Z2822⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R (zp true [31,59] [32] 0 1 (by decide)) u32 32) u124 124),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u92 Z1346 92),(R (zp true [19,21,31] [] 0 0 (by decide)) u32 32),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2175,(zp false [20,54] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨(R Z3047 u124 124),(zp false [20,53,57] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 18 5 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z967,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z967,Z967⟩,⟨(R Z1540 u32 32),(R (zp true [22,55,59] [] 0 0 (by decide)) u124 124),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,6,57] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 42 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u24 Z1108 24),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1768,(R (zp true [31,37,62] [] 0 0 (by decide)) u32 32),Z1768,Z1768⟩,⟨Z2681,(zp false [9,17,20] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u24 Z1224 24),(zp true [14,21,25] [] 0 0 (by decide)),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z1985,(zp false [6,51] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨(R u64 Z2845 64),(zp false [17,53,57] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z665 u78 78),(zp true [7,11,55] [] 0 0 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1388 92),(zp true [19,28,35] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk43.1.2.1.2.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3183 u46 46),(zp false [29,30,33] [] 0 0 (by decide)),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 25 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u24 Z995 24),(zp true [11,19,21] [] 0 0 (by decide)),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1584,(zp true [25,35,55] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.2.1.1,(zp false [5,18,20] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z289,(zb 51 5 (by decide)),Z289,Z289⟩,⟨(R Z1143 u88 88),(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨Z2744,(zp false [9,20,57] [] 0 0 (by decide)),Z2744,Z2744⟩⟩,⟨⟨Z480,(R (zp true [19,59] [16] 1 0 (by decide)) u124 124),Z480,Z480⟩,⟨Z1287,(zp true [14,26,28] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R (R Z2021 u40 40) u47 47),(zp false [17,29] [46] 0 1 (by decide)),(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2893,(zp false [18,29,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R Z775 u80 80),(zp true [7,14,22] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u92 Z1453 92),(zp true [21,22,25] [] 0 0 (by decide)),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,5,18] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R u64 (R u48 Z3272 48) 64),(zp false [29,51,57] [] 0 0 (by decide)),(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 5 1 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z898,(zp true [7,25,28] [] 0 0 (by decide)),Z898,Z898⟩,⟨Z1496,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1496,Z1496⟩,⟨bk109.1.2.1.1.2,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨Z176,(m.conC 11 (by decide)),Z176,Z176⟩,⟨Z1063,(R (zp true [11,31,37] [] 0 0 (by decide)) u32 32),Z1063,Z1063⟩,⟨Z1607,(R (zp true [26,35,59] [] 0 0 (by decide)) u124 124),Z1607,Z1607⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,29,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z333,(zb 59 1 (by decide)),Z333,Z333⟩,⟨Z1166,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u32 32) u78 78),Z1166,Z1166⟩,⟨Z1882,(zp false [3,29] [40] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2797,(R (zp false [17,18,39] [] 0 0 (by decide)) u40 40),Z2797,Z2797⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [26,28] [16] 1 0 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1330 u28 28),(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2094,(zp false [18,57] [46] 0 1 (by decide)),Z2094,Z2094⟩,⟨(R Z2996 u124 124),(R (zp false [20,29,39] [] 0 0 (by decide)) u40 40),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 14 4 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z931,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z931,Z931⟩,⟨Z1518,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1518,Z1518⟩,⟨(R u49 Z2505 49),(zp false [3,29,57] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z194,(zb 38 1 (by decide)),Z194,Z194⟩,⟨Z1095,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z1095,Z1095⟩,⟨Z1624,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z1624,Z1624⟩,⟨Z2661,(zp false [6,20,51] [] 0 0 (by decide)),Z2661,Z2661⟩⟩,⟨⟨(R u24 Z356 24),(zp true [11,55] [32] 0 1 (by decide)),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1199 u88 88),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124) u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1962,(zp false [5,29] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2831,(zp false [17,29,30] [] 0 0 (by decide)),Z2831,Z2831⟩⟩,⟨⟨Z606,(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),Z606,Z606⟩,⟨Z1350,(zp true [19,21,62] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨(R Z2179 u44 44),(zp false [24,51] [40] 1 0 (by decide)),(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨bk45.2.2.2.1.1,(zp false [24,29,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 20 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z979,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z979,Z979⟩,⟨Z1546,(R (zp true [22,61,62] [] 0 0 (by decide)) u126 126),Z1546,Z1546⟩,⟨(R u113 Z2521 113),(zp false [5,9,29] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z262,(zb 44 5 (by decide)),Z262,Z262⟩,⟨Z1114,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1774,(R (R (zp true [31,41,61] [] 0 0 (by decide)) u32 32) u126 126),Z1774,Z1774⟩,⟨bk49.2.1.2.2.1,(R (zp false [9,17,39] [] 0 0 (by decide)) u40 40),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1254,(zp true [14,22,26] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z1989,(zp false [9,20] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨(R u24 Z2853 24),(R (zp false [18,20,39] [] 0 0 (by decide)) u40 40),(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u16 Z685 16),(R (zp true [7,13,19] [] 0 0 (by decide)) u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u92 Z1394 92),(R (R (zp true [19,31,61] [] 0 0 (by decide)) u32 32) u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk107.1.2.2.2.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3248,(zp false [29,30,57] [] 0 0 (by decide)),Z3248,Z3248⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 26 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u24 Z1002 24),(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1588,(R (zp true [25,37,59] [] 0 0 (by decide)) u124 124),Z1588,Z1588⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,20,24] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z296,(zb 53 3 (by decide)),Z296,Z296⟩,⟨Z1148,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1148,Z1148⟩,⟨Z1841,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1841,Z1841⟩,⟨Z2757,(zp false [9,24,57] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z489,(zp true [19,62] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1301,(R (zp true [14,28,31] [] 0 0 (by decide)) u32 32),Z1301,Z1301⟩,⟨Z2038,(zp false [17,51] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [18,30,39] [] 0 0 (by decide)) u40 40),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [21,25,28] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,5,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u64 (R u48 Z3281 48) 64),(R (zp false [39,51,57] [] 0 0 (by decide)) u40 40),(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z906,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z906,Z906⟩,⟨Z1500,(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),Z1500,Z1500⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R (zp false [3,20,39] [] 0 0 (by decide)) u40 40),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z181,(zb 33 3 (by decide)),Z181,Z181⟩,⟨Z1070,(R (zp true [11,37,59] [] 0 0 (by decide)) u124 124),Z1070,Z1070⟩,⟨Z1611,(R (zp true [26,41,61] [] 0 0 (by decide)) u126 126),Z1611,Z1611⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z340,(m.conC 1 (by decide)),Z340,Z340⟩,⟨Z1187,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1187,Z1187⟩,⟨Z1886,(R (zp false [3,39] [40] 1 0 (by decide)) u40 40),Z1886,Z1886⟩,⟨Z2810,(zp false [17,20,24] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [26,61] [32] 0 1 (by decide)) u126 126),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1336 92),(zp true [14,55,62] [] 0 0 (by decide)),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R Z2100 u112 112),(zp false [20,30] [40] 1 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨bk43.2.2.2.2.1.2,(zp false [20,29,57] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z936,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z936,Z936⟩,⟨Z1526,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1526,Z1526⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,39,53] [] 0 0 (by decide)) u40 40),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 41 0 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨(R u24 Z1099 24),(R (R (zp true [13,14,59] [] 0 0 (by decide)) u78 78) u124 124),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨Z2670,(R (zp false [6,29,39] [] 0 0 (by decide)) u40 40),Z2670,Z2670⟩⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u24 Z1207 24),(zp true [14,19,25] [] 0 0 (by decide)),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z1973,(zp false [5,57] [46] 0 1 (by decide)),Z1973,Z1973⟩,⟨Z2836,(zp false [17,29,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1360,(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),Z1360,Z1360⟩,⟨Z2199,(R (zp false [29,39] [40] 1 0 (by decide)) u40 40),Z2199,Z2199⟩,⟨bk109.2.2.2.2.1,(zp false [24,30,54] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 23 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z984,(zp true [11,14,28] [] 0 0 (by decide)),Z984,Z984⟩,⟨(R Z1566 u78 78),(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z269,(zb 48 1 (by decide)),Z269,Z269⟩,⟨Z1129,(R (zp true [13,22,25] [] 0 0 (by decide)) u78 78),Z1129,Z1129⟩,⟨Z1781,(R (R (R (zp true [31,59,61] [] 0 0 (by decide)) u32 32) u124 124) u126 126),Z1781,Z1781⟩,⟨bk113.2.2.1.1.1,(zp false [9,18,24] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (zp true [14,59] [16] 1 0 (by decide)) u124 124),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1261,(R (zp true [14,22,61] [] 0 0 (by decide)) u126 126),Z1261,Z1261⟩,⟨Z1993,(zp false [9,51] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨Z2869,(zp false [18,24,30] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1412,(R (zp true [19,38,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [39,51] [46] 0 1 (by decide)) u40 40),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z3258 u128 128),(zp false [29,33,54] [] 0 0 (by decide)),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 28 2 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1018,(zp true [11,22,55] [] 0 0 (by decide)),Z1018,Z1018⟩,⟨Z1592,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1592,Z1592⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z300,(zb 54 1 (by decide)),Z300,Z300⟩,⟨(R u24 Z1152 24),(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R Z1862 u40 40) u44 44),(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨Z2764,(zp false [9,29,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z501,(zp true [21,55] [32] 0 0 (by decide)),Z501,Z501⟩,⟨Z1306,(zp true [14,28,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨Z2046,(zp false [17,54] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2942,(R (zp false [18,39,54] [] 0 0 (by decide)) u40 40),Z2942,Z2942⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),(R (zp true [7,19,59] [] 0 0 (by decide)) u124 124),(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1466,(zp true [21,25,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,9,17] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 3 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z921,(R (R (zp true [7,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z921,Z921⟩,⟨Z1507,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1507,Z1507⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,24,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨Z186,(zb 35 2 (by decide)),Z186,Z186⟩,⟨Z1077,(zp true [11,41,62] [] 0 0 (by decide)),Z1077,Z1077⟩,⟨Z1615,(R (zp true [26,59,62] [] 0 0 (by decide)) u124 124),Z1615,Z1615⟩,⟨Z2646,(zp false [6,17,24] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z346,(zb 62 1 (by decide)),Z346,Z346⟩,⟨Z1191,(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),Z1191,Z1191⟩,⟨bk45.1.1.2.2.1,(zp false [3,53] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2817,(zp false [17,20,51] [] 0 0 (by decide)),Z2817,Z2817⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1341,(zp true [19,21,22] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [20,51] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [20,39,51] [] 0 0 (by decide)) u40 40),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 18 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z958,(R (zp true [11,13,21] [] 0 0 (by decide)) u78 78),Z958,Z958⟩,⟨Z1536,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1536,Z1536⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,6,9] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 41 4 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1103,(R (zp true [13,19,22] [] 0 0 (by decide)) u78 78),Z1103,Z1103⟩,⟨Z1742,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u32 32) u124 124),Z1742,Z1742⟩,⟨Z2677,(zp false [6,29,57] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨Z386,(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),Z386,Z386⟩,⟨(R u24 Z1217 24),(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z1981,(zp false [6,20] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2840,(zp false [17,30,57] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,11,14] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R Z1382 u28 28),(zp true [19,25,41] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2203,(zp false [29,53] [40] 0 0 (by decide)),Z2203,Z2203⟩,⟨(R u64 Z3169 64),(R (zp false [24,39,57] [] 0 0 (by decide)) u40 40),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 24 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z989,(zp true [11,14,55] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R (R Z1570 u78 78) u126 126),(R (zp true [25,31,41] [] 0 0 (by decide)) u32 32),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [5,17,39] [] 0 0 (by decide)) u40 40),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z276,(zb 51 0 (by decide)),Z276,Z276⟩,⟨Z1139,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1139,Z1139⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,18,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z471,(zp true [14,62] [32] 0 1 (by decide)),Z471,Z471⟩,⟨Z1279,(zp true [14,25,55] [] 0 0 (by decide)),Z1279,Z1279⟩,⟨Z2012,(zp false [17,20] [40] 1 0 (by decide)),Z2012,Z2012⟩,⟨(R Z2889 u88 88),(zp false [18,24,57] [] 0 0 (by decide)),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z767,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z767,Z767⟩,⟨(R u92 Z1445 92),(zp true [19,55,62] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk107.2.1.1.2.1.1,(zp false [51,57] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3263,(R (zp false [29,39,54] [] 0 0 (by decide)) u40 40),Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z162,(zb 29 1 (by decide)),Z162,Z162⟩,⟨Z1025,(R (zp true [11,25,61] [] 0 0 (by decide)) u126 126),Z1025,Z1025⟩,⟨(R Z1597 u32 32),(R (zp true [25,61,62] [] 0 0 (by decide)) u126 126),(R Z1597 u32 32),(R Z1597 u32 32)⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,24,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z320,(zb 54 5 (by decide)),Z320,Z320⟩,⟨(R u24 Z1156 24),(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1873,(zp false [3,6] [46] 0 1 (by decide)),Z1873,Z1873⟩,⟨Z2776,(R (zp false [9,39,51] [] 0 0 (by decide)) u40 40),Z2776,Z2776⟩⟩,⟨⟨(R Z508 u78 78),(R (zp true [22,59] [16] 1 0 (by decide)) u124 124),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1314,(R (R (zp true [14,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1314,Z1314⟩,⟨Z2078,(zp false [18,24] [46] 0 1 (by decide)),Z2078,Z2078⟩,⟨Z2962,(zp false [18,53,54] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [7,21,37] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1474,(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),Z1474,Z1474⟩,⟨bk109.1.2.2.1.2,(zp false [3,9,57] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 3 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,22,55] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1493,(R (R (zp true [21,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1493,Z1493⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,17,39] [] 0 0 (by decide)) u40 40),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z172,(zb 30 3 (by decide)),Z172,Z172⟩,⟨(R Z1038 u88 88),(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1604,(R (R (zp true [26,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1604,Z1604⟩,⟨bk113.2.1.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z330,(zb 57 4 (by decide)),Z330,Z330⟩,⟨Z1161,(R (R (zp true [13,31,55] [] 0 0 (by decide)) u32 32) u78 78),Z1161,Z1161⟩,⟨Z1879,(zp false [3,20] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2785 u126 126),(zp false [17,18,24] [] 0 0 (by decide)),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1325,(zp true [14,37,62] [] 0 0 (by decide)),Z1325,Z1325⟩,⟨Z2087,(zp false [18,51] [46] 0 1 (by decide)),Z2087,Z2087⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [20,24,53] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 13 5 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z927,(R (zp true [7,37,59] [] 0 0 (by decide)) u124 124),Z927,Z927⟩,⟨Z1515,(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),Z1515,Z1515⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨Z191,(zb 37 3 (by decide)),Z191,Z191⟩,⟨Z1091,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1091,Z1091⟩,⟨Z1621,(R (R (zp true [28,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1621,Z1621⟩,⟨Z2653,(zp false [6,18,53] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z351,(zp true [7,19] [32] 0 1 (by decide)),Z351,Z351⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,18] [46] 0 1 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2823,(zp false [17,24,51] [] 0 0 (by decide)),Z2823,Z2823⟩⟩,⟨⟨(R u92 Z594 92),(R (R (zp true [31,61] [16] 1 0 (by decide)) u32 32) u126 126),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1347 92),(zp true [19,21,37] [] 0 0 (by decide)),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R (R Z2176 u44 44) u46 46),(zp false [20,57] [40] 1 0 (by decide)),(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R u64 Z3063 64),(zp false [24,29,30] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 0 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z968,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z968,Z968⟩,⟨(R Z1541 u32 32),(R (zp true [22,55,61] [] 0 0 (by decide)) u126 126),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z244,(zb 44 0 (by decide)),Z244,Z244⟩,⟨(R u24 Z1109 24),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u124 124),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1769,(R (R (zp true [31,38,59] [] 0 0 (by decide)) u32 32) u124 124),Z1769,Z1769⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,17,24] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (zp true [13,59] [16] 1 0 (by decide)) u78 78) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R (R u24 Z1225 24) u32 32),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R (R u24 Z1225 24) u32 32),(R (R u24 Z1225 24) u32 32)⟩,⟨Z1986,(zp false [6,54] [46] 0 1 (by decide)),Z1986,Z1986⟩,⟨(R u24 Z2847 24),(zp false [18,20,24] [] 0 0 (by decide)),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z676,(R (zp true [7,11,59] [] 0 0 (by decide)) u124 124),Z676,Z676⟩,⟨(R u92 Z1389 92),(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨bk43.2.1.1.2.1.2,(zp false [29,57] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3211,(R (zp false [29,30,39] [] 0 0 (by decide)) u40 40),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 25 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u24 Z996 24),(zp true [11,19,55] [] 0 0 (by decide)),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1585,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),Z1585,Z1585⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z292,(zb 53 0 (by decide)),Z292,Z292⟩,⟨(R Z1144 u88 88),(R (zp true [13,25,55] [] 0 0 (by decide)) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1833,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),Z1833,Z1833⟩,⟨Z2750,(zp false [9,24,29] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z484,(R (zp true [19,59] [32] 0 1 (by decide)) u124 124),Z484,Z484⟩,⟨Z1292,(R (zp true [14,26,31] [] 0 0 (by decide)) u32 32),Z1292,Z1292⟩,⟨Z2026,(zp false [17,30] [46] 0 1 (by decide)),Z2026,Z2026⟩,⟨bk49.2.2.2.1.1,(zp false [18,29,53] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z776,(zp true [7,14,25] [] 0 0 (by decide)),Z776,Z776⟩,⟨(R u92 Z1456 92),(zp true [21,22,28] [] 0 0 (by decide)),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u107 Z2241 107),(zp false [3,5,20] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3275 64),(zp false [29,53,54] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 5 2 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨Z899,(zp true [7,25,55] [] 0 0 (by decide)),Z899,Z899⟩,⟨Z1497,(zp true [21,37,55] [] 0 0 (by decide)),Z1497,Z1497⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,18,39] [] 0 0 (by decide)) u40 40),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z177,(zb 33 0 (by decide)),Z177,Z177⟩,⟨Z1064,(R (R (zp true [11,31,59] [] 0 0 (by decide)) u32 32) u124 124),Z1064,Z1064⟩,⟨Z1608,(R (zp true [26,37,59] [] 0 0 (by decide)) u124 124),Z1608,Z1608⟩,⟨bk113.2.1.1.2.1,(zp false [5,30,53] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z334,(m.conC 8 (by decide)),Z334,Z334⟩,⟨Z1167,(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),Z1167,Z1167⟩,⟨Z1883,(zp false [3,29] [46] 0 1 (by decide)),Z1883,Z1883⟩,⟨Z2801,(zp false [17,18,51] [] 0 0 (by decide)),Z2801,Z2801⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [26,59] [16] 1 0 (by decide)) u124 124),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1333 u28 28),(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R Z2096 u112 112),(zp false [20,24] [40] 1 0 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2997 u126 126),(zp false [20,29,51] [] 0 0 (by decide)),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z932,Z932⟩,⟨Z1519,(R (zp true [22,26,61] [] 0 0 (by decide)) u126 126),Z1519,Z1519⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,30,39] [] 0 0 (by decide)) u40 40),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 38 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨(R u24 Z1096 24),(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u92 Z1652 92),(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2664,(zp false [6,24,29] [] 0 0 (by decide)),Z2664,Z2664⟩⟩,⟨⟨(R u24 Z359 24),(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u24 Z1202 24),(R (R (zp true [13,59,62] [] 0 0 (by decide)) u78 78) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z1965 u40 40) u46 46),(zp false [5,29] [46] 0 1 (by decide)),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨Z2833,(zp false [17,29,33] [] 0 0 (by decide)),Z2833,Z2833⟩⟩,⟨⟨(R u92 Z607 92),(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1351,(zp true [19,22,25] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨Z2193,(zp false [24,51] [46] 0 1 (by decide)),Z2193,Z2193⟩,⟨bk45.2.2.2.2.1.2,(zp false [24,29,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 20 4 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z980,(zp true [11,14,19] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1547,(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),Z1547,Z1547⟩,⟨Z2522,(R (zp false [5,9,39] [] 0 0 (by decide)) u40 40),Z2522,Z2522⟩⟩,⟨⟨Z263,(m.conC 4 (by decide)),Z263,Z263⟩,⟨Z1126,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u32 32) u78 78),Z1126,Z1126⟩,⟨Z1778,(R (R (zp true [31,55,59] [] 0 0 (by decide)) u32 32) u124 124),Z1778,Z1778⟩,⟨bk113.2.2.1.2.1,(zp false [9,17,51] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,19] [16] 1 0 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1255,(zp true [14,22,28] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z1990,(zp false [9,29] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨(R u64 (R u24 Z2855 24) 64),(zp false [18,20,51] [] 0 0 (by decide)),(R u64 (R u24 Z2855 24) 64),(R u64 (R u24 Z2855 24) 64)⟩⟩,⟨⟨Z688,(R (zp true [7,13,25] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨(R u92 Z1395 92),(R (zp true [19,31,62] [] 0 0 (by decide)) u32 32),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk107.1.2.2.2.1.2,(zp false [30,57] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3250,(R (zp false [29,33,39] [] 0 0 (by decide)) u40 40),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 26 5 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1005,(R (zp true [11,21,61] [] 0 0 (by decide)) u126 126),Z1005,Z1005⟩,⟨Z1589,(R (zp true [25,38,59] [] 0 0 (by decide)) u124 124),Z1589,Z1589⟩,⟨bk113.1.2.2.2.1,(zp false [5,20,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 53 4 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u24 Z1149 24),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1847,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),Z1847,Z1847⟩,⟨Z2759,(zp false [9,29,33] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z495,(zp true [21,37] [16] 0 0 (by decide)),Z495,Z495⟩,⟨Z1302,(zp true [14,28,55] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨Z2041,(zp false [17,51] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨bk113.2.2.2.2.2.1,(zp false [18,30,53] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(zp true [7,14,62] [] 0 0 (by decide)),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R (R u92 Z1463 92) u124 124),(R (zp true [21,25,31] [] 0 0 (by decide)) u32 32),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3318,(zp false [51,53,57] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 6 0 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z907,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z907,Z907⟩,⟨Z1501,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1501,Z1501⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,20,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z183,(zb 33 4 (by decide)),Z183,Z183⟩,⟨Z1071,(R (zp true [11,37,61] [] 0 0 (by decide)) u126 126),Z1071,Z1071⟩,⟨Z1612,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z1612,Z1612⟩,⟨Z2626,(zp false [5,53,57] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z341,(m.conC 7 (by decide)),Z341,Z341⟩,⟨Z1188,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u124 124),Z1188,Z1188⟩,⟨Z1887,(R (zp false [3,39] [46] 0 1 (by decide)) u40 40),Z1887,Z1887⟩,⟨Z2811,(zp false [17,20,29] [] 0 0 (by decide)),Z2811,Z2811⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [28,31] [32] 0 1 (by decide)) u32 32),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u92 Z1337 92),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R Z2101 u112 112),(zp false [20,30] [46] 0 1 (by decide)),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨bk43.2.2.2.1.2.1,(zp false [20,30,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z941,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z941,Z941⟩,⟨Z1527,(zp true [22,28,62] [] 0 0 (by decide)),Z1527,Z1527⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,39,54] [] 0 0 (by decide)) u40 40),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 41 1 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1100,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z1100,Z1100⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨Z2673,(zp false [6,29,51] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (zp true [13,19] [16] 1 0 (by decide)) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u24 Z1208 24),(zp true [14,19,28] [] 0 0 (by decide)),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨Z1975,(zp false [6,17] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨Z2837,(zp false [17,29,54] [] 0 0 (by decide)),Z2837,Z2837⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1371,(R (zp true [19,22,61] [] 0 0 (by decide)) u126 126),Z1371,Z1371⟩,⟨Z2200,(R (zp false [29,39] [46] 0 1 (by decide)) u40 40),Z2200,Z2200⟩,⟨bk109.2.2.1.2.2.1,(zp false [24,30,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 23 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z985,(R (zp true [11,14,31] [] 0 0 (by decide)) u32 32),Z985,Z985⟩,⟨(R Z1567 u126 126),(R (zp true [25,28,61] [] 0 0 (by decide)) u126 126),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨bk49.1.2.1.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z270,(zb 48 2 (by decide)),Z270,Z270⟩,⟨Z1130,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1130,Z1130⟩,⟨Z1782,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u32 32) u124 124),Z1782,Z1782⟩,⟨bk113.2.2.2.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1275,(zp true [14,22,62] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z1994,(zp false [9,53] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨Z2872,(R (zp false [18,24,39] [] 0 0 (by decide)) u40 40),Z2872,Z2872⟩⟩,⟨⟨(R Z750 u47 47),(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u92 Z1440 92),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk107.1.2.2.1.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨(R Z3260 u128 128),(zp false [29,33,57] [] 0 0 (by decide)),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z139,(zb 28 4 (by decide)),Z139,Z139⟩,⟨Z1019,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1019,Z1019⟩,⟨(R Z1593 u32 32),(R (zp true [25,55,61] [] 0 0 (by decide)) u126 126),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨bk113.1.2.1.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨Z304,(zb 54 2 (by decide)),Z304,Z304⟩,⟨(R u24 Z1153 24),(R (R (zp true [13,26,59] [] 0 0 (by decide)) u78 78) u124 124),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1866,(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),Z1866,Z1866⟩,⟨Z2770,(zp false [9,29,57] [] 0 0 (by decide)),Z2770,Z2770⟩⟩,⟨⟨Z505,(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),Z505,Z505⟩,⟨Z1307,(R (zp true [14,31,37] [] 0 0 (by decide)) u32 32),Z1307,Z1307⟩,⟨Z2047,(zp false [17,57] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2946,(zp false [18,51,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R (zp true [7,19,61] [] 0 0 (by decide)) u126 126),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1467,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),Z1467,Z1467⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,9,24] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(m.conC 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 4 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z922,(R (R (zp true [7,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z922,Z922⟩,⟨Z1509,(zp true [22,25,28] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk49.1.1.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨Z187,(zb 35 3 (by decide)),Z187,Z187⟩,⟨Z1082,(R (zp true [11,55,59] [] 0 0 (by decide)) u124 124),Z1082,Z1082⟩,⟨Z1616,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1616,Z1616⟩,⟨Z2647,(zp false [6,17,29] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨Z347,(zb 62 2 (by decide)),Z347,Z347⟩,⟨Z1192,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u78 78) u124 124),Z1192,Z1192⟩,⟨bk45.1.2.1.1.2.1,(zp false [3,57] [46] 0 1 (by decide)),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨Z2818,(zp false [17,20,53] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨Z559,(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),Z559,Z559⟩,⟨Z1342,(zp true [19,21,25] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk107.2.2.2.2.2.2,(zp false [20,51,53] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z959,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z959,Z959⟩,⟨Z1537,(R (zp true [22,31,62] [] 0 0 (by decide)) u32 32),Z1537,Z1537⟩,⟨bk113.1.1.2.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 5 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1105,(R (zp true [13,19,25] [] 0 0 (by decide)) u78 78),Z1105,Z1105⟩,⟨Z1754,(R (R (zp true [31,35,61] [] 0 0 (by decide)) u32 32) u126 126),Z1754,Z1754⟩,⟨(R Z2678 u124 124),(zp false [6,30,51] [] 0 0 (by decide)),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z392,(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),Z392,Z392⟩,⟨(R u24 Z1220 24),(R (zp true [14,19,61] [] 0 0 (by decide)) u126 126),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z1982,(zp false [6,29] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2841,(R (zp false [17,39,51] [] 0 0 (by decide)) u40 40),Z2841,Z2841⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [7,11,19] [] 0 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R Z1383 u28 28),(zp true [19,25,55] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2204,(zp false [29,53] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨(R u64 Z3171 64),(zp false [24,51,54] [] 0 0 (by decide)),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 24 2 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u24 Z990 24),(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R (R Z1571 u78 78) u126 126),(R (zp true [25,31,55] [] 0 0 (by decide)) u32 32),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z277,(zb 51 1 (by decide)),Z277,Z277⟩,⟨Z1140,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),Z1140,Z1140⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,20,29] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z472,(zp true [19,21] [16] 1 0 (by decide)),Z472,Z472⟩,⟨Z1280,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1280,Z1280⟩,⟨(R (R Z2017 u40 40) u47 47),(zp false [17,20] [46] 0 1 (by decide)),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R (R Z2890 u88 88) u128 128),(zp false [18,29,30] [] 0 0 (by decide)),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u92 Z1447 92),(R (R (zp true [19,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk107.2.1.1.1.2.1,(zp false [53,57] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨(R u64 Z3265 64),(R (zp false [29,39,57] [] 0 0 (by decide)) u40 40),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨Z164,(zb 29 2 (by decide)),Z164,Z164⟩,⟨(R u92 Z1029 92),(R (zp true [11,26,31] [] 0 0 (by decide)) u32 32),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1600,(R (zp true [26,28,31] [] 0 0 (by decide)) u32 32),Z1600,Z1600⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,24,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨Z321,(m.conC 9 (by decide)),Z321,Z321⟩,⟨(R u24 Z1157 24),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1874,(zp false [3,9] [46] 0 1 (by decide)),Z1874,Z1874⟩,⟨(R Z2781 u126 126),(R (zp false [9,39,57] [] 0 0 (by decide)) u40 40),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z509,(R (zp true [22,59] [32] 0 1 (by decide)) u124 124),Z509,Z509⟩,⟨Z1315,(R (R (zp true [14,31,61] [] 0 0 (by decide)) u32 32) u126 126),Z1315,Z1315⟩,⟨Z2079,(zp false [18,29] [40] 1 0 (by decide)),Z2079,Z2079⟩,⟨Z2965,(zp false [20,24,29] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,21,55] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1475,(R (zp true [21,26,61] [] 0 0 (by decide)) u126 126),Z1475,Z1475⟩,⟨bk109.2.1.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(m.conC 10 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
