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
private def s23078 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 878307491057238046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540153895) (lf 6420241649148895789096) (lf 56628540153895) (lf 56628540153895)) (node (lf 12953575613) (lf 127554489745446) (lf 12953575613) (lf 12953575613)) (lf 16846250155)) (node (node (lf 92919001391241) (lf 79172890492944) (lf 92919001391241) (lf 92919001391241)) (node (lf 846771849111306380) (lf 7084387492795500675124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130305886871693) (lf 8781505966376422457404) (lf 130305886871693) (lf 130305886871693)) (lf 68727597867093)) (node (node (lf 7600842271574581174406) (lf 7084369463003828371480) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 12148056213) (lf 1080980466855444564) (lf 12148056213) (lf 12148056213)) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 14563877001) (lf 109959484866588) (lf 14563877001) (lf 14563877001)) (node (lf 33539064504349) (lf 93467883945996) (lf 33539064504349) (lf 33539064504349)) (lf 1876069) (lf 3391829))) (node (node (node (lf 1089541) (lf 95668451344430) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 8855301938875533361192) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111747289221) (lf 107763548586026) (lf 117111747289221) (lf 117111747289221)) (lf 1067481769849749676)) (node (node (lf 13624254603) (lf 783705508053106704) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 7084387493895012302902) (lf 131403384971431) (lf 131403384971431)) (lf 1695823) (lf 17114783987)) (node (node (lf 1204243) (lf 1143997876692549656) (lf 1204243) (lf 1204243)) (node (lf 12819292327) (lf 14966489108) (lf 12819292327) (lf 12819292327)) (lf 1826967) (lf 3293473)) (node (node (lf 4228112399) (lf 6420223629252828135454) (lf 4228112399) (lf 4228112399)) (node (lf 105565801365676) (lf 103363622961166) (lf 105565801365676) (lf 105565801365676)) (lf 15906676933) (lf 3228009))) (node (node (node (lf 13221601413) (lf 107214866939962) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 819749698503360556) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729259986953) (lf 129754318340146) (lf 57729259986953) (lf 57729259986953)) (lf 140203773485231)) (node (node (lf 112709673787525) (lf 1143993478646038544) (lf 112709673787525) (lf 112709673787525)) (node (lf 133602945179827) (lf 864793391090106426) (lf 133602945179827) (lf 133602945179827)) (lf 132505178595533) (lf 1144052310303654074)) (node (node (lf 99516071190675) (lf 92367298560028) (lf 99516071190675) (lf 99516071190675)) (node (lf 100067639099544) (lf 855781791305809970) (lf 100067639099544) (lf 100067639099544)) (lf 1826971) (lf 3424565)) (node (node (lf 237593) (lf 7822230222052832739358) (lf 237593) (lf 237593)) (node (lf 34638576082975) (lf 9002812830075578630164) (lf 34638576082975) (lf 34638576082975)) (lf 16577781927) (lf 3449251))) (node (node (node (lf 11208417415) (lf 139651063988348) (lf 11208417415) (lf 11208417415)) (node (lf 59927477723179) (lf 819750797746552878) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443769480) (lf 130857453863016) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 132507057856721)) (node (node (lf 113809185431691) (lf 7526983234382605828120) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538661720085) (lf 927847084676726848) (lf 33538661720085) (lf 33538661720085)) (lf 1728707) (lf 9408965512754617893054)) (node (node (lf 10268893319) (lf 837769590141796380) (lf 10268893319) (lf 10268893319)) (node (lf 138001394393259) (lf 103363220307976) (lf 138001394393259) (lf 138001394393259)) (lf 1892581) (lf 3227973)) (node (node (lf 88255274378863047984037892) (lf 864777997927317534) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200686117023) (lf 127554355527716) (lf 140200686117023) (lf 140200686117023)) (lf 132506789159081) (lf 83571205759000)))) (node (node (node (node (lf 1335429) (lf 107212987924510) (lf 1335429) (lf 1335429)) (node (lf 96218610196615) (lf 7084324435803647606824) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630403) (lf 936846590168416294) (lf 1630403) (lf 1630403)) (lf 68726792233005)) (node (node (lf 6198790635083801870468) (lf 6641539514444890226704) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1062952877763625100) (lf 864790092555223092) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121510062301325) (lf 1098992670905106492) (lf 121510062301325) (lf 121510062301325)) (lf 112434676543674628493180980)) (node (node (lf 1140973581) (lf 837753101628162072) (lf 1140973581) (lf 1140973581)) (node (lf 134702859460773) (lf 1144030862041382996) (lf 134702859460773) (lf 134702859460773)) (lf 974871) (lf 3227913)) (node (node (lf 3959676955) (lf 1144026463994478620) (lf 3959676955) (lf 3959676955)) (node (lf 68723570860061) (lf 104463000387596) (lf 68723570860061) (lf 68723570860061)) (lf 7047258149) (lf 3359063))) (node (node (node (lf 1409392645) (lf 98966986227764) (lf 1409392645) (lf 1409392645)) (node (lf 11342766245) (lf 927833890268758056) (lf 11342766245) (lf 11342766245)) (node (lf 8412670172895966150788) (lf 134151828045866) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856700463)) (node (node (lf 11476885643) (lf 837748703581650960) (lf 11476885643) (lf 11476885643)) (node (lf 105015105872015) (lf 864791192335286326) (lf 105015105872015) (lf 105015105872015)) (lf 1504262753983479822) (lf 16577781943)) (node (node (lf 12013707411) (lf 837756396002066460) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 14966669354) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9076798002143725928598) (lf 3260709)) (node (node (lf 999886538786652302) (lf 756691606870229022) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 35738356244535) (lf 6567779561946705330196) (lf 35738356244535) (lf 35738356244535)) (lf 15369543845) (lf 3244397))) (node (node (node (lf 7231862348606289805445) (lf 105564055994432) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102816082649227) (lf 864785694777147436) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912455614601) (lf 107764756545596) (lf 114912455614601) (lf 114912455614601)) (lf 9372026984762366017742)) (node (node (lf 918813498284261508) (lf 810731499300290584) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 6863008549520194945170) (lf 954865383906115642) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 132505178595473) (lf 14020088513050675347516)) (node (node (lf 117108257235077) (lf 94566053412892) (lf 117108257235077) (lf 117108257235077)) (node (lf 33539064487979) (lf 1062972120223285308) (lf 33539064487979) (lf 33539064487979)) (lf 2056395) (lf 3424567)) (node (node (lf 532505) (lf 6863008537417445982238) (lf 532505) (lf 532505)) (node (lf 69823216672815) (lf 1098992668220751892) (lf 69823216672815) (lf 69823216672815)) (lf 66528037642313) (lf 3416479))) (node (node (node (lf 79790579942186610048679940) (lf 6641512492847125954576) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 59926403915789) (lf 8855301942174068244526) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893214411) (lf 7010609522600271380530) (lf 13893214411) (lf 13893214411)) (lf 132507124957392)) (node (node (lf 96217938927759) (lf 9371657641756916432920) (lf 96217938927759) (lf 96217938927759)) (node (lf 11363716799950764785684) (lf 1080969472007602240) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 64327135043605) (lf 1040497)) (node (node (lf 10671546503) (lf 100063611633692) (lf 10671546503) (lf 10671546503)) (node (lf 102816351084699) (lf 8560136001704948105224) (lf 102816351084699) (lf 102816351084699)) (lf 1876131) (lf 3408201)) (node (node (lf 125905692598437) (lf 918821193724297246) (lf 125905692598437) (lf 125905692598437)) (node (lf 105015911243935) (lf 6936777502612443775012) (lf 105015911243935) (lf 105015911243935)) (lf 1080992019110232232) (lf 107213658325020)))) (node (node (node (node (lf 1335431) (lf 1080956280485314600) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 783718702192640040) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926681079912863791333380) (lf 8781496947082539794470) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507057873069)) (node (node (lf 7379454317793767399558) (lf 9371657637358869921808) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 61026049810471) (lf 918833288083767348) (lf 61026049810471) (lf 61026049810471)) (lf 130305886822541) (lf 134706416484532)) (node (node (lf 114908697059469) (lf 927825094444171288) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638307680295) (lf 139646433460344) (lf 34638307680295) (lf 34638307680295)) (lf 1777863) (lf 3277077)) (node (node (lf 12550627475) (lf 116556554731548) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 134149814779916) (lf 68723570810909) (lf 68723570810909)) (lf 7852564549) (lf 3539291))) (node (node (node (lf 4630683653) (lf 837769597188259894) (lf 4630683653) (lf 4630683653)) (node (lf 15637749927) (lf 9372026945722454507560) (lf 15637749927) (lf 15637749927)) (node (lf 15503794375) (lf 7010609518202224869418) (lf 15503794375) (lf 15503794375)) (lf 110621361578709332299202606)) (node (node (lf 42333143965709) (lf 9371810759746200797200) (lf 42333143965709) (lf 42333143965709)) (node (lf 855780147877691534) (lf 927841586850152502) (lf 855780147877691534) (lf 855780147877691534)) (lf 131405666967695) (lf 2056315)) (node (node (lf 29139004497941) (lf 86869471903772) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953510041) (lf 14966833214) (lf 12953510041) (lf 12953510041)) (lf 1007691) (lf 3211559)) (node (node (lf 8191210140077751713934) (lf 774706005379743774) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356211743) (lf 93468420816916) (lf 35738356211743) (lf 35738356211743)) (lf 7449927719) (lf 3285391))) (node (node (node (lf 2617368583) (lf 107215269625920) (lf 2617368583) (lf 2617368583)) (node (lf 8633859947400709554314) (lf 1080958476622889004) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 130854501072956) (lf 128106595131529) (lf 128106595131529)) (lf 1974385)) (node (node (lf 918828891648401540) (lf 1080947480969052184) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8929061901273685835922) (lf 1144016568390189114) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 132505178546321) (lf 140204578889967)) (node (node (lf 954862087250813074) (lf 927837185984806940) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 94905178124558541550600218) (lf 76974940848136) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 14832804045) (lf 3391803)) (node (node (lf 319523) (lf 819742001921966110) (lf 319523) (lf 319523)) (node (lf 106115691405487) (lf 7010510435711887654948) (lf 106115691405487) (lf 106115691405487)) (lf 108807751488355205487820840) (lf 3441023))) (node (node (node (lf 92918464454791) (lf 684626316519211024) (lf 92918464454791) (lf 92918464454791)) (node (lf 130303739125925) (lf 954858786567913518) (lf 130303739125925) (lf 130303739125925)) (node (lf 8634004080183119200394) (lf 7231979458684443410482) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16577896691)) (node (node (lf 113810124955787) (lf 774702706844860440) (lf 113810124955787) (lf 113810124955787)) (node (lf 12148170901) (lf 1144019866925105216) (lf 12148170901) (lf 12148170901)) (lf 12544308434414017740820) (lf 1024113)) (node (node (lf 1253401) (lf 102262903357468) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 6936615359831718608908) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892515) (lf 3440973)) (node (node (lf 125906229502117) (lf 954849990474891294) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833775) (lf 9002857874867945439268) (lf 140200551833775) (lf 140200551833775)) (lf 7449960491) (lf 105564055535644)))) (node (node (node (node (lf 1597579) (lf 107213659013160) (lf 1597579) (lf 1597579)) (node (lf 8486285992611741450374) (lf 810740299956912168) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 125907840344261) (lf 1071971071664439334) (lf 125907840344261) (lf 125907840344261)) (lf 1080994218402152652)) (node (node (lf 2885804043) (lf 756683910557270032) (lf 2885804043) (lf 2885804043)) (node (lf 61027123585063) (lf 1080962874937835572) (lf 61027123585063) (lf 61027123585063)) (lf 8707800064226900869260) (lf 2023543)) (node (node (lf 936828446616682632) (lf 1080947481775046680) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512784544503480342) (lf 14966439950) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 2023635) (lf 3522841)) (node (node (lf 1946329101) (lf 8322482204) (lf 1946329101) (lf 1946329101)) (node (lf 103916399665325) (lf 8560136003903971360780) (lf 103916399665325) (lf 103916399665325)) (lf 16443580645) (lf 3195235))) (node (node (node (lf 11074084997) (lf 100066497888310) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 783720901484331052) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 104465550524466) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 132507192058031)) (node (node (lf 81000834017446539126980612) (lf 1080943083728535568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1071961176664227982) (lf 1080963974449463350) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 8781650092566125297806) (lf 17114816747)) (node (node (lf 83418980732527781374738436) (lf 864783491727163420) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12148088985) (lf 15839518828) (lf 12148088985) (lf 12148088985)) (lf 1810635) (lf 3162411)) (node (node (lf 253977) (lf 783713204634501150) (lf 253977) (lf 253977)) (node (lf 69823350956063) (lf 13959856148) (lf 69823350956063) (lf 69823350956063)) (lf 15638257831) (lf 3309941))) (node (node (node (lf 13355786375) (lf 131952335093872) (lf 13355786375) (lf 13355786375)) (node (lf 33538124898341) (lf 1144008871808827436) (lf 33538124898341) (lf 33538124898341)) (node (lf 128107668906121) (lf 15570960488) (lf 128107668906121) (lf 128107668906121)) (lf 7584194665)) (node (node (lf 43433863553039) (lf 6198817661073102192664) (lf 43433863553039) (lf 43433863553039)) (node (lf 64325524299827) (lf 918839885153534016) (lf 64325524299827) (lf 64325524299827)) (lf 1080978823360086160) (lf 1148555360443678942)) (node (node (lf 3691192343) (lf 864790088797028380) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648939) (lf 90169080578056) (lf 103916399648939) (lf 103916399648939)) (lf 1826975) (lf 3309887)) (node (node (lf 1368227) (lf 837756400163045406) (lf 1368227) (lf 1368227)) (node (lf 106115691372703) (lf 103365099356196) (lf 106115691372703) (lf 106115691372703)) (lf 132506789404873) (lf 878294295977984016))) (node (node (node (lf 84122371432581) (lf 810727101253779472) (lf 84122371432581) (lf 84122371432581)) (node (lf 103915460010125) (lf 95665834098734) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 9002893911361545863218) (lf 130306155323595) (lf 130306155323595)) (lf 16846315699)) (node (node (lf 6420178585566483398790) (lf 783709906099617816) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702322573477) (lf 1144026463994839116) (lf 134702322573477) (lf 134702322573477)) (lf 134705007206549) (lf 925761)) (node (node (lf 10268893321) (lf 105561438289948) (lf 10268893321) (lf 10268893321)) (node (lf 1548349) (lf 6567779557548658819084) (lf 1548349) (lf 1548349)) (lf 1990851) (lf 3408207)) (node (node (lf 8412490009117514285188) (lf 9372026940224896368670) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9371810785588751548574) (lf 103365233573926) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 15906726059) (lf 13087244316))))) (node (node (node (node (node (lf 1106053) (lf 89620801847326) (lf 1106053) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 6641602578033813061672) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953567420) (lf 129753513033766) (lf 12953567420) (lf 12953567420)) (lf 15772246187)) (node (node (lf 110511187435657) (lf 79173158928400) (lf 110511187435657) (lf 110511187435657)) (node (lf 1062952877763674276) (lf 837768494790950964) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 130306155323589) (lf 9002866895261339729980) (lf 130306155323589) (lf 130306155323589)) (lf 68727597867061)) (node (node (lf 7600842271574514024582) (lf 7527091320773662916632) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 16443154597) (lf 1080980467123880020) (lf 16443154597) (lf 16443154597)) (lf 9002984002601856041108) (lf 3514795)) (node (node (lf 972861642219094152) (lf 927853678659469340) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860085) (lf 6567806579146423091212) (lf 68723570860085) (lf 68723570860085)) (lf 7315726437) (lf 3473749))) (node (node (node (lf 872488965) (lf 107214061633582) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 864783495485456424) (lf 57727112241189) (lf 57727112241189)) (node (lf 8412670172896167502018) (lf 13960036394) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1080994217999302828)) (node (node (lf 10403045515) (lf 783705508321542160) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 837769594302578742) (lf 105015105904783) (lf 105015105904783)) (lf 61028197556239) (lf 16577880247)) (node (node (lf 3422724115) (lf 756691601501437980) (lf 3422724115) (lf 3422724115)) (node (lf 12282290327) (lf 14161313828) (lf 12282290327) (lf 12282290327)) (lf 2023623) (lf 3178789)) (node (node (lf 10551816850382935736334) (lf 7084306415907579953182) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 103916332548268) (lf 6936777490517815869454) (lf 103916332548268) (lf 103916332548268)) (lf 15906676901) (lf 3309929))) (node (node (node (lf 11074183301) (lf 102265521143866) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 837764096744439852) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259970569) (lf 130853829984306) (lf 57729259970569) (lf 57729259970569)) (lf 140203773452495)) (node (node (lf 112711552868493) (lf 711652306021744664) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816485367955) (lf 864793391358541882) (lf 102816485367955) (lf 102816485367955)) (lf 114912858316945) (lf 8389566573)) (node (node (lf 117108257235091) (lf 1144006672784883740) (lf 117108257235091) (lf 117108257235091)) (node (lf 105565331456152) (lf 1044951123972915250) (lf 105565331456152) (lf 105565331456152)) (lf 1728715) (lf 3506485)) (node (node (lf 237585) (lf 8855247890182446678046) (lf 237585) (lf 237585)) (node (lf 69823216705583) (lf 936852086518677524) (lf 69823216705583) (lf 69823216705583)) (lf 15503777959) (lf 3539321))) (node (node (node (lf 13356032135) (lf 684626310076760080) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 7084387489496965791790) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443753096) (lf 134155988795496) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507124990184)) (node (node (lf 87420906365063) (lf 8855148807692109463576) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299813) (lf 954868682172563520) (lf 64325524299813) (lf 64325524299813)) (lf 1990867) (lf 8523849849)) (node (node (lf 12282175639) (lf 918834384642424860) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276715) (lf 127552476479496) (lf 105015911276715) (lf 105015911276715)) (lf 1925349) (lf 3260741)) (node (node (lf 88255274414891845003001860) (lf 864777998195752990) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911309487) (lf 129753378816036) (lf 105015911309487) (lf 105015911309487)) (lf 1080992019110461640) (lf 107212585271320)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 127005338443943) (lf 774711502937882664) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663171) (lf 8707664934791293583398) (lf 1663171) (lf 1663171)) (lf 110016824881924623630630956)) (node (node (lf 7379382255801213173892) (lf 7084261372214724771856) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1433647) (lf 864790092823658548) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 9003074085033454960744) (lf 130306155323533) (lf 130306155323533)) (lf 134706483601589)) (node (node (lf 1140973577) (lf 837753101896597528) (lf 1140973577) (lf 1140973577)) (node (lf 134702322458773) (lf 131949717815408) (lf 134702322458773) (lf 134702322458773)) (lf 1540295949250248726) (lf 3293449)) (node (node (lf 10671579283) (lf 113257751363612) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311901) (lf 107761535320076) (lf 68723839311901) (lf 68723839311901)) (lf 7852630117) (lf 3359067))) (node (node (node (lf 2483134469) (lf 107214464286772) (lf 2483134469) (lf 2483134469)) (node (lf 92919941079177) (lf 954855488033030184) (lf 92919941079177) (lf 92919941079177)) (node (lf 1630279) (lf 6936777505910978658346) (lf 1630279) (lf 1630279)) (lf 69826438094895)) (node (node (lf 13624500363) (lf 837748703850086416) (lf 13624500363) (lf 13624500363)) (node (lf 131404458746023) (lf 9371810780636921724982) (lf 131404458746023) (lf 131404458746023)) (lf 1504262753983447054) (lf 1144050111280365750)) (node (node (lf 12013756563) (lf 864777994168942620) (lf 12013756563) (lf 12013756563)) (node (lf 12953510069) (lf 14966734898) (lf 12953510069) (lf 12953510069)) (lf 14564368585) (lf 3309861)) (node (node (lf 999903581552459926) (lf 756691607138664478) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356244527) (lf 6936714443421567451156) (lf 35738356244527) (lf 35738356244527)) (lf 9003074085041038983332) (lf 3342701))) (node (node (node (lf 1105927) (lf 107215269593152) (lf 1105927) (lf 1105927)) (node (lf 129205167055019) (lf 900814491796176940) (lf 129205167055019) (lf 129205167055019)) (node (lf 128106595147913) (lf 13960183868) (lf 128106595147913) (lf 128106595147913)) (lf 9372026984762366017710)) (node (node (lf 7527046280383705464964) (lf 837753097467166744) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8929061901273753084066) (lf 1080966173204283450) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 132505178579145) (lf 2089087)) (node (node (lf 117110136316053) (lf 94566321848348) (lf 117110136316053) (lf 117110136316053)) (node (lf 94902964506261946789871642) (lf 1099000917242314812) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 1663131) (lf 3506487)) (node (node (lf 532497) (lf 7084369466302363254814) (lf 532497) (lf 532497)) (node (lf 69823216672799) (lf 6272640672762163413028) (lf 69823216672799) (lf 69823216672799)) (lf 66528037642281) (lf 3441021))) (node (node (node (lf 79791760605864921497911300) (lf 7084234350616960499728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59927477723149) (lf 864786794020339758) (lf 59927477723149) (lf 59927477723149)) (node (lf 15772262603) (lf 936852088531943474) (lf 15772262603) (lf 15772262603)) (lf 132506990739664)) (node (node (lf 113810124972175) (lf 6346436649659320827928) (lf 113810124972175) (lf 113810124972175)) (node (lf 11363716799950764670996) (lf 9372026958916594040896) (lf 11363716799950764670996) (lf 11363716799950764670996)) (lf 1531287650685304900) (lf 1040449)) (node (node (lf 12282224791) (lf 100063880069148) (lf 12282224791) (lf 12282224791)) (node (lf 138001260109995) (lf 8707709954294892953608) (lf 138001260109995) (lf 138001260109995)) (lf 1925351) (lf 3424585)) (node (node (lf 125906229469349) (lf 9371864810638310735902) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551866543) (lf 7010564478907416199204) (lf 140200551866543) (lf 140200551866543)) (lf 1080992018976014504) (lf 98966985670684)))) (node (node (node (node (lf 1597575) (lf 92369916461096) (lf 1597575) (lf 1597575)) (node (lf 127005338427527) (lf 783718702461075496) (lf 127005338427527) (lf 127005338427527)) (node (lf 97926681115941660810297348) (lf 936853187238281254) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 132507057823949)) (node (node (lf 7379454317793767399556) (lf 6346436645261274316816) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 61027123585067) (lf 927840487338524724) (lf 61027123585067) (lf 61027123585067)) (lf 130306960629901) (lf 1103514964915290292)) (node (node (lf 114908697059465) (lf 954846691940007960) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437260579116744491030) (lf 14966390792) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 2023641) (lf 3293461)) (node (node (lf 12550627467) (lf 131949449314332) (lf 12550627467) (lf 12550627467)) (node (lf 68723570745373) (lf 8707664920497642422284) (lf 68723570745373) (lf 68723570745373)) (lf 7852564517) (lf 3318163))) (node (node (node (lf 4630814725) (lf 878307492667850806) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 92367299215400) (lf 128104447402121) (lf 128104447402121)) (node (lf 13490512007) (lf 936852087995072554) (lf 13490512007) (lf 13490512007)) (lf 140203907735787)) (node (node (lf 42334217707533) (lf 954842293893496848) (lf 42334217707533) (lf 42334217707533)) (node (lf 1071961176664260774) (lf 954863184614424630) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 131405532717199) (lf 8389615675)) (node (node (lf 46731190542357) (lf 86869740339228) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282306713) (lf 14161576004) (lf 12282306713) (lf 12282306713)) (lf 1007643) (lf 3227943)) (node (node (lf 2080612377) (lf 774706005648179230) (lf 2080612377) (lf 2080612377)) (node (lf 69823350956087) (lf 97866467393556) (lf 69823350956087) (lf 69823350956087)) (lf 16040927463) (lf 3342703))) (node (node (node (lf 9597689991) (lf 1144021520621748288) (lf 9597689991) (lf 9597689991)) (node (lf 8633913990596238000266) (lf 1080958476891324460) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 128107668971721) (lf 134153036005436) (lf 128107668971721) (lf 128107668971721)) (lf 62129856946281)) (node (node (lf 1171471) (lf 83570937004056) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 1144016568390221882) (lf 1482805) (lf 1482805)) (lf 1080978823360118984) (lf 140204578889919)) (node (node (lf 954862087049461892) (lf 95665565057052) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 6936606350433440595976) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 14832795852) (lf 3440955)) (node (node (lf 352291) (lf 9371765731446508404766) (lf 352291) (lf 352291)) (node (lf 106115691405471) (lf 93469494558756) (lf 106115691405471) (lf 106115691405471)) (lf 108807456308923179341512744) (lf 3473791))) (node (node (node (lf 92919001325703) (lf 711647907975233552) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915460059277) (lf 954858786836348974) (lf 103915460059277) (lf 103915460059277)) (node (lf 1679437) (lf 8707718984583891894322) (lf 1679437) (lf 1679437)) (lf 16846332147)) (node (node (lf 96217938911367) (lf 774702707113295896) (lf 96217938911367) (lf 96217938911367)) (node (lf 16443154611) (lf 109959485259848) (lf 16443154611) (lf 16443154611)) (lf 134705007239381) (lf 1024065)) (node (node (lf 1677893641) (lf 1144016568389681180) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150619963546) (lf 81373255860236) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1990891) (lf 3457357)) (node (node (lf 125905692565637) (lf 954849990743326750) (lf 125905692565637) (lf 125905692565637)) (node (lf 140200551833759) (lf 93469628776486) (lf 140200551833759) (lf 140200551833759)) (lf 16040960235) (lf 10939727900)))) (node (node (node (node (lf 1335443) (lf 1144021519011135528) (lf 1335443) (lf 1335443)) (node (lf 8486322021408760414342) (lf 819747499211669544) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 125908377215173) (lf 97867943788586) (lf 125908377215173) (lf 125908377215173)) (lf 1080994218402152620)) (node (node (lf 9597722763) (lf 9371702673355143708688) (lf 9597722763) (lf 9597722763)) (node (lf 61026049777679) (lf 98964368982068) (lf 61026049777679) (lf 61026049777679)) (lf 8707854109071898132620) (lf 8523817079)) (node (node (lf 114358941237388) (lf 9372026936926361485336) (lf 114358941237388) (lf 114358941237388)) (node (lf 12819292339) (lf 950362884998135822) (lf 12819292339) (lf 12819292339)) (lf 1728663) (lf 3408159)) (node (node (lf 4093878293) (lf 139646433427484) (lf 4093878293) (lf 4093878293)) (node (lf 106115557138605) (lf 9002857861673805905932) (lf 106115557138605) (lf 106115557138605)) (lf 15638241477) (lf 3228003))) (node (node (node (lf 13221568645) (lf 107214598537270) (lf 13221568645) (lf 13221568645)) (node (lf 15637749897) (lf 810742498980167724) (lf 15637749897) (lf 15637749897)) (node (lf 1646665) (lf 107764085456946) (lf 1646665) (lf 1646665)) (lf 140203907735759)) (node (node (lf 95117487743115) (lf 9372026932528314974224) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284441139) (lf 100063880609846) (lf 32439284441139) (lf 32439284441139)) (lf 8781650092566125265038) (lf 17114816699)) (node (node (lf 83418980840614172431630340) (lf 900812289282998300) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12953395353) (lf 15973736558) (lf 12953395353) (lf 12953395353)) (lf 2056413) (lf 3244331)) (node (node (lf 253969) (lf 783713204902936606) (lf 253969) (lf 253969)) (node (lf 34638576148527) (lf 129752305074196) (lf 34638576148527) (lf 34638576148527)) (lf 16577847527) (lf 3252619))) (node (node (node (lf 10134610055) (lf 131954482577520) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 7822230230848925761582) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 15973613678) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 132507192107241)) (node (node (lf 43433863667727) (lf 6641539518842936737816) (lf 43433863667727) (lf 43433863667727)) (node (lf 29140480991253) (lf 918839885421969472) (lf 29140480991253) (lf 29140480991253)) (lf 1080978823225868432) (lf 1148555360443547838)) (node (node (lf 3691241495) (lf 98964099989532) (lf 3691241495) (lf 3691241495)) (node (lf 103916399648923) (lf 6936714436824497684488) (lf 103916399648923) (lf 103916399648923)) (lf 843877) (lf 3350935)) (node (node (lf 1400995) (lf 837756400431480862) (lf 1400995) (lf 1400995)) (node (lf 140200686117047) (lf 104464611000356) (lf 140200686117047) (lf 140200686117047)) (lf 132506789404841) (lf 1080971123154092056))) (node (node (node (lf 92918464454789) (lf 837748699420655632) (lf 92918464454789) (lf 92918464454789)) (node (lf 130304812884133) (lf 1144009971320422446) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912724082829) (lf 1098992670234017842) (lf 114912724082829) (lf 114912724082829)) (lf 9224480056519836713138)) (node (node (lf 7600770206283894702214) (lf 783709906368053272) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685058213) (lf 1080977168320561230) (lf 12685058213) (lf 12685058213)) (lf 134704470204565) (lf 3162371)) (node (node (lf 10268876937) (lf 1144019866924613660) (lf 10268876937) (lf 10268876937)) (node (lf 35738222026781) (lf 6936714439023520940044) (lf 35738222026781) (lf 35738222026781)) (lf 1990819) (lf 3457359)) (node (node (lf 8412526037914533249156) (lf 86869741076510) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 9371810785588483047582) (lf 104464745218086) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16846282987) (lf 756694358199435294))))) (node (node (node (node (node (lf 1138821) (lf 107212987891742) (lf 1138821) (lf 1138821)) (node (lf 88859811120682653817520134) (lf 6715389554328785485864) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 565315) (lf 134151559610406) (lf 565315) (lf 565315)) (lf 9224444023324234301610)) (node (node (lf 110512261177481) (lf 1143993478645252112) (lf 110512261177481) (lf 110512261177481)) (node (lf 1062944631225090188) (lf 837768495059386420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724033677) (lf 8707746011679214305340) (lf 114912724033677) (lf 114912724033677)) (lf 66528305913909)) (node (node (lf 1187857) (lf 819738703118647320) (lf 1187857) (lf 1187857)) (node (lf 16443154581) (lf 116556555026516) (lf 16443154581) (lf 16443154581)) (lf 9003002017000365523092) (lf 3547567)) (node (node (lf 2080612379) (lf 112158239719452) (lf 2080612379) (lf 2080612379)) (node (lf 33539064438813) (lf 97865930522636) (lf 33539064438813) (lf 33539064438813)) (lf 7852597349) (lf 3490133))) (node (node (node (lf 2483101701) (lf 95668451377198) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 864783495753891880) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412634141899923931268) (lf 127554758180906) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1957999)) (node (node (lf 11476787339) (lf 810727105817378832) (lf 11476787339) (lf 11476787339)) (node (lf 131404458746027) (lf 9371783759039157452854) (lf 131404458746027) (lf 131404458746027)) (lf 1504262753983479878) (lf 17114783975)) (node (node (lf 10134659219) (lf 783713199668314140) (lf 10134659219) (lf 10134659219)) (node (lf 16577388711) (lf 14966620196) (lf 16577388711) (lf 16577388711)) (lf 1630359) (lf 3195173)) (node (node (lf 87421577519247) (lf 7600815249972386922526) (lf 87421577519247) (lf 87421577519247)) (node (lf 105565801316524) (lf 8707709957593427836942) (lf 105565801316524) (lf 105565801316524)) (lf 16443547845) (lf 3342697))) (node (node (node (lf 13221666949) (lf 107214866972730) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 837764097012875308) (lf 102816082665643) (lf 102816082665643)) (node (lf 1477237857281687620) (lf 134152364916786) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 140203773452463)) (node (node (lf 112711552835717) (lf 756688302966538264) (lf 112711552835717) (lf 112711552835717)) (node (lf 102816619585683) (lf 9371810782835944980538) (lf 102816619585683) (lf 102816619585683)) (lf 132505178595529) (lf 8389566525)) (node (node (lf 117110136283283) (lf 783720896249823260) (lf 117110136283283) (lf 117110136283283)) (node (lf 105565197238424) (lf 1044957721042681906) (lf 105565197238424) (lf 105565197238424)) (lf 2056403) (lf 3522869)) (node (node (lf 532509) (lf 810734802398773278) (lf 532509) (lf 532509)) (node (lf 69823216705567) (lf 9002857866071852417044) (lf 69823216705567) (lf 69823216705567)) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 7305658333200028598407) (lf 5829855753602429288464) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538124849165) (lf 837765196256067630) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 130857722298476) (lf 5302231115) (lf 5302231115)) (lf 1085498367919587536)) (node (node (lf 96216999387271) (lf 711652312061558808) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325524299797) (lf 954868682440998976) (lf 64325524299797) (lf 64325524299797)) (lf 1728659) (lf 1040509)) (node (node (lf 10671546515) (lf 927841584031383580) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 129751499767816) (lf 105015911211163) (lf 105015911211163)) (lf 1990885) (lf 3293509)) (node (node (lf 88255274414894044026257412) (lf 9371810767442782191646) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 105015911309471) (lf 130852890460196) (lf 105015911309471) (lf 105015911309471)) (lf 1080992019110461608) (lf 107212987154460)))) (node (node (node (node (lf 1138823) (lf 774711505823563816) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 9371720700947792756776) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613893) (lf 7010609516003201613862) (lf 1613893) (lf 1613893)) (lf 110016382146554406048989228)) (node (node (lf 7379454313395251101828) (lf 711647914015047696) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 34637770743847) (lf 8855337974269622157364) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306960629957) (lf 9003083092232709718120) (lf 130306960629957) (lf 130306960629957)) (lf 134706416615636)) (node (node (lf 1140957193) (lf 864774699392434200) (lf 1140957193) (lf 1140957193)) (node (lf 9002857884217955877012) (lf 1144046255204139120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1777875) (lf 3244301)) (node (node (lf 10671579275) (lf 113258019799068) (lf 10671579275) (lf 10671579275)) (node (lf 33538661785629) (lf 127552744914956) (lf 33538661785629) (lf 33538661785629)) (lf 7315693637) (lf 3391835))) (node (node (node (lf 4630618117) (lf 98966986260532) (lf 4630618117) (lf 4630618117)) (node (lf 128104447402149) (lf 1080956277599633448) (lf 128104447402149) (lf 128104447402149)) (node (lf 5302198343) (lf 7010564482205951082538) (lf 5302198343) (lf 5302198343)) (lf 110621361578709332567834670)) (node (node (lf 7453250302387237781643) (lf 864770301345923088) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 900819989085880374) (lf 131403384938639) (lf 131403384938639)) (lf 114912858300559) (lf 8121131113)) (node (node (lf 7748434236364146507923) (lf 918821190502694940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405017) (lf 14161510460) (lf 12282405017) (lf 12282405017)) (lf 14564368537) (lf 3326245)) (node (node (lf 999903581552459918) (lf 9371702681051725103134) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738356244511) (lf 9002749779680795328532) (lf 35738356244511) (lf 35738356244511)) (lf 7449944167) (lf 3162479))) (node (node (node (lf 1006706695) (lf 105564056027200) (lf 1006706695) (lf 1006706695)) (node (lf 6862972516324592599178) (lf 954857687056285740) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 128107132035269) (lf 127555966140476) (lf 128107132035269) (lf 128107132035269)) (lf 8855513644349823500462)) (node (node (lf 918828891648401546) (lf 864774695634042904) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8929043885775664726162) (lf 1080966173472718906) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 114912724066449) (lf 8523735103)) (node (node (lf 117110136283269) (lf 819750793317302300) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558541550665770) (lf 1044957721847988286) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 2056347) (lf 3522871)) (node (node (lf 10625612833327407104016) (lf 7527091324072197799966) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 69823216607263) (lf 91270471270436) (lf 69823216607263) (lf 69823216607263)) (lf 62129453998121) (lf 3383707))) (node (node (node (lf 79791760605869319544422404) (lf 8855121781696298680336) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915460059301) (lf 864786794288775214) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 8781496953679609561138) (lf 13758980235) (lf 13758980235)) (lf 1990771)) (node (node (lf 113811198713999) (lf 756688308335345688) (lf 113811198713999) (lf 113811198713999)) (node (lf 12685058227) (lf 105561438748736) (lf 12685058227) (lf 12685058227)) (lf 1531270608053633044) (lf 8389599345)) (node (node (lf 12282159239) (lf 864793387331960860) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 9002857859474782650376) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1990887) (lf 3375437)) (node (node (lf 125905424130181) (lf 927828392710619166) (lf 125905424130181) (lf 125905424130181)) (node (lf 140200551866527) (lf 8707664933691781955620) (lf 140200551866527) (lf 140200551866527)) (lf 7449976939) (lf 100066497314844)))) (node (node (node (node (lf 1204363) (lf 107213658980392) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 7379508369780556333096) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 97926681115943859833552900) (lf 8707718977986822127654) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 132507057823917)) (node (node (lf 1006739467) (lf 7084306408210998558736) (lf 1006739467) (lf 1006739467)) (node (lf 61026049810447) (lf 8855392017465150701620) (lf 61026049810447) (lf 61026049810447)) (lf 8707854109071898132676) (lf 1103514964915290292)) (node (node (lf 114908697043081) (lf 954846692208443416) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544503578662) (lf 14966423564) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1777815) (lf 3375385)) (node (node (lf 837756402512576650) (lf 131949717749788) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115557187765) (lf 9002812825677532119052) (lf 106115557187765) (lf 106115557187765)) (lf 6778560549) (lf 3514795))) (node (node (node (lf 9463472261) (lf 100066497855542) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 1144006672785539112) (lf 11342749833) (lf 11342749833)) (node (lf 15503843527) (lf 8781496949281563050026) (lf 15503843527) (lf 15503843527)) (lf 132507192090799)) (node (node (lf 42334217805837) (lf 954842294161932304) (lf 42334217805837) (lf 42334217805837)) (node (lf 1071952929991475342) (lf 954863184882860086) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 8781650092566125297862) (lf 8523833403)) (node (node (lf 46732801155093) (lf 1144001175226662940) (lf 46732801155093) (lf 46732801155093)) (node (lf 12953493673) (lf 1827024) (lf 12953493673) (lf 12953493673)) (lf 1558312546783019034) (lf 3309863)) (node (node (lf 2080612369) (lf 6862972508620426952734) (lf 2080612369) (lf 2080612369)) (node (lf 35738356146207) (lf 103364025614356) (lf 35738356146207) (lf 35738356146207)) (lf 16577798375) (lf 3482023))) (node (node (node (lf 10134560903) (lf 116561319788628) (lf 10134560903) (lf 10134560903)) (node (lf 8633913991695749628042) (lf 94566322470956) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311039013001) (lf 129755123646526) (lf 119311039013001) (lf 119311039013001)) (lf 7584211053)) (node (node (lf 25840603766799) (lf 83571205439512) (lf 25840603766799) (lf 25840603766799)) (node (lf 33538661834789) (lf 900825486644019264) (lf 33538661834789) (lf 33538661834789)) (lf 941365585509941392) (lf 140204578824383)) (node (node (lf 954862087250813060) (lf 95665833492508) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105016045559987) (lf 78074452492296) (lf 105016045559987) (lf 105016045559987)) (lf 1827023) (lf 3506491)) (node (node (lf 417827) (lf 7084387480700872769566) (lf 417827) (lf 417827)) (node (lf 140200686117051) (lf 6567806592340562624548) (lf 140200686117051) (lf 140200686117051)) (lf 108807751488355205487591464) (lf 107212047613968))) (node (node (node (lf 110511187370119) (lf 756683904920027152) (lf 110511187370119) (lf 110511187370119)) (node (lf 130304812884139) (lf 1080959576134516782) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 8781505960878864318514) (lf 59928551661581) (lf 59928551661581)) (lf 16443662515)) (node (node (lf 113810124955783) (lf 6715398552731947221016) (lf 113810124955783) (lf 113810124955783)) (node (lf 103915996995733) (lf 1080976068808933452) (lf 103915996995733) (lf 103915996995733)) (lf 134704738771093) (lf 991345)) (node (node (lf 1261021641035644936) (lf 954868679756480540) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224218816401005428890) (lf 6936642381429482881036) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1925315) (lf 3539277)) (node (node (lf 6641602578041397330052) (lf 1080950780041494558) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 140200551768223) (lf 6936741474914936373286) (lf 140200551768223) (lf 140200551768223)) (lf 16846266603) (lf 13087211548)))) (node (node (node (node (lf 1597587) (lf 94568939716652) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 837761897721184296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111478853765) (lf 103365502009386) (lf 117111478853765) (lf 117111478853765)) (lf 8855504637150434525356)) (node (node (lf 10403029131) (lf 774698309066784784) (lf 10403029131) (lf 10403029131)) (node (lf 105015105904807) (lf 1144013269855305780) (lf 105015105904807) (lf 105015105904807)) (lf 8707854107422429315212) (lf 8121147447)) (node (node (lf 114358941237384) (lf 83571206193176) (lf 114358941237384) (lf 114358941237384)) (node (lf 12282388647) (lf 1004406080526581774) (lf 12282388647) (lf 12282388647)) (lf 1827015) (lf 3473695)) (node (node (lf 4093878285) (lf 139646433460252) (lf 4093878285) (lf 4093878285)) (node (lf 864795044787683500) (lf 9003074034455920082956) (lf 864795044787683500) (lf 864795044787683500)) (lf 15638241445) (lf 3342691))) (node (node (node (lf 10000375941) (lf 878307492936286266) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 810742499248603180) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729259987013) (lf 13960101938) (lf 57729259987013) (lf 57729259987013)) (lf 140203907735727)) (node (node (lf 112709673787531) (lf 79173159682064) (lf 112709673787531) (lf 112709673787531)) (node (lf 92487031301390908245950482) (lf 1144014369366933558) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 8781650092016033906830) (lf 16846315707)) (node (node (lf 83418980840616371454885892) (lf 1080956277062172700) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 105565331554472) (lf 16376291444) (lf 105565331554472) (lf 105565331554472)) (lf 1810587) (lf 3326251)) (node (node (lf 532511) (lf 9371729702649489375262) (lf 532511) (lf 532511)) (node (lf 34638576148511) (lf 134150351650836) (lf 34638576148511) (lf 34638576148511)) (lf 16040911047) (lf 3375481))) (node (node (node (lf 11208351879) (lf 13087244408) (lf 11208351879) (lf 11208351879)) (node (lf 59926403964965) (lf 810743598491795502) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 16376266868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507192107217)) (node (node (lf 87420906365067) (lf 6862900447727854010392) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987412517) (lf 9371864829330008408128) (lf 64324987412517) (lf 64324987412517)) (lf 696403) (lf 1148555359906676926)) (node (node (lf 10268893331) (lf 98964368424988) (lf 10268893331) (lf 10268893331)) (node (lf 138001394393267) (lf 91268592222216) (lf 138001394393267) (lf 138001394393267)) (lf 876647) (lf 3547567)) (node (node (lf 1466531) (lf 9371783745845017919518) (lf 1466531) (lf 1466531)) (node (lf 106115691307167) (lf 107763145932836) (lf 106115691307167) (lf 106115691307167)) (lf 132506789388489) (lf 107212585238552))) (node (node (node (lf 92919001325701) (lf 864770297587531792) (lf 92919001325701) (lf 92919001325701)) (node (lf 130303739076749) (lf 1144009971320455214) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871749) (lf 9003074055346641010738) (lf 130305886871749) (lf 130305886871749)) (lf 2007157)) (node (node (lf 7600842263877932630150) (lf 810731503863889944) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685058197) (lf 113258020143182) (lf 12685058197) (lf 12685058197)) (lf 9003002018649834406084) (lf 3252619)) (node (node (lf 119307280490633) (lf 1080973869248479260) (lf 119307280490633) (lf 119307280490633)) (node (lf 68723839311931) (lf 91268860657676) (lf 68723839311931) (lf 68723839311931)) (lf 1597603) (lf 3490127)) (node (node (lf 8412526040113556504708) (lf 1144001175227400222) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1581121) (lf 107763280150566) (lf 1581121) (lf 1581121)) (lf 16040943819) (lf 810737553727979550))))) (node (node (node (node (node (lf 1204357) (lf 89620801880094) (lf 1204357) (lf 1204357)) (node (lf 100617059377319) (lf 6862963506918730334248) (lf 100617059377319) (lf 100617059377319)) (node (lf 1614019) (lf 7010564480006927826982) (lf 1614019) (lf 1614019)) (lf 62129722466349)) (node (node (lf 110512261243017) (lf 6198817656675055681552) (lf 110512261243017) (lf 110512261243017)) (node (lf 1062952877763674252) (lf 7822284277342989189172) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306960662733) (lf 1071971073140834364) (lf 130306960662733) (lf 130306960662733)) (lf 68727329169461)) (node (node (lf 9346855575561) (lf 819738703387082776) (lf 9346855575561) (lf 9346855575561)) (node (lf 103915996881045) (lf 1144030862041350228) (lf 103915996881045) (lf 103915996881045)) (lf 581655) (lf 3178761)) (node (node (lf 3959660571) (lf 112158508154908) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860077) (lf 103363488743436) (lf 68723570860077) (lf 68723570860077)) (lf 7047258181) (lf 3539285))) (node (node (node (lf 4630585349) (lf 107214061666350) (lf 4630585349) (lf 4630585349)) (node (lf 57727112224777) (lf 9371810772940340330536) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412670170696942895236) (lf 129753781469226) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 69826572574799)) (node (node (lf 13624270987) (lf 810727106085814288) (lf 13624270987) (lf 13624270987)) (node (lf 131403384971407) (lf 864791192066850870) (lf 131403384971407) (lf 131403384971407)) (lf 1504245711217672206) (lf 17114783927)) (node (node (lf 10403094675) (lf 810734797835190300) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 14966636582) (lf 105015642742935) (lf 105015642742935)) (lf 2023575) (lf 3227941)) (node (node (lf 105014031999119) (lf 8855193846986918133790) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 90169885884436) (lf 1564735) (lf 1564735)) (lf 16443547813) (lf 3178861))) (node (node (node (lf 13221798021) (lf 1080969474624847936) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 864785694508711980) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107132035271) (lf 104466221613116) (lf 128107132035271) (lf 128107132035271)) (lf 140203773255855)) (node (node (lf 774698310208405636) (lf 774702701744455704) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 133603213631667) (lf 954865383637680186) (lf 133603213631667) (lf 133603213631667)) (lf 114912858284177) (lf 8389500989)) (node (node (lf 99516071190661) (lf 927836086473162780) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 122609506680892) (lf 1531963) (lf 1531963)) (lf 1728667) (lf 3408183)) (node (node (lf 204817) (lf 810734802667208734) (lf 204817) (lf 204817)) (node (lf 34638307647519) (lf 9002866873271107174420) (lf 34638307647519) (lf 34638307647519)) (lf 1908841) (lf 3219847))) (node (node (node (lf 40134926082057) (lf 6198790635077291409424) (lf 40134926082057) (lf 40134926082057)) (node (lf 59927477723173) (lf 9371783754641110941742) (lf 59927477723173) (lf 59927477723173)) (node (lf 7181295691) (lf 134156257230956) (lf 7181295691) (lf 7181295691)) (lf 132507124990160)) (node (node (lf 113809185431687) (lf 711652312329994264) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987297813) (lf 1080969471739166784) (lf 64324987297813) (lf 64324987297813)) (lf 1744981) (lf 1040505)) (node (node (lf 12282159251) (lf 1080963973643681820) (lf 12282159251) (lf 12282159251)) (node (lf 138001528610987) (lf 8707664918298619166728) (lf 138001528610987) (lf 138001528610987)) (lf 1876163) (lf 3342661)) (node (node (lf 99517413531813) (lf 900806795214782494) (lf 99517413531813) (lf 99517413531813)) (node (lf 140200551866551) (lf 134151425392676) (lf 140200551866551) (lf 140200551866551)) (lf 1049465172316979368) (lf 92369915805724)))) (node (node (node (node (lf 1204359) (lf 878296496611885096) (lf 1204359) (lf 1204359)) (node (lf 127004935774343) (lf 7600842277067709333544) (lf 127004935774343) (lf 127004935774343)) (node (lf 46734412161093) (lf 936852087726637094) (lf 46734412161093) (lf 46734412161093)) (lf 132507057873101)) (node (node (lf 7379454317793297612932) (lf 711647914283483152) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 25841409253391) (lf 900818889574252596) (lf 25841409253391) (lf 25841409253391)) (node (lf 121509793800333) (lf 9003083094431732973676) (lf 121509793800333) (lf 121509793800333)) (lf 134706416615604)) (node (node (lf 79724190736521) (lf 864774699660869656) (lf 79724190736521) (lf 79724190736521)) (node (lf 1499191) (lf 1144046255204171888) (lf 1499191) (lf 1499191)) (lf 1827033) (lf 3178773)) (node (node (lf 12550660251) (lf 116556286296092) (lf 12550660251) (lf 12550660251)) (node (lf 68723570810925) (lf 129751768203276) (lf 68723570810925) (lf 68723570810925)) (lf 7315693605) (lf 3490139))) (node (node (node (lf 2483200005) (lf 107214464319540) (lf 2483200005) (lf 2483200005)) (node (lf 11342766217) (lf 1080956277868068904) (lf 11342766217) (lf 11342766217)) (node (lf 13893181639) (lf 8707664936990316838954) (lf 13893181639) (lf 13893181639)) (lf 110621361578709332567638062)) (node (node (lf 1155085) (lf 864770301614358544) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 918834387595395126) (lf 131404458745999) (lf 131404458745999)) (lf 114912858267791) (lf 1693419988264583272)) (node (node (lf 1220629) (lf 1080950779503951900) (lf 1220629) (lf 1220629)) (node (lf 12953510057) (lf 14966816828) (lf 12953510057) (lf 12953510057)) (lf 14564270233) (lf 3162407)) (node (node (lf 999903581552427150) (lf 6420241643651337650206) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956091) (lf 91269397528596) (lf 69823350956091) (lf 69823350956091)) (lf 7047274535) (lf 3244399))) (node (node (node (lf 2617319431) (lf 105561438314560) (lf 2617319431) (lf 2617319431)) (node (lf 8633913991695816810658) (lf 954857687324721196) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 114912455598217) (lf 129754989428796) (lf 114912455598217) (lf 114912455598217)) (lf 9372022478413690945710)) (node (node (lf 918828891447050372) (lf 918817891967795224) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8929061900174174208146) (lf 102262903865402) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 132505178579089) (lf 14093884496544902529086)) (node (node (lf 810731505810817156) (lf 918829986595848220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94905178124558541550665754) (lf 1099008066416705644) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 9224371956932425629850) (lf 3359035)) (node (node (lf 303139) (lf 819742001653530654) (lf 303139) (lf 303139)) (node (lf 96111964126363120197550110) (lf 6936723459416915230756) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 66527500509225) (lf 3408255))) (node (node (node (lf 84122371432583) (lf 684626316250775568) (lf 84122371432583) (lf 84122371432583)) (node (lf 95119232770189) (lf 9371810776238875213870) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 9002857882564526833714) (lf 15772278987) (lf 15772278987)) (lf 7852679219)) (node (node (lf 96217938911371) (lf 756688308603781144) (lf 96217938911371) (lf 96217938911371)) (node (lf 12148170917) (lf 1144019866925072448) (lf 12148170917) (lf 12148170917)) (lf 1531287650685304852) (lf 1024121)) (node (node (lf 6715326495144419672198) (lf 102262634922012) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9224227824150620029098) (lf 78074720927756) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892547) (lf 3391821)) (node (node (lf 99517413499013) (lf 927828392979054622) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015642808479) (lf 9002812838871671652388) (lf 105015642808479) (lf 105015642808479)) (lf 7315742763) (lf 107214597963804)))) (node (node (node (node (lf 1335435) (lf 92369916493864) (lf 1335435) (lf 1335435)) (node (lf 8486322024707362447522) (lf 8855247895680004816936) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 117111747322053) (lf 9002866883166711824422) (lf 117111747322053) (lf 117111747322053)) (lf 132507057627309)) (node (node (lf 2885787659) (lf 756683910288834576) (lf 2885787659) (lf 2885787659)) (node (lf 34637770711055) (lf 1080962874669400116) (lf 34637770711055) (lf 34637770711055)) (lf 8117504253868195217548) (lf 134705476960436)) (node (node (lf 79724123619464) (lf 1080947481506611224) (lf 79724123619464) (lf 79724123619464)) (node (lf 11437512784544503578646) (lf 1062972117002059788) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1728711) (lf 3490073)) (node (node (lf 15944730714125) (lf 1144046255204073500) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187757) (lf 7231970430594467725324) (lf 106115557187757) (lf 106115557187757)) (lf 15906709733) (lf 3162467))) (node (node (node (lf 10000343173) (lf 107214598504502) (lf 10000343173) (lf 10000343173)) (node (lf 15637749925) (lf 1144006672785571880) (lf 15637749925) (lf 15637749925)) (node (lf 13893165191) (lf 103366038880306) (lf 13893165191) (lf 13893165191)) (lf 140203907735783)) (node (node (lf 81000833945388945089052676) (lf 1080943083460100112) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1071961176664260750) (lf 1080963974181027894) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 8191291231262545068174) (lf 17114816755)) (node (node (lf 46732801187861) (lf 774711497837576220) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953493657) (lf 15571083368) (lf 12953493657) (lf 12953493657)) (lf 1827037) (lf 3326247)) (node (node (lf 253981) (lf 7084333437505344225310) (lf 253981) (lf 253981)) (node (lf 69823350956079) (lf 104463537258516) (lf 69823350956079) (lf 69823350956079)) (lf 15638257863) (lf 3228021))) (node (node (node (lf 11208302727) (lf 131954482544752) (lf 11208302727) (lf 11208302727)) (node (lf 1417261) (lf 1144008871808794668) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 129755526299716) (lf 128107132035209) (lf 128107132035209)) (lf 7584211049)) (node (node (lf 43432789811215) (lf 1143997876691763224) (lf 43432789811215) (lf 43432789811215)) (node (lf 33538661834773) (lf 900825486912454720) (lf 33538661834773) (lf 33538661834773)) (lf 1080978823360118928) (lf 140204310388927)) (node (node (lf 1237015) (lf 837768490630152220) (lf 1237015) (lf 1237015)) (node (lf 105016045559979) (lf 6936615357632695353352) (lf 105016045559979) (lf 105016045559979)) (lf 2089183) (lf 3522875)) (node (node (lf 1351843) (lf 8855274911780210950174) (lf 1351843) (lf 1351843)) (node (lf 106115691372719) (lf 97867541135396) (lf 106115691372719) (lf 106115691372719)) (lf 108807751488355205353373736) (lf 878288798419763216))) (node (node (node (lf 110512261111943) (lf 783705503086903312) (lf 110512261111943) (lf 110512261111943)) (node (lf 130303739125901) (lf 1080959576402952238) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495237412451287052) (lf 9002866889763781591090) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 16577880243)) (node (node (lf 113811198828687) (lf 8855220865286147522584) (lf 113811198828687) (lf 113811198828687)) (node (lf 134702859460787) (lf 112158508515404) (lf 134702859460787) (lf 134702859460787)) (lf 134705007206597) (lf 991297)) (node (node (lf 10268893333) (lf 105561169854492) (lf 10268893333) (lf 10268893333)) (node (lf 9224227823600260169882) (lf 90169349013516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1925283) (lf 3359055)) (node (node (lf 8412526040113757855906) (lf 1080950780309930014) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7084410014100092207262) (lf 97867675353126) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15906726091) (lf 10939760668)))) (node (node (node (node (lf 7158066364012550996100) (lf 94568939749420) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 7600923341861002149928) (lf 1384489) (lf 1384489)) (node (lf 125908377247941) (lf 104465013653546) (lf 125908377247941) (lf 125908377247941)) (lf 1080994218401956012)) (node (node (lf 11476770955) (lf 8855220860888101011472) (lf 11476770955) (lf 11476770955)) (node (lf 96218744414351) (lf 1144013269855338548) (lf 96218744414351) (lf 96218744414351)) (lf 8707854109071898083468) (lf 8523800631)) (node (node (lf 114358941221000) (lf 1143997876692516888) (lf 114358941221000) (lf 114358941221000)) (node (lf 16577388723) (lf 14161182740) (lf 16577388723) (lf 16577388723)) (lf 2023647) (lf 3490079)) (node (node (lf 1302559) (lf 6346436652957855711262) (lf 1302559) (lf 1302559)) (node (lf 105565801365684) (lf 90169483231246) (lf 105565801365684) (lf 105565801365684)) (lf 16443613413) (lf 3211625))) (node (node (node (lf 11074117765) (lf 102265521111098) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 819749698234925100) (lf 1400875) (lf 1400875)) (node (lf 40136939708425) (lf 127555295051826) (lf 40136939708425) (lf 40136939708425)) (lf 132507191861423)) (node (node (lf 95117487743109) (lf 1143993478646005776) (lf 95117487743109) (lf 95117487743109)) (node (lf 102816619602099) (lf 1144014369366966326) (lf 102816619602099) (lf 102816619602099)) (lf 114912858317001) (lf 16846250171)) (node (node (lf 83418980840616371656237060) (lf 92367030124572) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 105565331554456) (lf 16376389748) (lf 105565331554456) (lf 105565331554456)) (lf 2056415) (lf 3162419)) (node (node (lf 1946361873) (lf 7084360459103108497438) (lf 1946361873) (lf 1946361873)) (node (lf 69823216705591) (lf 6936777493816350752788) (lf 69823216705591) (lf 69823216705591)) (lf 16040911015) (lf 3408249))) (node (node (node (lf 13355835527) (lf 139651063988344) (lf 13355835527) (lf 13355835527)) (node (lf 33538124898317) (lf 810743598760230958) (lf 33538124898317) (lf 33538124898317)) (node (lf 8560262138234951729288) (lf 129757942218856) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192074449)) (node (node (lf 96216999387275) (lf 7084261376612771282968) (lf 96216999387275) (lf 96216999387275)) (node (lf 64324987412501) (lf 927847084408291392) (lf 64324987412501) (lf 64324987412501)) (lf 1745107) (lf 1148553160883421374)) (node (node (lf 10671562903) (lf 1144013269854748700) (lf 10671562903) (lf 10671562903)) (node (lf 103916399583387) (lf 93467615510536) (lf 103916399583387) (lf 103916399583387)) (lf 106994141370981130044981282) (lf 3195205)) (node (node (lf 29140078370853) (lf 7822284265248361283614) (lf 29140078370853) (lf 29140078370853)) (node (lf 140200686117039) (lf 13959987236) (lf 140200686117039) (lf 140200686117039)) (lf 132506789388457) (lf 89620399226904))) (node (node (node (lf 110512261111941) (lf 1080943082922541072) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884109) (lf 819754096281436212) (lf 130304812884109) (lf 130304812884109)) (node (lf 112713566560397) (lf 8707718990081450033212) (lf 112713566560397) (lf 112713566560397)) (lf 64329148440629)) (node (node (lf 7600842271574581174410) (lf 810731504132325400) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 16443220149) (lf 1144027563506466894) (lf 16443220149) (lf 16443220149)) (lf 8117540287063797563540) (lf 3318163)) (node (node (lf 14563877013) (lf 109959216431132) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 6936723446222775697420) (lf 33539064504365) (lf 33539064504365)) (lf 8929278100447367282850) (lf 3375445)) (node (node (lf 30239724216359) (lf 1144001175227432990) (lf 30239724216359) (lf 30239724216359)) (node (lf 532543) (lf 13960003622) (lf 532543) (lf 532543)) (lf 16040943787) (lf 864780749256523806))))))
set_option maxRecDepth 524288 in
private def p23078 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x77416842cd83ba0b32164c1dd05910b2e0ee82ca835f15640d741a98ab206a20d5c55903551b6e2ab86da8dbf155c36f4d3d8d4234f2684c1db1a1132360ed8c8c9ae705740c141b18ab206c26b8c4310a5135be696801e9adb03a46b5c18f07d206b62ac81ac9ad300d40444d238d4a348a5ccc5b50bcd2dfe5a98b7f044a2e62696c5591a592cf622585288f7313a459e47618c1a1ee43b047818f0211126b3c9370d5d292606e80e3003d291e52386ef149135360eb8d4c8ed71f043b54d6589a234ca6b1c15f0106060a6b0c3f51935357e35a83bf1aa935760af855901d204740d4806f00f2062c2314d198ab20fcc68c4d5b8182007a276c4dd09d935662cb857e9aaf020c268811c9417155c5054d538306058c19e4d45885e3512699c52f0106047c08e809b019e010401e845b1a5714940c147858f2a1e123bbc7cd0eed349601a80c69a43076c6954d1b87920c6264dc5571935327626e81370d0a13ba27ec4df09f91cbe26f872e993718f436e4bd1980e305c16e8bd08fa30fb42ab8d208efb156469047498ab23272298c74b0e921e543e0877d0fa212a429886ce863307fc18c4a0d8ab23492505c3e71a35282617e8344940f12c407f49378baa1efa475c07900de007a406c937101a07140e08a09066223aa502c3bd03120c5c501c34f14031d1c3a8c7c90ea11e2601a80ca8c8319044cf450b8f9a1e24285499f8d421a942bf48938fa61dee3da877a901b24dc40681b7133d203e34e8c9a901b24dc4068515038a28242898a0b1a862832406c9371aa628145058a0d07c21564406880f0382070c475889302be34840d581af1a3e281c0c580e901c6280400f83bb00f2060c19b8d3314060aec61c4a0b8dce282a6aac2bb1949354e49b81c5141135462ac83ed193934a62fe8d289a9f138c2a74d2987c60dc41b982c71a5112ee26484ba9a9b16740fb4d498ab235226a5c51f0a4e35261e98c9c9a8f1f043a447b78f761eda6a2c63b0969350e2ab83e10db615340d54d418d721adc2bf4d3f807a053c00a80ce9a7b138c35b867a9a770a546284d398aae1aec1f686e08a03137c2a885009a6f137c28044fd882e13f269ac4df09f934ce09482c88127155c1fa863d0dbd024604880030125191632086450afd34c62cc8694857f0afc1b84d2f8c6618dc2bf43d98ab20f640b581aa9a5b063406e81a88e9b1d743a64d2b8bf20942694c24b0afd349e15d82e88f031e043e487689a4b0f940b58c9c9a4716cc36c471f8f2a1c7a690c15f1939347e0c681aa83c300cc0f0472f8aa2105c27f470780d61cbc3e287069a3b170c2e085288c9717fc3254d1b8d76346635386da8b0b161435685d09a2f0bcc33a801d0afd33860ec85c319c133e60ec833d064a14a42e18cf89a2b124c0674d13807a033a688c3050d1d1c5e3ca87169a1f027c0634d0d8e321c8a665c5a51995342e2dc8ce28f5f16642f247338e661b343dd87af0c5934262fc809f04ee094a682c5b91a09341e2cf862081a302a42a740cd819a0014068449f8b7e17fc24f821c9a0b017410e4d038b4a1a3a680c1c3119933fe0e188c499fb070443a4cfb81320a3c1214cf980c6086223fc54f014211fc0674cf7800603e2179c1dd05e619d416647658f261d9267accd30e4533ce2cb861d19e315ac2f24cef819e33b624084930a9d33ae49381b9119133a601e814e99cf10cc00f4ce58a5614a2671c5970bc913ee02284fb02a53386031821a8bf701142fd47a18f761e8239dc1930322007a37ec73b0dfa040237dc3db0c95000637d800099bf168c30d41a7834e03e266ec6010a9d1ee63dd87a8891b075c2464429880e12442144591880a16442748414891b0bec0fe447d891a11f42a7473f85f609e238cc7c50e7d1c163828718827b1a2409e86ff8dfe1ee23cbc55f0f4e1f143cb4cdb880e10a266cc0630a5109e60eb803f04f207d266bc05d0431335610a8217001a15ac12a47ab8b4e075c18181f68e031c043d54cd38f8a1cba668c1d7008e16a40fd4ccf8b661792666c4730f4e1832665c4fb0d2d1bf637e87328f3b157c380879c9993075c2d3867503fa001c1664cc78cea1a3a662c407008e16a42124713880e011c2d484268dff1bfc38947398f8a1ce224fc00d04a1126624f85390931330e3868cc18f761d8265fc675059d32f60eb80470b5207e265dc03f018d1c9e3d487bb0e4d323630180ab04a51e6e094867506b20b3a311c6fd0f36157a30fc61f0ac6188a080c1d300a20a3c10140ff81fe00340804c8b99163232647c8a511661a1c45e4c8b991e19546454c8d991e323265bc6ad196d32e602785af0405323e32c8657191d32de32c86c3161532d6055854e8bd702942fc82548bd317ac2b085e8979707440e781d3179532ce300825099630dd42fec6bf0d7a15fa231c18d003d1176231851108b917ee20384fb0b4a10a22ebc5fd0bf6153a2eac7c90f01156e2eb855b0ba932be23284768da7155c29486d30a9d1c0e381877c995b15542178469097e12da655c6bb0db932a619d89a8994f17fc12a4ca5830e0e041a7436f86be02a4129436d86de15341b64ca38bde182a650c2ad0439327e2cc85e2993b063c0d54c9b85760c5a64cc5230a26021c22f4c97905620a42bf4c958306020419e40a1813a02842a74c93839e0782648c03d0191) (ReplayFast.packedGroup 6 0x56419d877191fa1bbc47f476b843a08f2222c40f085a1dcc65787710ed61ab42224769885a1e0422287690ede06646574de9831e06b26efc5150a4a117a6e4c1c112b52f1e21b80e7096d05d60dc892682b3377c6f48e0d178e372419a832f0d221a1409a8bc902b2071c0ba4bc98dde25aa0bac69d0dde05d437a89951302220c2688bc89c1b377c19d8bc71c171bbc46a4e098376218a6f4cde90dde377a6f4cbc71321377e6ef8bc7131d377e5e38ddf133105960c581650355377e19d8de91b920cd43438dde9c0f1b9448f4e0585762762701c4d1023d38061ea84029943062c6504de1877a056c3df81890e961c7c0d14c9d82ca35225e3c1b703820cec6f08de91b9223945e3840107a624241c08bb4978f0cec5e3891d035a06bc372854d0a4e1b6c48f4bc7866a0cec6e4832f120a37a464e891301d223e4348891d0d0e2f1c37283bb123e37e44844c9d838621ba174c685193a04dc1c082bb05d137fe1348bba9bef241c15d890a9bc30cec6f08df69bfb174c0358dfb8e161e8a66ac4d119a937e635d8d4b0db537de0e08df58dde24526f9c4b109ad37c601a80c889531194254491b8dce1bd448d4def8dce23a26f6c1e9133d37ae2a486dc9bd337a44c7813511a537a60988137122532e60b48cb89bcf0f4c1cb84029bcb03a40d64de385760ef450187be9bc304dc3428dc9066a377e3488bbc9bbb0f4c2014ddb87ba03a40d74dd98a2614546a14d678a7a14ec1f08d7f185b0f8436d4ad38c7a198a3e1cd6709dd1efe0ad83bd101d1e1627782e98f0a0ba23decb9104b630a238ac3bb048230b234dc69d0d362afa382c6ef0dce2b4a2eac5d50e0a30741328b808e0b096412d8b868bab2f645bb825f17a5142e12c825d189d13c66298b9104be30a2220c043087b169c0fe417589ba10f43bf87870baa142c38287bf02ea1104357443f808a336a21ec4dd09e210fc0ba87150e0a142c3e1843c887f10fc221850b0f7a1aba229c453088e14a26ebc5b70b6a14a26eac9b1037223c26e9c6e9152d373e2d1827d03f937366e78dcc89db103c2764dd18d0a229a6e7c1c7037623926e6c86f037222326e5c00504a1372619d833502a1371e13b8d209b8b091c2bf47858f0a1d0a693c3831a4d280628a81aa862f0aec1df869f1abe280418b41558c7a1b7a0a8c155000e05426e1c4cf02313706002808a9b7f03dc25e4dbd8bfe0a841284cdf8bf2337a6ddc09f04a136e626084b894af1b9452b4db787aa36d631e8caa887b10f43574db38c7612d26d8c3df0c8e1b7a6d7cd410db1369e37a8da69b5b00fc0fe4dab8d760dc26d4c3db1a821b6a6d3c6f114a91d9e3b3872c9b4b16842124da3831a03c40d44da1887214a23b9ccaf0ee613aa64fc599193e367e2b6868e88db11b424e4d9d8ce61a3a6cdc09b018d366635d86e09b2f10bc25a407380e605840c1478b88ca1e2a6cac5131b27149c0c14d91899e19aa24dc54b09351eee21687ba9b1f039c00f4d8d836203ce07780f3003d090e02e8242858f0b1c33d4d8b8b52336a6c4c42f09ad361e29184bc9b0b0fcc0d54d8382b205d26c0c041084935fe29381aa9afb1a9c1f986e09af70fb46ba4d79811635de007814e9aeb1aec36d471d8ef61c726a2c03d018d346e0c781b09a2f00540a74d15933e1b622ebc5d7096611c2686c46d092d33ee2cf861a99ab02142f0811f023a1174020816d8136033a0b3c16d02cd1e0e02080ce894b224c25247738ee61e0a3c0c40f0f0213b265cc165003d1a5e2d284248d231a5c2b286909943059409647cd9a1a07523e4c6a70db51f1e2cd84248e1f027c067400180021c3a3e2c5ff04a51f0602385a903f91eee23284a48f6b11e42a744238b36108a3d9c037007613fa3d8c0590a51059e0b3801e8f5b1a7c68d47a583ba345a3cdc4c51a8912ee2aa84ba83c316540f0479983b633523cac1d119f51d7613f8d14893f076c24f42f585ea1e6a15ec2251971090e0ec8ca083ab075415e420383a2080a0e9c1d3048510462028410882710142094415880a1052278c4dd09e107960e781e489df137427744eb89ba13aa0f1c1cf03c51d5e3ae87568e8b1d743a2478f8f2a1e3a384c7bb0e11157e3e3855e8ebf1f1c3af47258f8e1c923b9c7b50ee51d063e087408f1b1f243c6476f8f921dba3c5c7cd0f151d3e3e6874e8eb71d6c3d947938eb61e923b3c75b0ecd1c863c987208e171e4c38547118f621c42000c7c500011e463e287ac8abf1e642af45358f2214d23c7c78f0a691e2e3c585348f1b1e3429a42058b5e074410244fd8a56154427e4d6382be06aa691c5571a45347e2978d629a0b156468f45918062164266bc1d91a0933260ec8cd68bd7076c2f54cbf83ba32fa17cc2f9199132ce0ed8cb29957155c6554ca783b6329a0fec1d703f907ee0eb81fa8847101c2114427880e109a33dc4e30cf50dbe0ed836e825b139409641f783ae07da0fcc1d703f107d60eb81f48437076410d421d83b20872126c1db049908660ec8218842f076410b421583b20852282c4df0a0913fe26f84fe8a07137c2814471881611c2212c407084912de2aa84b68873102421c425583b60952127c1db049d094e0ed825284a3076c12844b98aaa12e225ac555096912f62aa84bc8dc3155c37046d98aae1b6236ec5570db90b3e0ee82ce85a3)) (q (ReplayFast.packedGroup 6 0x70c4614e09836e06e470443b386720eca772c557146f269451b4ee396162a863728b0c87670ed455088cd07653b8604f8dc69dbf150429f81dd03b60dd276ec6050afd0af60e882bc841308240324edb80ae022276cc5210a1e060a76bc56b04a13b5608a80c69da7076c1298575003d3b4600480ce9cd700fc7354ecf813e0932766c59d007e07e21dac3fd07693b2e1908ec98b72085a763cb15164a09945974ec58b3a08e401c81f8958b08cc5624ebf8e561c2c0344eb98e161caa590c56b0c392a9614e84028057298c19b8ea1164200ac5524ea19d7e15640db8b3f8382239a595c5bf04352c860158b2f060a298c19b85591642066c3f486ef1d7d2aae22b808c954315640db83c494c7155c1da8eb90dde1b94577497b92ee1b9c4bd47cd8f9a06dc466c1b9119927965928b13044e2cda4e5c5b9043525b602b805305690ed63798eb880570e6c1cc802b07fe0ea42ab832d0f9a0ed475047cd8ab224ac1e2c1c111bd0ed61e281b712d90ea62ab855907521f3453183b513c91f361d485570ab2272c55583c5154100ae1cd8b3100562c5413f8b391d8a2cfa015cb3f05f60e642ac855707360fe4187825705a60bf41768b2516422cac01585930f992cfe17f8b3e9d8b1b0c75c4ac58b72275602b821a8f9b19bc09187cd03c90f362ac83ab158a0f341e189d4958b155c2ac89e507822b12761c9e3036e25e2760c1b911a13afe2ac8ebd91aa3aee0dc89329d4b07044874a6f9d4a29ba75cc5571d6a1bdc75bc6eb16213ad62ab8af10dce2bb2533c5bf042d26f63738a78936b2aec3738abe916315ac30c43ad80ba08521d5c3ab07590ee65938b1304422c921d7c6e511610eb62ab8559075a299c1dc89b4875b155c2ac83ad075e26f215fc5410a7e0afa759c05704312d3e02b821496971bbc3f44b498b720862363c6c716961b0c5a446c78d8e1b145a74aa5954a2cba758cb25166e088c5934aa58d8a2cfa4d2c6e50dce28ca4d0c9a513412776083804d00d126962aa855901b203544d249d38dca28d24e4ccf51d510ece2ac892b03820ce446f43b1839621ca1d4c55907520ee41d983af13910ea62ab855907522a941d689d28753155c2ac83a907622772757c1b71345298e1e583bf13a926de2ab855914c626dc1e28a6e9d4706dc4f043b7809e3a8a1dac3bd15890eae2ab8559076e0ed41d589dc9d3f0a8474f4ead80a6040a755c5ad0ba50fee19083fa9d53014414d8ea29d4f115c26a4ea58dca29b2751c5b104053a860db897a9d3f15542ab85ff0b7e193a507c0a5194d26862aa85591342035c5074e9d8ba63a6e3c98736998706dc4d548c783822362462c1b7118914262df8cc8862b06e44634313862a142418940b7814a0a7c128402d805a104466180b69d3300946494e9780c6017425b4e958e4e1832749c2a704a137961ee8de4864f149c36c86db0b7e0aac193821c9d2319d41664e3d806a043c71e4e8f929607044794e8d8be61862745c4510b3600ec2134e89824e028c00f4e8785362ffa718c05d1c611abe34e85cf0d5d3a1629680790292060a741cb8717b209a46274e81849e095404f82889cbb00ec2cd8451084939662fc85a304e218725fbc26f007e033a474c935038223a250bc1c111c51fa672c8931038223923ecc7d903861fa24bec1db03b207745fb8c1a927725f42e5893a8b9324f42e4893a942b285c2e48a1496bb3974113822316b9397672e8b589cff2f9c1328b9099ef33dc0644e7d989a2f8412c8c249cf717fc6dd4e79989a2e341328be09cef18ec26a866a9ceb00dc0474e7384462f62738c65b19c539be0088013133d39b65ed8c5504ce311a735c5a303f139a615082169153070c4544e678b4e07da732c1590681398e3b883409cc328ec15d8a429cbf17fc1274e5d844a2f3272dc95b12de0aec4b44e59836e06e44694e0597aa2e0c15d81b712b530be4e28e05139d2f560db8968970706dc4b74b7997062de412e825b17252de65f6826316f12e0e6178bd504d22e0a72bcc1b188209745eb4e55802a054a5fbcc39051a2fda729c0a11c2e031a728c1b712a5393e69a81529c97392c5c24e4d836e26c2725c25b17ad39266ed80eb0c99391e34287c29c8b168c0fb48fd807a054a121c5bf048516d62da86aa9193070c4644771866a0cec47e87709c87271437789c69b932a6c3728a9c91fb23f419a8dc89c831b7436f86a51a8138fe1f08a4881e303d4078801e9c7b026c0644e3b8cd612c43314e3980861412500c53d1402140a71bc043008e13fa71ac569001215ec0a7868f1a6d38ce2b1864c9c63087435285bf0dc138be3238caa9c5b19d4715c59f0d1d389669a8e251a6d38a616586790cee1b6a713c68f0b4a13fa712c045029d388e12282829c4313442f084609c3f18f436f86dd0a261a9429d84ff1a6e16946a04e1d9a3a087226cc4d909ae1cbe295872e9c3709442ff85f90ccd38661f084029c2f00f402084fe894b18ac2168465094a1b3a524c165149138565af81731761384e2cb823c94932924231c165035e06b40b484629c1f267c36f40df81be039400f407180f601c400f4dcf807e373a3b9c09b01f905663b9833502b2383c6e44e119a82190636d86410db9383e3b9815911fb0cd437788fc9c1b131431d866891fb07044ae47818d760f5436d4773866a) (q (ReplayFast.packedGroup 6 0x2400d814e9f2f02840674b6396c61b6a7cac5a119b53e4e012858f03c53e46151810f05013e3e3ad87368d2f13fc34b8d369f1b010c0fa4f8b848a0ac27c4c52f029201221b6c1dd03b60db27b0c4cd1ec13e1e19c8a249f0b03b431f84ba9f07185c1444f8180ba086a7bfcd73003d0c660ad83c706313df62d0859f1a693dee17e82ff1a6d3de6040811e86df17e41b74f7780a6046a7bac07b022d3dce029801e9ee3034c6ab4f6f89a2116a7b6c4cf023d3dae4c88981081e261a7b4c06f1dda046a345c4cf0931107e20f85048cf71a2c33d4f67899e046a7b2c00f03293d8e02e80f8809310743d98e171c6e01227b0c0c3023d3d7e235824b0c093d7604d811e9a0713fc6818d369eb713443354f59848a0a126b8c23d022e0a1414f821c8d531aa46b843e78d4e0f9c6cc442f885e131c2304f4b8c0611c252dc6830d02296a6dac3eb1b692a567a58a951531339e2048ce69eaf1a9c1f881549eab1a9c36c478d8f1a1c6a2f1c5970bc51c1e15e804f0e0d1c7622985e68953036c0d1871d09513c0631d8f009ea715a42bd868e9ea3158c30a825505093d3e30a85a70509367e2b08d9e9e9b159c2bc868e9e972a543428b029e93087421a85bf09793d1e68e821a916315844584f458ade15e4355893a9e87014c07c4e038106380a6c5c0471b153d062fc82549e7f197436c4cf18ac633c279ec3011e77010c0fd4f3988ae17a279bc2a30bd53cd60218f069e67026c07c4f318a1e34d2797cdd719c53cb6338868f0ac21aaa795c215042e018468e4f2981560952219c43316753c9e2fc82529e4b075c0ed82809e47079c14445cb8ca2172c50a47c7889a1f1a790c12905e20b3278fc12906e13c762d181fa9e3716646cf85e480ef10cc03b845e9e33158c2b9868e9e2f3c2c7154f1580a602223e4c3db0f913c4e35386de9e23143c2a74f0f840e0ac2786c59f0b421412785c5650ae61862784c5f9049d3c1e2d181fc9b1f039c08e40e181c2363a782ccd108b93c0e2d381fa9e03132425c446f8c7611ba77fc63f01da12e268ac24505651e6e05282b888df1e6c706854908de177468a4efd87aa32aa77dc6110afd39de73b86629b13117c6c4845c885310a422e4ef980ae023277bcd8511293bd62d3868e996b155c35d8cb506e52a56340868315290d4612083508c531ecc0c144a98c5212a2779c003000a03e2778c5db0bbe3502777cbe30a16309a543ceef0d061a045434eef95161a14572493b8812138429445c99276173c2e44eed817602fc00f4d738a5a050c6b943b1837a0ec2775c43709a53ba65f38c6704ba30a2772cb9109d22dca62bcc5704c6308276fc5630ad6179a096c15d02593a9e0b080648413039421982089d27312462984e9176934ae2888d2a966b10cc0324b1981062cd458c446188c2116c2cd8cda9d1b014c01a808c810f14bc0c1808706791fbe26e878c8fdb1fbc3f6801e9127224c2544e7182c201d40c14e6987d21d226fcc6a70d420b326f1c16b07de06ba4dbc1891bc5029e29c80a6879b0f344db4dc787da37e21e6c28b079936162d98e709a9316fc734432780c20c9a5fbc09f17ed34960b58d848f37155c3cd41e1839e078224fc2a1093d0bd60ee82f499cb057c6a44441861611025b1c6a50d42350469786dc9677137c67245d78a9e029e05385d69673063c0d44b37966e1bcc377884a966f214437b885c966b15bc2b385e7143e1792593c4070af2159c29684ff1a6a052c3474a1f89a2287a58cc407081214bc22f47d5836e06ec3ea4b138cc204545ae8e7c86cb0d942a74a219d020a0a3e6c6a70f99287e2038409134b020c297845a91bf132446f485390a61bdc375885e90a7212c373885291bf102c2048db2912b2d745b18be104423002405c1b7101520ce0db87f4900315fc392c6f50e491f360b185288e4b1bc442e46c7836e2012313c3d1080514ce74686190bea1b621a6c3eb1ae90d2e1a685330695162605285ff1d2514865948b3b052a2c621fccb2f164a096459443cb813e371c1e88d08876b155c4d28ee50dde28d21d9c56b0c350ea600680c68587342415b42bf965e2c941338b38805700ac1da8a470d8e3b1c1d982d30aaa155c5978b2504b2099c5948b39013e371c14582bf053a0a8c1528b2716322cec2d8805105862c4c1dc8025144e287c10186270e62288459a87250cc2078c2c48b36858700ac1da8a470d8e3b1c5928b2f04b22ca404f82671672371c15f82a316320ecc2aa85590586268c50f80d7112a045459a42c380560ed452386c71d8e2c9459782591652027c1338b391b8e0afc14e85551d622cd424581151d4d0afe01583b5148e1b1c7638b25165e0964594809f057e0ea476f85410a7e0dc459882c307960fe43e685210a1e23ac178818287f300ac1da8a470d8e0afc1d4853f0a820dc47638b25165e0964594809f07f110a602085a108510fe61da802b148e1b1c1fc8ec70a42143c1788d2503050afe01583b5148e1b1c7638b2f164a09641338b291672027c6e38d0907c60afa1fcc55907f2222c0e388de87f306e40dd886a8753155c2ac83f907522cc21e5c5570ab2214c40083cb10653ad631c86350afd1b1e1d9802b076a0c0c77481f90b461b1c75a4ee986020ed401c85210a1e060c3e64ee7800600140814827904a209c2bf486590ca) (ReplayFast.packedGroup 6 0x269a2b8c93f0dea24f220dc1fb01063d8470182891f6a17e430c440d8346020c7b0852f0ad215c4004801b0676336c19b840d02a6060a206c0830a5e14946ef8f6f0bc9068e2068d5709a2020c0d1833b1ae6106c2e58817036e1fb240bc6ef0fed1fb637788068b97200c0db87f288370cc419b857b0aee07642b8856903ba33940af8ddb083620d464b883f1026208415d81ff1811106e0af8ddb066e172c6728331066e15ec2bb81d90ae215a420d868f0fda1dd43778817104e1fdc408c1ff0702303a3f6c009002e00443f6883110720e043418c888837339419884010eea1bbc20d88388eeb1bbc421441b8af615dc2b8856905761bbc4be8826881b068c0eb81d90ae215a4041833b0bca225440986f51021068e0d1833b16310f0675c81e08347020c6b983c11dda2594198833b017e02ec67380af1ec2068c206841a8e9b0e5c700440d836e103406f8d571149103650a8bc9010614bc45284d108b610343778955131a25046578fc30e9a1dd250ac6ef130d106e0d180831ae60f04776852f017e02ec673816106760cc426f841b142a25342688d5700ba1bbc4e889bb135607fc5ff4965898e363a20dcddb01be355c4a641a38a5e020c6b983c11dda0f340a580bf0176339c0b0833b12ca3d840d18ddb01be355c4d681b7078f264c378899883470cc419d84df010614bc50a841b03463cac10b85b913ca0c620d1c161015e020c2978b3501a60444073845b081a0c645ea83b91f56068c7284319836e24fa0d1c15b078e0c643a3874b0ede1c7c0d18185131632bc4c24a158ab2038c7958ea688370584198833b09be020c2978ca9139e26e40ff841b09533cac10b85b913c9106e59a811117fd0f060418d731ec214bc7018117066e0cec25480df08360de41cb84011492258c1e089ad93f61bc44fa43c186620cdc70183c1156e1bc455d43c18106047c263811701a6380c7b0815b0781258e4b1894c92cf1bbc4d5441b9f6a02946738965051217e430c841b1162338c22f496599a207ec2ce845e92c706dc452c6ef0dea265238dc0a504a912a6041852f083a3a140a485031e36377a1e0c4a914c22a8c1e088a4895312a45328a79077a1c6a254c3c712c62bf44cc8af71616061425449638e362e0a4b0c6f115951c6e35981891e761c6c3a88e05069d253637788a78dea27da452c1b712ca25344b1896712c20624254482f8dce26b2416c3b91e5e2252415c3ed031e35d465585270b1206c2414cf1d050e07d2215c5cb02be20ac1f081ab1536153429e8ce5105210ac4ad8691071220b44178b630dba34641218a7f07761dc450c81ff181a305c1d186c30c2a3052417ca9b0de22a5a416c15f12b629746ed81c311491eb601c86298b3a07ea2e5c5cb0dde1eb42558ce50806057c0d5854d1a0a05946a186a10dba326c417882d074634bc31480e311d63bb45248d951127010c7a847d38746100a3d6c6ef0ef71bd454c462992ba070c45345cb87c212aa298c0a50499141e27284df02a512ae37386ef153d12962e58a150b9e2a32215c8291056057c25284ab114a29241d383e1153a10ac6e944ab8386256a252c52d029218a2215c42b066229fa215cce515061ad40af8ddb14ba20a4415869f094a3f44069842a894b133c2528a9088571a7c414882b11262a442678fd101d62a4c31586cf0a621f4c3bd84ab0856141c2168a8f0a5e020c71087ad1431224e414882b094a3f440758a930c56224c3674fd182be34b40d4811d031623aa252c4c909a22a4c2528a8e9e7706240ad83bd03450c2e1858f3a8823161c15e84110ebe1cc27e5cfcb05123cdc1404fcb80863c740fd82870ac602941518254935f001407e426584ca3f2a3cdc24f0f36094a024c52b009125164a289ae8c0318041294fcf8a5a389e2a88e270a0103e625a84b9086e03e27e6c00d04313c0e1818f029d07015c115808e84cb3f345c782651d053f361338269170d3f2e5f18b7704d63a0a7e4cd1d1b413f1e1e883e3067d04e6300824e8003000409c4fc5824e053a34ac4df09c61a527e1c69d0631398e731833e9f83282c35382550c021b627dfc52503513ef62cb85e69f5318fc7d44fbb82be06ba7dcc6bb0db13ebe2cc8d9f0bcd104e4ac81b7137d04d61908fae80db01b409a84129f6f110c2084faf855208a410a4eb785920b2c007856d0439180e3018250928b06dc4a24e8d9f5e1bcc75b4e659cca0cfa104c0850411029e2a580a699370f7c64d42c583220b12163c6a3058d39c60878e8c879b14bc73843ab87560f32794c6031e51394e26f8e529c6b006c71a4da98d4e36a26c3cd870dbd181623586049d6f3adc5764d9987d636627dac2871e3a0a0220fc43d083e07f27d9c4e509c60b32573caed0de22b9a7d8caef0dd22b9a7d7caef0dca2bb2588c8b70de222f248fc91f0dd2245a550cb110de22a82588cb0b0dd22c4257fcaff0dca2bf27d2c4c3023134a61f18fa51a5118762d181e70c393eb62ee85d90afd297e3428a5e9b7318ec6dc4fab8d3210ca162c2c502593ea607684c308d212e23b1c7110ec5084610882b29b7311a46dc4421884213fa7d3c48b090212d27d2c2110571365e3af879e897f11a425f8d969a9f15fc2fe8d4e9f471a9c1ed86de9b6711a42608db29f4313246d94f9f836e1fc27cecd3d1a5d3e6e1c28a469f33)))) (q (q (ReplayFast.packedGroup 6 0x1f32530c1dd03b60dda52fca5d13891f363e689c694bb29744fd868713e12976341868513e52706085810916a11f3634089c08f63155c3e6416182c21ec2016c475005928be1318bd2876715841d948b3991e28bc4594a5b950e2bb45718687151128d60ec81db056928ce5aa810d16dd28c652d8a5f14e528be3408dd0945b282c09c8e5f0db1142e5ec850b183928ae2ab83db0d4e14a42a286da945301bc04181791b412876795832319f122d61ee8402916722cc37788b486a3061c1c2835094371acc1c48187069d272668c89ad8a9a34924d3c6130afd1a5e3d9869692cb09441e8825292c70dec7cd494d8cb2161237ec6fd0f29230678685051a6e12442958d8090870a7c2dc8cc88a87138427185430a8a3b7218bc515064611420d1c3170dea068a354c1630a5e1aa240bc4591679126630b849888a3338410d80610a51079639381e48763114436042e385c61bcc3778a6a85c729e437b8a6c83c727240f142e185c206f40db81bb10f90b8617081c50386222a170c3b112550b6600680050119066e16c819903362e1a16ccb73033a2ed216ac2d905c2205c17182d5178120b643c81bb124d209e0cc819b16f50b6616c882717e20b7c5f4482785ae0b945f742d997522eac16c8bac902f0b845df82dd17890b8617382e105b631ba409c6ef0dce24823f6c7ed10231b9c37788c08fdb06ec0e38dee8f87003400280888f1b0c9456245938302116404841d58cde0752017c59305ce00bc0f143c1804e0f0403547638a9a06c237fc0451a651b062cd85e680eb14bc673801f00ea116a2ebc5d711da070449f45d78bae0c6618c89a88baf1b042eb88968d83172c511833702be376c5088ce5143a204c40a833114360eec5198a1905761b0451a83e11c7e059474282c914561a443438c768d830cc450d8ce5143a1b043e787511abe24fa360c15f1bb628446728a1d0776205440986b50d3e1b3c374862b145a28a407584c91fa11a6e02987728bbb044c0c581a88baf070c49f45cb838a24fa20bc0830a5e154420b872f099a3e2422d814319ce02f4686457188020cfa28ec1c3038a21aa09dc12309d219bc09d86ff0d11131e09d87630829111e18d82c8885f16946c0440d8b321a3a1e6c00f002a03f218bcfb10df21bac58641a38dee1b9c57541858006003c0a983cc814f049c0ca40458346056420681a301063d8458c804502ba05847768e03022e047c263852702be058c0698963154226b43c080a70de22c045658ab715f62bd426e81890d663cec232878c814f06dc4cc40458346020c7b0852f03060cdc198812f014e000c0028007017e010c0228e03022e047c2638185062e175c16482af16ba10bc37a86ef152a2c0c55c869d0f8510be348842f159e2aec54d8af70576111c5f68b670442302a223cb8508ea30ea217c6f1152e2c045658ab715ea0aec3438c79172a11d463e43178106029c05f8e031ec20c5c4588ce2862f14bc0418331014e000c0c18045030a02fc7018043112a0abe15786f50dde28ba0c2cce1043616e422f40a786620cdc0d180831ec214bc0538185062e10bc7ca8f1d0c2a117c28b8ce1105a15c2217c317030a3d6c1e3442993261bbc4ca4317830a029c2b18561010614bc0d1818306620cdc58c840d02a6003c272821b085210bc2238f5b062d111e78e8615105a0aba217c0830346103458c852f03060cdc0538563030a054c21485610662003c10d84e50dde1bd42178f1d0c2a20b4517442f8dea1bbc7ad81b713ed10a60938c9d149206a421784011f960444214442f824e005464e8a491bb606a42008fcb04aa04447828282830b0cdc19880830a5e060c05385650ac615847b081a3085e2c64206859d0bba165c0a9800f002a1394093821b08e2061428e8447023a175c23885530a9e172c36045d799ca0e5c71181028b9738fc230451d8a5e060c09384e5066214a42da85530da60594230c43f078f22941e3443f902e0c5e0db89ac855f28b43788a32830b0ee41da40a7866e020c297818303463d8421f81fb014e10c422f85b90bb20abc18b8dd70aae0ee40c2893e862f13940a942af8b720cdc0a984e51bae15642ab83b90fda061637a86e71461029e19b81fb01063d842978183034610fc217812f0662054c007801509ca049c09480a7072e10042a98165055e13447018d5708c2117413f81030a4614742e3866702aa175c35885cb0d3637240c281b713f506160c28ab3160e27c4563815b062d061626e868709de2bfc20d86e50efe06143c58af88b971a44413895b1332396c4c7868718f50abe04183310436179444a85ca814f0cdc0fd80a705062c6420680830a5e060c0d18153024e04a46588f61087e1394198800f043604bc2a98691055e1344308845d0afe171c69e88111063209c4cc86e51335209e37786e713392046408869b8dde1b9c255869b1c8e2c22408cdc9036e106c6ae88110dca0e4455e8ad1057631aa408ca33157629e44088ace883727f437289fa855f179430c845f0bee17d428e854e814f0cdc0418f610a5e060c0d18153002a1394093841b0662003c10d81fb1632103413b882709a2355c230851d0aa6199c20185ff055e029c6a78254904f020c7b0852f0306068c21f85e5112a117408881a90b95205e0db894c8b9715c42e586f50fdb06dc65445cb836e) (q (ReplayFast.packedGroup 6 0x108243fc22318be21fc5c6489b97fe2f7c1118c5890ff09a40ad48678ab2153c28d81aa90c317e4683485d83b6001400c80a508c521560fb81f50ac6001412948538a6209340c681ac908b163c74c484198822f8c16d8bba907b070443f4837906e071c67f483799fa219a419cbcd17ca0a6c5cf482391361b9444c481b92ba1b944af47ef854e283a3f2c9e313be1a044f043c5878a06dc0de88cc878b0f1449581c911850f160e283c48fbb0fd432380f715291dbe1458217103d11de3b781b708ed1eee37786e710c11dbe3fc86ef0fb913b626885e6880f101c005801d029e3d34281447789da11da392c76f1a7113b63ee87250dee13b441e88530ef335ec3b7c5271aa113b63ee86ef0e4a21143ee86e70dde371c430447794aa1f720cbc7bb0ef21dbc232840f09da1fbc0cb84768fbb1c944208833100a1fd40e281c1109633943ee47d5859a0dda392c7250faa21743fa8b370dca217c3f286c68e4b1f54392885710ba1fd459b8347001615d42bc801d081215bc2b380130d1a1b9442f881b036e20140af8dd907c228ac47882d1106e087441183bb06760cdc40a81fb192e07fc5e8481b8fea07043ee47d58faa21523f2c4070af2159c6b38dd91a6a344427f47d58faa1f940e086ef0fc51f563ea87e49017057c6ed47e58dde1fe23eacb370fca1f54373880a8fab2cdc19887d5166e057c6ed85590fca287c7a280130ade0874005856706760cdc0c085e703f62254373881a8fcb0cc452c83e11ace2934593833708561f9437782e9107529660db8a558dde20223ecc2410f611f563ea8b3714aa057c2ac800b0ade159c009833b066e0cc40fd8f45043614bc0c085e70fb1295600c801314a9295e1f08d628fb322543ec4a5587c223c407e8a4c90ab15d42bc857d0ade159c377880110b51f9637788548f6307fc5f944a78a5e1ec224cc4cf01861262216c465085a1eec253829b052a2fca1f9c3f31a3205ac3b147d7855a03f21a4cc510692310a3eac7d50fae070c3f24a4f949e2f6a529c52d09fd1eb611c87ac94a3151429f85288e4f17b42c7860b0e4e3a62527cb8904b6307a318c5f9016d18be0db89fc8abb18bc2ae863094973a3437b86ef15e1291630a8efa9487010c18381f4947f08d478149af82a6000c4d74a3d87c20f744deca3d0dca26f251eca7b0dde29f23cec1d10b621e7251dc6170ccd1f162ac80e91ada37946ed87c50a8e063428a852708a215ac2df8253056d1f160748d6d1bca0ac415c818d0f8928e61fa80e91f7528160af8e68940733d474c443d9c6e10f2193c32719b23f224d9c1610119252e1eb8eb286130c247334949806e35e24a2c09b192123ce39381e08b0f009c2c3489d87b63c4c31b8da8851f2fe45d0828f1839207e0ff88f2903b0aac533480d8642299a37fc17b0bf6117a34cc1650592301a0adc15b14ad0c5626886fe82b70c5452c880d0d32173c37786f516aa2c6451f881d14a6292c40f8a4502b626cc1f0894b11e228e452081ff0776070c44e84d1182523c61f08c9b012615346bf415b8d321bbc5aa881f148a067c4788945036e056a478c31514b220342e786ef14961bd45298b19147e3f0c3a581bb03721c7c44e88f11ee23cea40fcdc7136606dc4a5469d94060c4a34cc9490d32207c34e49b1842e299c2e086de903f2d546e389b08d3b2d544a483a3066e0704478469996aa100c1f08e4c862b1a744a5869d0dde25220adc94b14ae0f7c58c8a3f1b4e28ec64d81551b6a100c358854d0a4e1a641bc81ab103e056c19b831482b71bbc0ad8a431cc2281251dc6ef14a11a7652b8b550d3a0f844d8469d8d3a26c60db881f94ca26c234ec69d1476295c5aa8d671bb228f47bd8402903b2074377881e949b06bc0d685270a9a30b2520c217075a08542b7800308c528f65aa8a571b8e1f4a51dca4d0dde293a479c3bb180d1d4e3a98d4706251a765aa8b19038223c419b869c91e323cc37788f08d3b28fc52b869d036e28ea34ec69d14821bbc51e4a3b89ce1a4452a8a3b13620e443438dc707c20e8c7308e2918dd2cd62b685e6948304dc7234a3f947e1bbc5204b19967a291c1988a570d4e0f6c36d854d16321a9c1ed86db0a9a349419886ef1ba92c664798d2516b9296652c8b19166a291a5aec1b913652cd619d8e8e94b31bbc3798a4706762cd252bca570dde1b9c52c4a5794ae29525aaca47167b1bcc58c4b3591e207044a44b198dee29522adc5970cb6186a035c04d088601ac6fd855a961b0d5417682ca81f303e407f4aff8dee29d23e3c4850f8d11fe020847e898f14a41928f46827713a42c681230276182426344118a5a34d215ec5af0886009c2c68411057a181c74e4afb8aa22ae257ac05502f202222e8c5af0ba100ee01d8da495d73c643104ae98ae61882573c3090d1d1dde184843c827b048c33782df02791d9e3b381e089db1ddc2764ab9808e38e255bcd250a9a35f2551c0e91bc52a7e69185e68eef1dfc3bb87ba953b063c2a74a998c8e2a566f58d86952700340644a9195721bbc55b45dd82be34b42ee88ea8f2b191c36e462b878618ac35a86ce8617169c18545878b0e3eda39cc18f0d760fb41b9410199a61ce4080855d0f2917461018e9b0ba12a362cb8618950f1b9445f4a7f95ce1bbc37a8ae894cb1bbc4d940118022005c07e47cd94ba) (ReplayFast.packedGroup 6 0x34c1c48be90d6e153452d86910d9234941658c6f0dde19f2364c6ef1d4519f654482bb154d034e5f480d302ae1aec3778ac089470f8435b86b90d76153429d8e3f1a4a37946ec8165149a100c0018e651c4a1c6c1d18eed1e9e1a3a1dec6b90a760f7c1de40d382ae019c0ba86ef036e034a1dec63d0692383a0bac1c100cd034e35d854d1212295c4ec406782ae019c35d86ef12dd019e0ba81570d6e1aec2a6867d0d920b2c0338a570da2034c377896881a70e0c2a486b105761bbc498899303120ef41a781bb0eaa220438f8f3b01a63c044c580db12a60f7c31e8c751682128c3c7406782ae019c38a46c980ce055c36487158dde234a368c6f102ad1b2619881748cfb055c377895a82eb2fa40ba8156852b0a54732406782ae2fa403381758dde25da033c06702ea26b403381711cc5019e0ab86ef00cd0f6e11e8340874f34943f4416b837224c2033c0670a9a34940b887e880cf055c35d896f070605ac0b886b70a9a1524358853b12d206e449883e1074e19f46cf868f1dea16942cc859f0356059428a81691a0604bc0a78d271c2e1ecc3a18741093a377c38b87cb130a25fc6c186c9038e019c2eb8609110235c40ad43a782e20d4e2a6853b0356059428a8e24852b0f840b28dd91c4905ae0b88e6502ae1bbc2a681b91a4a24c20abc15702d6235414a854d0372349449943499efa1b4214ac15711fe1aec4b8816b11aa25ac0dc893305761adc16582950fee1fe45f489790d72153429d88c31bb229340d581651bca38fc02d871b0a4e255473283410e2a1b7c6818e251c6e385c3d9815b14a2367c2cc859f1ae10a560ab816b11aa2fa44bc83e11d7505ae0ab86bb12e22fa44bc88ff0d6e15343588a57126605ac1d383db0daa0f7c165896b12aa266415d81891bc21efc4db874706f21d441a98295069105ae5f4815712f2153452b893311fe1aec3588331133225c44b589b706f2100a0abc54d02ae201c52b88ff17d21aec5618381073e201c0b586b70d721ac455b82cb15520aec636888f074e0fd4652875314d9223e4038bf102ad201e47f8be90d6e1aec0db89e313b60e0440383db0596274415d880f880230da404c1c3111d201e47f86bb036e276c4048be913c6201c0ab816b0d7214ec4fd833113a20ba44f9852d1c1e3df437a89f70da3198c2cdc59b0b3234d22dec6150cc5055e0e088ff17d21aec2a6890b121e06dc47383e1123a16f448386d10e8e070c0d5887102ae379440783bb11f51b4635d890b036e239c2a686b10ea2310c6aa45bd836e26b4473416b838216f40b581b1836e239a0b5c6bb0d6e15340b58d25059505ae2de8c3b03821b4436a88ff0d7615340b589071bee24520b5c16b065206c41978508922b16f40e0891d0d76242c47f8c3b0daa1adc29d82e9122a376452681651a061fbc7128a51029e3bd42cf8e1716f23196142815a98870eec47d8de5038621c22dec6d5187615346b183310b7a06dc4e845bd8d761b542a68d630b7a259e0db89da8b7b1aec47f86d5187615346b183310d6e0b2c36885450a76155c15d81b7100e20244fd82e913e614b460381490286070c447833b02ee05ec4b385290b7a33843b789bb01be100c08b82b104e60e8a61dc1c10daa2fa42a6890f036e358c4f14c39877630e2528c53b1c6a101c36886b70d1e350471285bd024a294247fc54d12ba30ec62189c71ac6070447f4c43836e257261dc95d17d22a2c1f08c2b836e271a60bc6f3038a257260ac1c5124d302e1408ba38baa056a3a9cba30ea52fa63798be8981323ac0c14c078a5a340a5f8c54d1ac52fbe5fc829b18a12fb62d18e1297d307145f44ba385360a445d1871b18552fa637b899887172d841128c4c86fb0e2c1be895697cb0fa46c641e58b1e07943064bd586720f1209fc173027d14c614f853097a31b6428e4bc584ea056a270c1db09c613842fc8d5885130a240ad4bc1845220325dfc00d194d2eb61cc8a4697530c8415483ac972b16fc155821c8eb71d6c3164b898a8a146436c42ff85fe1a42525c2fd1495147628e8e8c92e71b9c4b9469585fe1a52579c321056d292e01e850690c700d427084e501363dca286c50d1e2109ae431826b170209845c3426b84d6098c60e4863971e309c12f8c4e8d2b167c34a451d8dce292a1b3c6f315e50d9629186d709690d6e0f0835b1909072e1b383648393072428e81cb10c52e0e7728b8a96f72dec630865918c92dee32a865718bd2dbe0c78daa8faf026c08884b100ba1f5a18bc527062d277601189dc949b0f845264a2d8d4e28b252cc59514b12d9e1388cde901b0aac406455b8be6156a586c31b1619164e11d859296bb00e47414b5584623b2a206c671081928fe01c8a3e86df09d41b74b3d84fa39aa055c0ab1e95180e055860291bf237c23b4b19853e33242b580b6946b28d4694441f8aa2107a53dc193196929960618f82810b02147104307860e010c0a74a59806610524a5c5b90466252c5624a5582be3a145244a2b806a366a163c6bd058d283e5d8825b16e5277e01a809f1da9265611b8f0291a3010c18081f48a130ab4284435b8b1e324a17bc2f706b604ac65f48c3838e230a41ec83d10da070c468483d838e20f24afc99503822462466c955038223ea461c1c1110521a646488c310d1232646488c3838e070443c44218aa2))) (q (ReplayFast.packedGroup 6 0x2acc15d8c3914e61bbc5384ab3956a1bbc5594b0989923bfa3cac3df0f292a4e0018a92960f0cac4c84b059226263a1b8c5490a960dc24c8c0670f911d0e3a18b628e27133c061811f02f6185c26784991a3e1c4c08f811b1d161fbc33247138e260a121a8c3bb06a1244e0e08912931f2644377898e934f183c4d34a658932334453249f3897a11da4f8c1b713e61bbc4f84b03960e1b943738b04960302f46ad49139bea244a564cac90de21bbc5804ac996061bd45824ac795921bbc5634b07960e1bbc5844beb8156072a540c3250d552966055854e8ecf1d9c52c437b86f62a0254ec559059a0b247d9867915392f8e16682d4951700fc314437d83ba075c16a437b86fa25741bd8a8495032a04545838912b12e7608e80350235289e2eb86f7144d12ee31d84b981d6132425c84bb0a963efa513ca230dce289a5c9c939044229a21bac53d06e92e0673f8c5285cb2e9c1728be696f3308c5ef825918951aae33886aa945306045144b6f813e344a5a0c2e718892cd62b28b349643392c60d4807875a2d3c08b42bd900e2c845a08b5116fa2e2c5c688ff05792d065ce82df17252c861318c4105be319a57fc80717612aa659e83351b9d2a2610d8a7b800600340674a6d809e16bc6fe4a6996c209645af497392e625ba52dc071047901ae013806a91b3102c46c4a51845a16e47c04a2f922a0aca25ac409081612d423b49ed82b6142e28589ed17c609845e949ed8a16099c77749b7846e3b32135c26b02b512de204840b08ee132425b45d98c72176433448e3813e238a25bc4b50b1218fc30184b6935f2fdc08b49ad813e25924d4c1c10372248a4c5c6670b6619aa49ccbf904b22fca46cc40911b211da48ac63f08ee3ad2480c0171da123fe5a88b7d044a2e3247bc1190fde199a474c015000e033a471c035019d119e2338cea84f309e40fa88db8072045a447c6e711d206dc44748d9899212da0a9c0090036054a46bc00f0006054a447c1b911ad221e079846290eb2a8c3e280e91ee9203e33184d11dbd201e5b982631775191621e8d3484bb191412e8269145d09765bb825d17011f4e3e98bda8257001c0958cee8ffb375c2f347dd802a001c06347d398aa097460f47cb800a39523dfc5a71b591ece01c81f48f1f09745dd45e58b3a17923c2c05301fe03f40c68d630f851d063c28741110d1e160db81bb10e91dfe16983370ee202423abc5490daa12f20f9ceed03e63d4218cc3190e9f248c0e289a3038223643a78ca88eab1d5c3c34319833e0c640cf874e8ea706f449c474f8dde330c4a047418376070c491446d8aa211b238fc03d1cf61cec34e4707879a26ba358c0eb02351a7635d83768c8b2f8c613825b171d064e1288603049e064c2a74545849e29ec12843db87da2dba1d3c2a700a612c4089834f814a03f2034c17300d1074e2f8829103a5069e2b08b2082af089414880ef80461c1a02dc05b034d034e0698aff14d1034e37a86f914d5024e23b864d1c221922033c15700ce0d3c04980d301de1f740e0874081df0d3c033815701de1c7a1a9c2830a16056a14ace2502a103be077854d01a615141ef8d7f0dbd03be2a280d307be100c35d83a70fde034c07786b7052a11dc32283a307b60a542a280d307be0d3c35b854d0a7606ac1a98dd919723bd42cf8d03007a0a121edc34f0a9a349473243a781a615342a283df035905d635b86b90c8a383a069c093069e034c03381570d621a740ba83a703820f6c377891287b70704343813709de1bc43bf88f715221d3c3a9417582ea0f6c049834f00ce055c3a0c1b70de2238a1edc54507c20d3c35b89ad0a9a14ec0d5816506a614540b48d9f0d1e3bd42cc8d03043a053c3d983da88cf06dc23344a38d061fa2049c34f0a8a1adc2a6853b0e820f8404989ad052a37640d581ad0a4e05a436f863b08ee128c07e867d1a063992049c34f1eae024c73243bd83b2076c15940938a8a1d0404985130fba11dc1a7853b1c6a0ef23a9c3bb1aa91d0e35b86b91a5e383a14ac6b70a8a1d044d6834f0a7615a434782948e830d3c03381570e3f07040db86d18dde239234ec34f074e398a2dec2bb0d3914d60018d7688cf070446d43a782ae1bbc1a7854d074d0d3e38f834e88cb070c446434f80ce034c0ab83890e8215143a182bb0d761adc165880f00ce034c0c386b102ae0e243a085450da21d0c15d86bb0d6e0b2c0db86ef0a9a295c3aa89b907760d3c3ab87531006201432886b918d22d041d1853504ae16f4697863b0b0218544f68c7308ce1194361860d18ee1ea43488ef50b4a33042738beb14b231c22dec5bd1c1d1d56033815701a60e242a2854d14ae1b443a081b70e861bbc35d87531006201435c83df0c7a2b4c70786150fa51d4e40188050576061c35c86b10a763bc44d4869d13720f7c31e81551c1e144c1a489f114ba04dc3c2469d877607fc34e4743836e153452b86ef139d1d060ab80670a8a153452b81b70dde271238fc3310a891c5e0db87fc8da315342a28a5700ce055c0db86d10dde27d2369c6f10dde2a5a364c1c3111115162a2806717d21534364830f067d1b261e28d250382240233ec0051a2d151633e853b0d6e301c0a481430a5a2c9c033815717d21b242a685490a8a14ec0af8d6303521b4c02f81c30dde22b44248d6e8cfb1aec1cf806702ae) (q (ReplayFast.packedGroup 6 0x22b205bcb6b0d862db2044cc830d8631fa019c5b9062e0c9438e402f86a60a24017821f17b2313c0f180b7082a02245fc8e73189a312c01a8af508e6314432a85ed090a078455584571892095c0298091006605ec0f28bb50b2a04fa20ac1e307ff0a241dbc115189502260f18057016e0a2401a8b2d165e00bc10f8353013e076c044808d0a5e12fc23b801f02ba3474759829f053a04fa05bcc4b03c60d4c144809f016d078e5b0835317b200bc1108bf9044e3134034821f165e16e418b8843027f2e8462381af08060ffc09f41e1806a343a0e7c057006a045422a413f834224aa017c02f16c204fc62582570512277c1a9413f98960a240178b61006a313c62886550bda2f641a9809f022a03242c78473090a18344798c48816f00d408a80c8813b3aa467a81e080d30a745aa402f989601a42398289090a2f646278c511892163c0178c4d08862e52017c28900d211ec2448c5108e62f6462785ed0caa114c04e8ba1090a3124202858f004a073c0178bf90b623aa40f1873105a61d7c2af84150cda19fc2738d3118a500be0348c4f18a2195409f8353051201a423d8489165e2cb42398bd9189e31442f6865508a6095c25085b9013a02dc2428c490b1e009404f87dd1a8a2ed4017872b0eca10542c884e718a616641ad83b689430a740e58ece876f39b436e86cd1286056428e402f9f2600bc16982db18a630dc18e8e90816f10244f9409d84ae313c32a85ed165a2cbc1a98289013e044405b8bf9076e32cc767854f039602740c78ef288a7163c74a8844827f133c22940b78a6202dc380818f19b901a609f868d18960d4c144809f17b2313c6288c4d004a163c06681111742013425080690f4512862d68653129a10ec22184a118a51a3609f82570d191c0614f8f628d1b0a245ec8c4f18a231345bd858f0e4e2114361872d18a61e4c329843b088612862178c48827f0a2409f8c4a88a708c449e428984ca0a2209fc353013e114c0278bd918a2009409f84a08b2b0b4c17382db18a630dc2cc8f191b3e0c6c3d244a189422e842aecea90e6a01a638580cd1a2604140348bb4876f16c414582a3076e1ccc736435b83b617f4300413f8f8e095c5ec8c49189e3144012835b0b1e101432a85ed0e521cb43ce87110e0219b430585990d1e1a34169830509ce04fc5da445388a628d46278c510caa24f2229c45302b60afc1a98bf9046216e458c8ba10aba0a747368317080606bc0d083ff134515762dc8a7b0431128608880cc88a728d46528bf904ae19443e3835303b6268414e8bd9004a0d6c39687011892114c2ca85990c15114e14585b918922cbc6278b2d18a2311c0f083170e4e1b3439186c30f22314c2ae84a10bce11dc2298175150126865ec82570ca20d4c4d085810b323a6439687010c15268676483250b720864030809f1f822c6c4d085e709a2208a4d0c9a1165a1c7258dcb1d16361c72305cc4f18a2314c2f686c30c1532961a9884317f128d61188bf88467165c0ed8ee100ae2b1411980351a121cec51a42338466210a4c1c053130532760bd8e74992f015c1198aaa81270aac0494c938b7e17fc25887ef0486282c3274b958b0e365c32947618ec2161a226c44d198909f613e89b6898f0c94294445595ea02342248455098d2aae01a81151555194e3298eaa9307044c046494f8b4236024a3c59d0bcd24b64a7898301b624b23b1c3f50c7a1d8a059c0d9130602cc4a34951977e2e5206bc63b0eae1b6206ac0d501ae2542648c3df0805323e2fc8f2901a3034412a4c8d8aca15cc30d478f974e1e3c5d8446b829e3f1478f437188d632344b28370991328341e24ae984ae0e8a1b9c56515d10276063809f013a0dca21ec52d0f8210f42084c8581863d9a63cceb302312f1e23484c3178e31e25f2c18f17c918b62f8804f0b620a44101c2031f1e18b209dc031027531f67428f7e927703342a88e528ed3347c0a18ce68b9f173c20787688daf0bb465044bd8ab210242058477127603ac25e86d7035d311626f84331dd614a2189c1ff06252dbe3bc83c494bf3da408e48c9820a23223e6c7cd14bd1f165b78d5c8d7f1afc7af41c987fa072228dc3dd0f890c5e28d831696df10246224b058d762c12515c27316dd21860878a2a84eb09d4430413580ba04d24bac98f12e9108629684208f8f01043e34aa38c6e18cc31d84770afd1bfe0bf86fe8f8b2a8c3e24ae78b4e2b9a520c1d914812bae2cf8aea98f70fd40ba40f387ea18f470f80f30ec531e6580811898ef32846044c759c2e38dc1424c0982be34b46044c458ace15e4622414587ea18f4074876281e705340a280f28c83102420589f282eb05d43204c738cc2047a638c477099212d2210c14908412986150864e87d3063c1f48a6117c9107620e850298df23f408b4c6d9d020d4a635c47701bd31a67bc833c988b24542058dbf08ed310e006821c987717847ad407f80fe08f261cc5b31c66333a5f8cba11a7630725f7cbef17411d8e36f86dd0a4e1d8a5b1c3f5056d2c161f68b03831e0dda563c19917692ad623d84890a9d2ace007815d1b41151e2a381a881eb368c07a801e94e318542ef866a80cb038c03249f187da37a24c7c98f160a29c467289f094e73d7408e4a71958e2c1456489f11606057c52b88f107c20cc40c58d43149a1a8416883370856) (ReplayFast.packedGroup 6 0x48c01481c5189e2d841128c4d0266314c361851d166e213c0b08047007e1a2c0844161989e314c2c5859d03a2194439a862903f20bbc12b8c371f3a19bc628860b0b6217b43cb4133838a3c0c1818047007e353453281099892209c5c3405597f20584099817d04d6313c5c38055189a19ac33183a7174228fc62986c30d5a042445e405580520154625417d87de04cc0b08029189e05f46268a3f18a61b0c35681c3117905f6545877f08ae312a099c3ef02c2048e3288091035200a2048c03f03a200a46278b61044a3134766859d15160cdc781825704de3cf416982ef18a630745da8c370d86162c2f78ca3024619bc3d387a90e321edc0ea8689040204cc3f0862280ab2cb459780390b3a115c048808d0bce01546eb817d158d0fbe01481e9838607820d4cb61170e0894626859d1e7a2b1a0b0cbf903ce0584597828906a6027c01a80c915ea39cc5968c4d0b26375c1d88c491896132c04885e702f6166435c8bb503d2314a0b0cbf9165e079c1448353013e00d40648e730e6a2cb46268af50b26375c1708c4b099613044c18aab0bce3b7c04884771672118c0d481610aca3a041f7854d1ac216d20f3c1e717b11cb63968b7102162d4a45dc1f703ea158c6e548b98386164242cc1a90789209e23a871a8eaf209c5d5449b8a7a126a38ec85908a91be637c875681ab1c7406a48a191420c5a126c5c11886093245bc5bf1a9208640068a0b194d228e48c86ef122d228637a8aa084433bf411048778dea2c4242cc6f50de229e2423c6f5114120466078c330522321a37cc6f90de221323abc8590de6211a234c4691d2d0d9e37b83668e5b04240868b568e53085c10a8561000607e238dcad90dde2b6a37eca110dde284a123c799042a085c1238fb90ac239ba375c215042e003476b41398db23ee409c46a3995604e436e45a989aa023402c8756898b29bc37986eb14f90a4e262829318220a3461a44c5986232041488c0c88db2e242ab8f130dbe144c79544359ce2131434d429385320a4c5fa42c9886a1352110c6010db907b64d9809083d700fc5fb80cd0192307412b809b0bde1bf45d0406b928201ac4aa41e989d2263a035c1ff12d500b60358b6080531c6c014802d189e10a432c87291899079e1108b6081b31964626402d80521cb4408802d095a313c39a8029106218ec23b872b07ee079c44e8a6701b1079e2ce85a7189a314c35686c3133103665fc81ff01672f244b4402d80521cb401488310c7618cc40884ad165a313c597873507ee1a8c5c3826b03da03fc5d087ed189a19ac01680b30b5207a40f585a704a2314c23680d9116502ce31d84770c6e18cc4cf8d41113a1e0412a8f291cbe005405481e70592153c7ce80ab8aa21a42016c6330c7603fc5d087ed189a160c04a84d5087602ac2d481e9189202cc01640ab8c7611dc31b8633165a2cbc4cf8d410e8622743c08c2d0156095472f892d0aa600540f384750592312427b8f9c8fdb197c62546a3846e19ac35182290fd91a8e351887704520a3a43bc03f0c7611dc5038d9b07c207a43a1481180521cb401484ad01a2380441847ed8d46044414740d98d5a1b0c53c80d915f90e9e28483a717f208945b047a585b62ed23cecb870f2304245d047658512045411e473583ae076c1a940d186a617fc63640ab81562fac068473393e20f12396c63d106107b661d85ff11be08dc11a815906760cd433584cf198a07b41ea87ef022d07b603381d70e861b6c2d381e903da144c281846b049d1c6e41884ad0e3600a2395c93f0dde250235cc5510b3512b625686f70d711ca62ce8237199d1c9e50587ee8e470f7c22a471d8df229fa38dcc910e230d4c2ff8e0118d910ce2ce8cce80ef17fc153834f0e02193c0b480770ab216ec2198d8a8e030a9c50346a384de39ea1d7c3af115d1a360ac8335083d07860f0813e8ca728b424f43278c7611dc31b86330aae2a8c4cf8d4109c60c9a07fc47703ae16246f680ff1af61fba2cacaf70dca2be2194c3290d462452250c5b3128d12760e58402889b1fb46e644278bfe16fc530413d80723b6a014c029189e314432a842881ab29fc37b86f3161500be00c8c71019100a601786630b3a199c6288c4f03ae113426084cb099e11dc11b84a10bce16e45fc883100521d0c1ef83e101fe2e8414d80d480532e1c017859d046e3cf45da8029189e1654329853b0a92019c24e830305de011c2138c53186e139c2c5813c81ab249406a8876889b198c3338c4f005e1a342268c4909422e1c23a8a15130912863e384a118911ae637989988d1b00bc11b86628943167479e8bb50062163401f8a8b1e060bbc62984a1186d078e0f18a250dde288a101c5b1040519fe01f804709390fde4aa86ef12a5083635d86b91a82383c106820b07ed19b645086ef1145194e54f851c8c1b1b9c4ff43f187e23c4a288c5110a26172e2e28dae8b5b0294380459592f61bcc375899c89e72b6c3728adc895b25dc377897880b7155405284af054612b402d84f30a5109ae143826a8b23204454388bc895b155415184ad03961c6a2afce07123914c6373899688ab115453b444595da2b9456b8ae1088a2b6a250c4e9027b1b0c09e44558dde29d220ac8b70dce22ea18bcee30dde1b9c58741e591721bbc45b41e38dee172a0f0c6f30dee22f209fc8af0dde))))) (q (q (q (ReplayFast.packedGroup 6 0x199c64b88430123041c0f04033908619042dc81d91a821d0c7aa829d1d9100be01186630cce16e41a9822d0b3a13b4331802306a608b401f859d0066024420484771b6600ba048c5b903b235042da8f551526272a019c66300460d4c116803f0c5200ac0ec85b90b3a150c333809100662942048c6630046199c64b8029038a041c1d740778e4e090a038c8b70c95016e2df8fcd1b79015601c8057027a1aa40464049894e0f12013c0030751008e5fc80490512015411a8023009201c4014805500b6036419d80c701b20414144821f0cd6133c048402380920a2402a810b004601c42c580548047016c024828904d601c402a866b0cc617fc03b84c100461c0415387ef069e0cd41e680ff19ca14d419787710c9e15b46cf82cd176a314c16f8c36804701241448055046a016c03b8473009201c40148055043e0cd43b8872d05122d846268b87004e2e842d780230f82025412b80b90e1a1e84384858513ba314c0988ccb176901de024826b00b6198c2ff866b051201c402a80c51c760a9c26a80ff02b214ac03b40c580b601241448055046a087c3968091989e2d846268b87004e160c0118cc5087629b202dc161009301c402d80490406024406c8055067620f408780c3018a100a048c0910091080e0248055046a01241a9809f076e37c2024c07100b6012406c8055067600a4063c1c111450126024805b00e201546258111080608dc1378109018e030c06240c7880608dc3b88335065e0414014821f018e095c101426f86a616cc15287110c95080e6278bd916c2013c0e08024818f0d4c04f88e91a2625942b982cd0b1d031645080a707aa0f7c767828e8093016c0388055009203642c5404980aa08dc02440a78e462282024c05b00e201541a9815906760cd426f80c7009215440628c4b0f8e11ec05388a10aae019c388854f0c8e3f1426c420197b21d9c62440a788f6154426f8353013e22842ab80670db21b7477e854f0a260f8405384fe83d7019c36c404986a6027c0648041007a312c26d84d7009214ac29d85031142103436c87950e21031e04f80cd018e35142a880410092327c282405b80aa016c0f58115047619aa0f5c07100aa016c048866b03d608d402a41eb806a0d4c04f815906760cbc19a87711be21544265848501162524007850505e6163a048c23b00a9016e038805500b611cc048866b047a133c242815906760cd4100825704de19440f58b60840300fc3ee814f083d024602a82370121072e04f826f1975024602a85df0bb6016c038873506a6027c0ac833b066a1dc426f85510122030c06084cf02b612dc3338e1b057e0d6c2ff8915054a094c23581cb08fe0da42c741cb8aa21254282867506e102460ac8551066a0d4c10f81cb018a02445b041cb813e031c6a280410a0a3c64080c9650805016e3288055043e016c11e8101020a30ec1ff410197ee00fc06680c904ae026c080405b80aa08dc02d417d9de21b6202dc055043e0d4c04f805b1896197c2ae80bf02f9016e02a80710ee20cd40ac8353013e17842ef8651043e0324003803d1896197c26a81cb00b60b541b1844680b7137c6ce8f19081a1b642c8805b020d072e6278b6118a2311c0278200821708dc06c40a98a9e072c0548ca6820f042c5b0407181aa01c41448055046a01540838c3b020a01c41448651043e080c33584cf07ff3314013410780e20a2402a823500e2080c02a83ff0cd6130413586630bfe0a245b08b8703c2041c5d082a701fe1472279c1c110d50ffe02a807104060a245c38b610046313462785830ca200a40e2821f07fe10ec53680b10e350ffe3288029038a39dc66284f30162009a1f7c3ff16c1080e038816180aa08dc14440718ca2015410f83ef020a30ec03880c302c23314101866b022a009a101c055046e05861f7805502c20fbc10185d18222312a101c3ef00e2015405f80bb0406020408a86670b261474145873301a1080e10f87ed02fb2f641018b6080e30fbc038817d0cd6133c0888bf70ba105f64db807082c31d94335407187de0d4c25b809f0e6a01540be88e902c201c42aec66702220d4c04f821f16c215745d0416182c239ea2aec04f019e00842ae8c5082fb133c0be866683d7313c60e8c4d1892160c2f787608203313c5d08c1d189a07ac2c181010bde33320f5cc4f03d616bc62645d1851e164c33145b58db218144cf45938a3a18f4171458f986e1e945ec410b82162e822c5c33b10790a6e14d85d0804b009475f884488a7164c57a8dd6886732440f140d981b2313a1ffc10d170d015602a81e305a6100c1d3c3e10631009e6278b61189a31242c18443004e29b2169ca370dde274a084c109189d0a6644b86ef1131080e627858f18a2199c2678111019e2e8412b8a031d5108062f686cd0532080a048cc4f17b20a241a9809f0ca20324063847304ae114c2f687ed18a101565fc809100aa08046278c4d1ce628fc65b8c528403024402a81d59e72312a091c257018d02465fc805503ce0e2c2ce8f3d00522ed404881228267048c5da4091989e0354219809102131954628405597f20154099810883a3223c3f441a9825a23aa099c029026631343358f5b1ce604545c38199176a0c0464e817b0a6904ce1ff859d1e7a2ed41db813282fb386c0b0c63d0a3904ce014812383322e1a084c1e700aa) (q (ReplayFast.packedGroup 6 0x34c01140d78162008c55480588163194402c851d0d9602c410f80d70216075433481130329075610f86cb0ca208e40cac22b17f1042e28e802300b2168c0eb8b3702120b8c63d82e08173168c0eb86170c22267c04586d9095e350421884d48163042c01180590a3a168c59b81d701ae02c40ca8611133e1b6403381ef1a822e242ab80e501be02e408986690bb2023c0ae81811bad02e61f880b100462cdc2d181d70172022c79e8d2b068502e605c8022832b016401180b103c62cf42d1815b03f200e425681c5017219a45bf84cf016a1c6a05ccb3d18e502c601181e3167a078405c8617095a071438d80b1170d02e62d181f900722fe4069838a80b3016460580230172030c10140b9832a02e40ea8c0b00b209343b883350676100c1f082271f463bf401182930222043c04d823d17da2a342998f0b1e2e17dc16582d506ca14d40814289851e1c720cac0b903aa302c02c824d066a100c1f08efd1712155c0118c7105120a94267860f090202f4249866902fa019c2a7801b03290a9601180b91816016414481d518e209343b8833506763e8c149828102221844334817d1ea63e641be4293851e02e40ea824d044e293419d8b4b11990a265f68597022a19a2126cc0b00b2079c088824d102226f2140cc0b0c4215cc78c826f9a7e23a45f1424d83aa01640f380e901720cec0e841e7851e0ad44de41d583aa035209cc6690046079c638861102fa12b40e280f990921bbc42640d7851e0ad4171405980b204e4605802301ae089c126848109161c74147829301360f8407c424d8272035c113805918161c74147829301360f8467b4221908e227a06bc0d500b3008c60582210272075401180b918160934137833b1c7a19a401a8641019a184430a80590892022c00b8df08117267c2e5405989aa022c54a80591cde035a137c24d047602e2126c139004602e432886cb043e08f43308c0f04573074628862d16c1089e1ef82b283ab042c605802303aa088630b82038916079e5bc815a83ab02e460582b51c7a008c069823c82fb267c0be4139827204244de41398172147415983dd0676113205cc1d5027202e40f386fd05a60e9c14941e7856a03a418c41d58272075408486fc83ab02e409c82b3051628f41ef88230bae06ec4174139827203640ea80d082f3246c48f4161882a1ba437a88be8273008c09ac0d901a7198462540b981720abc60580b901a6026c0118b2f01a2036401a8135155612d40878e711e2a116437c8863003e057479740d3851e0ad4069413580a625b414780d2817302e4085c2e302132fe460e829118a102e60f182b3056a034405c8f91021e2e8a06ccbf91ce6313205cc0b90502034415a80230c2e38f2068c1e717f102e615a82b302b6175405c809b00a639c401a80cb097e03ec1fa851c8173079c5c98bce812b0c84201402f80ae05e419881811e8d00960e188ac8047008c01280b9005e042406c85bf045a1792034c29d12a100be05c80d1004601a401782290129031e1268138812b155c0ec80b7012a0f7c1f8829f018e2e2432086df00ce3904289852703e23d1c006822081a302e403480250046034420140ff856e11b2068cbc1026a2fc405340b986a601a4011802f01720cec19783350ee2019c063871106a6019c0638efd0db231b475b85c10d42158c10e85350d1e0b52063c2a107be1b7205ccc91016f025477e8fa30f31025615088b681130cd40334069804a0352025c5c11f0100be01288a080532f645b08227189900960178029004a008c025822906a60a84118866b09921c44213402f804600bc114804b804600a4012880d080500ce1558402805f008c01485bf004a0a241a982a11d3e0344017866b0066056419784df043a2a4c23d8489093900ce15085bf043222dc54984c1084d00be32f823105422d2445b8a9308d2109a014c0230cc6199c2dc802f045a167427680230cc600940148663005e1674011822d0b72199c012826b15160cac4e585e709962a4a017c663004a008c1a9802980d2100a012c023005e00cc33580890a3a18f405c84cf012a324c012822b135d0096017851d0c7a008c04a865304ae00cc3358c930172133c7ad81050112087c2df8029038a0a24068811513e2282c10e804b0512031421780b7189e2f641e28171004902de5b48b6d016e1ab457640c597b22d846248049078102e6017851d0c7a00cc33580230b7e02e464982e107e627c45df821c817300bc04480330cd6008c1a9826b04561f5c0484095804602241148352811300cc3358023005e16fc284851d0c7a086410b88b707e61a9c1a9826b05c23d6c2678a7b011207c40338bc10db502262df863d0432003431d863308e2003c284821707e6282c0ca86a7000611dc0ec81fb0afe350419382c10a1a19ec2a940499892110c6264033806608c40114033804600bc28481d90a3a18f45a48ec9116e018c1f983530b3a2a8c2718049094100be01186630cce16e4017826b051208b42ce803309da008c1358289045a210c01481c501121cb41d74089845a115c01c8ef8805f008c33182310a3a00bc04f8663004602247e08ec881130254331866700461474268802f006616642678111099202bc01481c5053a1d8c36f86dd0a2614ec2cd84450112314c36187e503422e9204ac0230cc608c401780230cc6) (ReplayFast.packedGroup 6 0xce024802d009a008c2f98c0b0b4600cc04980710b7e19347598fa48127013406c8c0a80e3024c0d1404d8b7e0a840384033809200b401185f3080616fc40e82ab0df500b602480230066194406282310cd2133c268804d016202e44a7802d1dc234246da851c805b056c11782290462087c0828bf11cfa312401686ad0a3a0b8c5b18c530b3e18845ea8f18805b00b45d040b1809a00cc0628049046219a4267822900460cbc19a833b0ee202e420183cb01620a02026c033018a0124118866909a2133c1178229043e041401182570172253c02640d78cc20472062c0330092008c32e810a809b2e845b0804d018900ce0248023114200cc118822f01ae065422a815717e1065664880d4806703540248023045e08a42df85f303b20cd419d8771065e00cc326821d001e004c5e38f0b1e2e0b3429a82d4806700cc02440938b7e0764323809282af3b8408b413584520122085c22f0239034611485d4817301241178116816315942cf861304dd022641286ef10410126024808900b2008a054c65d0235022604480d4814f133408f40a3821e1a6a04ec2770171022e48681c112ed022662580a70112008c024809d0146100c06883e1140e02c404540a3813a008c0248089014e17cc10f80a308e6120c245848708f2056427384df0216302c054854504ae0802054c5570daa02a2085c23507de014a058cb670511028e04e80230092022405380d10be6136c6f983350676056429580a3047a01fc22786191e161c747158f7d051e140c29d867d194e0f5423540a3846a02c204ec0230092029c068809d011602740248023014e03445b3871d051e044c0ea82ae813b022402480230be6029c04e84c30c9a16ec3c08479090e122c2ab815909be100c36a8c8f0a9e302c1f08235022e028c7b28102813b008c02480a70be60274458864c813b008c0248089014e0344321810b013a008c06c80488217036411e808100f6045419a87710806302c1ea8ca7002a111c0a78f0b021338ac16a40d98be6168c30c40d18be616cc2f1864d096232b454640b18c3a39646e7828f0e5a0882053cc91011102360e481c71a01022645080230092016632e8c4a8093008c02485f900b2042477e810b04e2022404685eb07be1b7c36e85130d4a14ec04e8335067605642038f7d03cd02761578ce301b1023604480490046016408481db0c822fbc04680d708aa029c15c408d8b2e02c4720408b81b20aba044c049004617e402c81091dfa042c13886150112079c2f58477096a36c4330851301b2022c0ac83350676101a045c8190dde2052044c023009217e402c81091dfa042c30a81db0c82267c36c8089004601242fc805902123bf40ed810b0c2a190472083df04aa0014006899f0db2350435b861704e2095c684808d01b2022c21884250139023632086611f5a046c04680d10e5a0a62085c79b07be093a084c0d50092008c08482710b4601642fc81db040607943108641000a027c0fc817d0cd2133c0ab81e08213035402c80490046042405282030c2a0792084c135043e008c02480590bf2076c320817d0cd208f408484cf022a02040858615133e022c36c85250a9a2162085c15b0c42042c73c4109804601240ed85f900b219040be823d0cd2065430a8617133e1b640848d40832b076c2fc864102fa087c0ad81e5013e39e40ca810b8b3e042c3568b80832b05f411e86690c42267c26586d9032a0ce4033417d8b2e05f2101cb3703cf17e40ed899f1c823ee479b4135804604d40f141e59a4236d47934157846a1cb202cc0591141042e73c80d70b022fe46288ba100a20a6a080ce6907890166011804900b204040858669099e17e413885a30c41042e02c8669004601242fc810104e2168c08586210916164411a83ee821701640248023020209c42d181f900720754169410180b2008c02485f902ae185c33484cf0996042c11e851d067604040cac00d1b81055e02c80230cd20364085823d02ae095c0ca84d1022600ec04ecbf917b231445d0809d189106560118157009209dc02c810b047a164428e80490046100c5c38791014a0a8c2f583d31e85055e0858049004617e4310859f0aca147419a833b0ee20cbc2018965000a0054166814f05a9042e02c80d905a504262e28449059102e604f878880b3042c450404981720164113804902121c72099c8a3038210a206bcc510cae313205cc04901a902c61ef871c80b30124450405390ee0792024c02300b2168c0588049044e02e402980d70cd20454089828f046a3cf409983f681af0164029803903ae012401185a3017231c4058866104723b143d68b3d0c220cdc4cf86d90d6e3eb47bb808e8173008c02c804900a6035c11a86690072168c0eb81f90c2e18440ab89830172383423b41578c821d0c4cf808b0db211242d440d780722e242ab85a303ae198411c8ec5096a18444cf86d908a63502029c0490d96194408581d50329012602c80d7020a079c02986690222044c26884cf198a2e1c5fc8c1d18a22d84626804902ad014e05880d703ce008c02c85a30cc209f4639823900723b143d680530c2e0cdc4188e5d011e3cf451f84590a06263c10181991785080e5ba8b9709d22e6a06bc059040608d406b83ef0b21080e06b80b100b2079c08582d303aa00e478a8337105107561c58bf88217))) (q (ReplayFast.packedGroup 6 0x1745a483ad0a1200e478e802b0a3a03545c4866902260152025c049005a015c04882a901aa14747ab804b02a900ce024802d00ae142403883ad0066024c28e40718126012401680570a1201c40118057013a2cf4024802d012601744e5802903c50276024802d0126015c2848071004600b4024829f1816168c154809300ae07647c0856f02ea1472049c049005a015c048cba90805015e02b8049005a017401181350126024404e807718163ccc3b9851d0c762adc66b821d0cd2170479f851d03c2019c19c808c813b0244049813500ae0124016805d0046027404d8231065e0cd43b88243043a19a42b6848b1b3e0324003803d17c50276048813500ae01240168023181617ac6ee85ac8123024c09a8057005a0124011809d00ee302c04d81110a3a024433485970271024602e8091048501de31886150a3a01dc101409d815a302c088809c815b017431885eb014a379c08184c9013b08c419782430cd1024e06a8093009200b402e8057013a1dcc011832f043a170c1218fa71161027601685d1012704d402b802d0092008c60585eb01aa228403b8efc8123272431d810280af01241178049005a0aa4156829f03b2008c02b80d5046208a428e8b370dbe05d428985230b42167c30a845f02b639f40588c5306ce1ab456a40598a3a2cdc3a14057809200b4026c2a9080500ce190846c805b00cc026802d0092015c7598b4f0b7e170c02c82e30a3a2fc45c48fc10f86129c16c4059809200cc02680571d6616fc5a7802d00463e8c4de859117e23b843ce4057809208bc019c05900660134011809300ae1cb46258ee1167a19845f880b880af008c016804d00b2015c019804903c202443364057937a015c2c8409380b200cc02680490e3a228406a8091816e2fc2034c56102310166019802d0046361402c805301260aba019c04d005a008c0348ee100662fc4083866c8067008c034802d0be6016406a8c4b091600cc30c8a8d0b423624295815880d30134016804903b2008c39680690c8207842c880530cda3e8c77e855717e2024479485f9018e095433486150c2e003400a8743133e3d2410e83e10676056426a85c302de2cea034c72d005a0784396804d005a0124011859100a601a404e815a80d318ec23b81d90c2a1d0c44e83d500d1027632980d080d301a41148c0a812316e4116821d181600347a040578e5a3b845f8404d809a0a2c02480230122027402b8b3d03c600a45978b2d01aa164c0e7866880af01240ec802d013a0784048828b0e5a015c59b80d50a3a164c2ab8f571712086c2b085c10e861b6414e85490a9a302c056813d0072007c77c815d0a5e3d1a04ec091009a00b4024802301b203fc02b80c5006a35a477c8af501a614bc334848b013a0adc1eb8b2f165a3d1a062c04901fe0244016802302160312096c323098d042e09e8039066e3c7207fc0d901220134024802302162cf401482d30c7a36d41ef8d0901fd042e06c8091009a00b402481d900461cb42c882990c7a0f7c01486410b461d0a06ccc911141034e1988b2a81230124069822f005a0242069c049045e012401681d901a60364083859081b318f464d83df0c821b7c720853b02b2035e289834881a700b401180531142312c39683df09162a6426b40b196c239f42218c4881271cb459e802880e30fc428e404d8046034c02680231a160122026c231009100ce24584da805b008c0168033167a013403880b11dc22fc40498669022a02e601486fc812700b40588049009a008c33085b9012502c6038804d004600b40198b3d016219a408a802908660b4a058c071009a23640118033009202c406b823315e502c63308ac5023901c60268023005a01242df865d00e2024e759811c80e30134024828b0556100c2c9404d804600cc0388ee1009a2fc438e404d80e2008c0168033167a01242df8eb3009a00a41574071804600cc450807101aa3bf41ef82c280e30124155840301a901362df8ce280670134019802d0092008c06c80b10cd2133c05c80710126302c51686ea8127168c39486210bea3d52038c0d9006600b402480b908da01c40498c0a80e3008c01980d900e209c45f882e281b301340198641005a01240ec802301723d5c06c810b0e860a7460581f9000600e410d8dc3023315ac310410b8ac2168c10d8c0b001a079206cc04d01723d5c011804903b200cc3208071005a18543088743133e0a7436c8c0b0a9215346a080ad04263cf403382ef03de007c0968342817301c428e4095831e0f12038c049005a01c404a8806816316e43308c7880e301c40ad804d006600b40248023016219a426780c50b4639140fc86210656000c2b5821a816316e42cb86610162046415b8ec5158a1e342708ec70646205c2f34071809a00cc0168049004602e433484d100e203165528c0a80e309c4038833716ba045a05cc6110c2a19040ec85b90cc215fc08c84e3158a1e3419185e708b2112c5a38528816319844a5811881270c84123404d81aa00cc0168049009a22847d18806809b00cc320802d00920764011804d07be3e8c0ba85610b46165c157821b00ae00a2038cc0b11b620a2026c049154a00cc016802318160adc2d183dd022e00e40fc8fb5066e0742019c02d0092008c2df80330cba046402b8eb3043618f41508c0b0b4600e40fd832b0a39) (q (ReplayFast.packedGroup 6 0x6bc05c833708560e04011821314ae074402280e30a9a1b7431d8477193618940c6818b0d96093c07586ef1072091c0f98e3e81d711dc41a8abb15622ab45578a550d66065c4c740b980aa09f412780b902be0f840d78a570a9a1b741218c2d0d4a37640c6818b101603ac19d84bd1c920abc61c85630aee23ac6048f3d112909566ca81c30e0e095414c859b112909f60e18591049e0154672880b066e26f4063827104f20aec1dd83810676008c169840103fe290434c42798e0a2b3c3728ad084e326d437789b50dca2af2025c3dd009509be2ac83ad0a8e3caa12ac30b19a2010c727424f866201560e0805483371b4c3bd8a9a818b144c3508d02816f08b40cd4055818a093c02a80b70471093e02a823901ba09360e0824c81bb0f840b2806711be326c6b387c9185a29346ec83411cca1a8406e8e311c4a38d477a840d14b5093645186f10dea2472120c1c503f6008c1bd839107022b0a11cc1c1017d031e2558dc8817f204c2af40558382015204ec8df004a185c0618499099e19ac4c58f25050e027436083b108321d0c1f688f680ab01540e2890d0dde243a04ec0251e45015619a80c7047202fc02a81c10ef2248202ac23900aa027405f81f103820902123c83910761d0c55f424192421f7c3f183e10e8507c6012856303e218545104239838202fc373891c813b0274063c0251169027604e80bf004a3864048409d82b60cac05f8055018e0f4c04e81c1120e23ec47781ff07922fea063c1c1018d066e1c28022817f070405f87790dde381a0bcc0250712008a05fc0251c32009401186ef0dca0e2456840558336257c0e1819b02f208e401283db07c20db402a81c1004a21b43ed80bf1c7d01560bc8239004a0f8402a42398336009401186ef07122b2a119c0230726056a0cdc6f10dea070448e40bf817e0bc40cd40558e4a015439c4179838205e2017c33b005d04ee16f813a845b0094574422b804a2baa113c0250ae1016e150805a844300941864213804a0e8a101c02507490806012839c83f700941cf41ef8922253a0f3c3dd10e904ae00a812a83cb087c3b741d589ca2aca0b4c02504f103be49c8bcc81b30894077409d875a08540b48d1a812715547d48f8509922c2407685170a72152408d8b9d1f2d009601281d501b2027401281d501b20cdc04941e1820e00ca0eac0250a3a0cdc0ea40c79216241c46a88fb018e1ad434f83510ea21f3c31586cf122218940e184b910e1075637380d9123a07044cc41d18c2e030c267849a839f13243584157891e11fa06cc6f301b21b9401283950dde2bba06cc6e5004a03643778ad081b30364012851c81b3036412b834702ae0e820dcc1b9036e06ec44241b9926a070c448416f836e22320abc337004a055c0e0883082af1bbc012855e818f0efc1e188f4815f095c1d0409d95e207144ce4093933a02460e089208117022c760892e811706dc50b402597d2022c19b8024806724cc0dd8882804b022c196809112ee02447518091011600cc0c38aed0d660d1c0498a4714fe031c0dc802505da0bf4650815f0672288c17d884b109212ec696816f02ae2b7c4758ad515c61c4c44a84dd15b2201c20780af013906e60488aa70066022c19c8a2314fe024c0638a6b03fe0d1c5238ec9004a212c424816f02ae2b54571871315b2108c2078bfc83633e7c3ff40338122024c01940c794720092045c0c70122022a0d1c865038e07044394175834606e40ba4195832a06c446a41a3919606dc46e419583823aea0bac1c1125105360e284ac82331fbc14240918dee0534377815b073204644bc8851109a06dc0e081c313c6243c457815715ca05bc56b8a7f09761c4c048871b0b9e3e1a0b7c2fd1a3d055e296814b0dae3022046c08d09e621f2079c0f301a904d62678a3a8127046409a8093029b1bdc09a811904ae0e844bc814d0fa23a920a6c13502323b0a09ec1b713c504e64bb81bd126104d609a8119095904d612b8119038a0e8409a86ef036e1f444f041358232095c5b783a082330cdc0634107836e202207fc1c31155035e0db846481a7326c068853b164d031e1cd815b018e03fc083893311aa0f841ca89710736230c069895510a6090406b832b12d5041e063871501fe031c1cd8395020e1bbc3f987f5126225bc1f087430ac2071c47889c9149a214c440895312d2038c120821d066a1ec449f410b829a14ac20e4107818e1bbc378899281a70e6c06940ff818e06e406fce0b11a5031e06380d98736056a063c0c707360e540e080d91216037c0db88e707c205144e48a4d01620cd447d8907075a1f6447740df8382036448e86f5123103660e080c7072a036406f86ef1211037e1ca81b701be0e6c37788e511f20f844e48a4d10a6090419a8905075a1ec447640df828a1b4206cc1c10dde1bc448b40d78776307a069c3350a35034631e83df077a032631e8c9b07be05540ba853b01ad031e0e080c5838621c4377886e8173070c02940b780ce346419f40b19cbe1a8a056c3eb1c5d02763c5876d195d024e4cc81c515d902464c681c515c101de06f8a5e80e3222c0e2887280af270451940558b1237a2025c165110d01261b08a5880672eb4560402d922625d2015c11f05c1008e024802d00ba008c02b85090066012c5a48091005603543348113086a01dc605402b9992) (ReplayFast.packedGroup 6 0x249a065ce4503ea00fc1354081842a201c394805d14f6142c245811c803b020c04087b3017217a473e401986760852009c95d00aa30aa005c00b0fea0154363400b801615d42bc857d0ade159c400885b001615e42be8567166e1eec5518efd016e1fe2005c6ef0aea15e42be856f0ace002c4008856801706bc00884770016102c2ba8579003a15f420480190ace004c372885f1f4236cc06541af8fea071442540cb9546032c3108efd1da606ba0dac78f1cae0b7c77441af8022056c005856704d6123412e419d97ae2f9c16f8ba6832f09dc387418d8166045a096c0630259062e0ed8dc4831306f44ac418784e636ea0b5c1b901ad05860d680f88233097c5d884e91841027608c809d02d50466195801102b604645838831160e283437786e50c5d051e5ed8bd3051a2f3208cc0b70426038c01141078d021a1c4ad40ed84ca3b3c28540e3871e0e1c4ab40df8f82191206dc5511ef9034e2a88410816703b4635404582c2038c0da814680671f340dd88b28023041c0088033043e0cd419d818d016e037c02280dd106101163f486ef1d7500ce08380b7106200cc0128e1900660cdc5a58ebc806720c40d18831020e0cc40e8801100660114405815f14ae0f840d7853d0a96062c5208187153a02cc15d881f07ed011619880b3006601140e880db1332256c49886b3070606242de895301a60f1a06dc52d09be155c0088331114a1bbc069895d12660fdc0358f2b1bc2036c4c684c90c763a1c60c4045866202cc083898f00ce07440088045023226644ad89310d660e0c0c485bd078e326c1fb4119914a1bbc08c895d1ed6260434284eb126e1aba019c107032d004600881e51186071c0ce4011802200cc19d80f880670044019874083cb00cc08380b701bf037c0e8c33b0e5506e637381b8834726441a0419d8dde2202019c107016e20c40838033033a0094648419d833a02dc418419d816e019c64d83c68067041c01980b702d70cac4c888308067063408380b700660094200883100ce38a436e863707ee02cc0cb81e5032e396c15d86ef12b900ce0838023080602dc418819707c2067419b816b0dde00ca0b5c16b11a506760f086ef0706256a0cbc96f0dde25c20c6c107016e0f1a0c3c42b12ad05e62848ef682df198444a414b933e35d20a2c5650599050633b8f20820f379c3a68831036e03fa06bc0d7020d04d65a784a8820f22040dd893081f338240d140f381e6231c49140f393522312071c0e313361ba44c940e38dea14c2064c4a3032902e62528a19152e173454740b780ca137c02a80b70192038c05c81b713d204d44e3838101e614b407c89d1057605042ab80d313760eec083831513ce008c0a287470e961d44381834b047e0cec4dd89d113563cac0ff842d13de13242008c12828b0eec15d8313067626aa09ac33701e502e60648055017103e6064809d836e0cc404e40f380aa03240ca40e3819201544b340c98dde03e407986b30712061c0db806500aa200c40287e9138a03fc378833113ea273c06480e3137103e60bc80f3836e01540a240b78386015405b8107016e0154377816e816f03e405b80f300aa046421f40b9836e02e208cc0c30c2e133c24c8135190a3de46688118816f084c06680b681e706dc07940e38b7a32a2066c0cd004502de109815b046602dc5424065836e263c0a5813700ca015407f8a5d07aa13bc3c3874501c60cec2018379072e0bac0ad81df0e9d038e02a806501fe282c0718e64828f051c4ff86e913ed052e0718055036e390a071c065004a380407141478de21b944fc406580ca06dc02a89db028b1bbc4ec4065836e03e4032898f00aa1f340a0806719361f240a286ef138e0ba44e8414580aa27144e789fb137230bc09b83bb14361d54277414180aa03fe20d86ef0c1903e60db833701e7015459f805503821b42071c3370471019602a8065036e275c37a89d8819b0e340ad406580ca033403387c9131e01540718a91036e270c17489f481c706dc37880550171033619b824c8173229c4fd408b81161bd43f4409d80aa2cfa032c1b700ca01544fc86e713e901960db86f50dd227f402ac05500ca1f4405c406580ca00440e28ac10dde2b0a042c2570199019600881c501f200441a3824101720214008809d068e01540f48b3701e603540a5852d09be057c2ac8065065a0ce463b818303e2078c3fe826f05de177444d40b980221472042c011068e0214120409d868e08044b18022810b0044012802312c60e240f4801101aa147459b81c5004a008c02a809d028a12ec05c819d0889019668f81430106134450f815f1d0a14b46968a550f8a1da40328085064209ba05cc0831a3e14bc0af8d2d0672051c0a0832d04de019600f8ce700c9004602a8ce504fa004405c80e30dde063407f40e384fa02e402a801119ca2b3c41f833715060e44011821301c622a20c6cce51c32084c3ba80e281d703ac37786f5159903ae4b08ace802301540af827d07c206bc52b818b0a9a14f41278c2d1bb21b7412180b919360cdc31d8477067603ac008878504aa1d0a075c0b900aa339413e815f07c206bc19b842b0702008c1098a570a9a326c07582bb01c625f404440e382be0f840d780e314ae153436e863b08ee326c6ec818d0316339471f8c090e863bb444940eb80aa339413e815f07c2)))) (q (q (ReplayFast.packedGroup 6 0x2035c0111359016e5a78080803307645f3401586620cdc005821f0022056c004806b19ca016c00c855707aa36dc3c086bb195618ec20186a1013602f405280b300de05ec39d869d1bf2005475680a9002a004c28c801102b6045409580cf0cd63f3c206898f1dd2019408340b3801601ac67280191b6e1e041ea8cab0c7602f4008821f0806026c350851300121d0c4d8805b0166056a05ec527000e01e47738e8518de3652052c00b0022087c0358ce5003236dc1ea8cab0c76100c04d87810d42144c00487431362016c0ad80a5016722546ca85970cbe3c8412e8a730e3e033c35c88d6814b002c008815b07aa087c6728db7195618ec201809b03be051c3c086a10a321aec2ab800900de1cec34e8df9002a3ab405280a981520972052c17b0106002410f801102b623a409580bd1f9e1e3c7d7898f1dd204dc5188952813707d477381688033006401dc0110392031a00cc0a500b601ac10f801102b600ec20080b31aca23a400c8103166a0b3409d8e570182026c689878f1f5e3ba416f80c681830294035803b080200440ad805b043e02cc00c80c0827701a47de41038022359410f815b112a39c4060c2b1027500660088a7b1656086c4e5801900d2044433240b3843e133c081811d0166142402e89cb0cd102ce2678103023a00ec06080a50802016c004801102b620c409d80b31ae6019209dc0c7137a077c0a34103807601ac052805b0012087c03780831ce2006405e813b0802040a09dc5b30bce0ec42cc80d3035102f600580bd11d61394060806f0e76133c0088eb1030a19ac1ae812a8207087c04184cf0cd2040c7de86668207002c267821f00d6016c037803b010639c400c86690562002405e88eb02ba13942b08b990b6e060429485211379006600c8b2b07a20ada01dc0a500b6087c701803b099e3db408d81030a122b1433441038022056c12e86130012040c2b680c703be100451781471379040e008815b04ba087c7de889a80770294008815b00b60974701822b00d2040c01d817b0302140c0d44103843e045c08f8f8102dd029602d806b19ca087c0b8801102b61f040fa80cb1c8a0c240fb8d4d148605a439f87b30006001400385610aca3e0471d82cd11fe040c62b828b018e0af46148c27183604ec5d8405b80d6087c008805b014a043e31388ba814b016c03580a5080503961728bd8814b087c00883d107aa1bac05283cb013e39ec0878964814b00440ad82651a4226f406380a503be046c32e883280b701ac1b0835906be0d5c004821f002205e46da8249049606140d1873f01ca04742678a7b03aa016c44a865f0571016e02d81eb9396198a0eac21f02de01a410d40e58016087c0888b1901ca0a9c33483b90cce165c3108ced09ca2c020d1c00b0012087c0088e03023e045c58c80e5054e05bc0d1817718fa06a6032883082df087c722816e8347087c00886631a9a3ebc0ea80c6830b002c0bd81a882f301ac1ac835719ca0d1c10f81710022041437588bb02f206142c4811b099e197c32e81eb17ae2f345ed8b77173e0c440d08297034507ae008815b10fe2df41348c0283ab00440ad81df03390616008821f02f2380c45d835f1dfa06146908005014a046c08b84c9099e19840bd818104ea36947588503131e154c0f88048830b087c00888bb02b6198c76f80c7137a09440ef80a5106505e60c3809f1dc239ec087c80f1c3501ae008821300d503b60058743016215842b1863d0f36094c006821a80d7087c008806b10aa032a035c21f0022056c201802304020f7c1f080ed1e1217540c2810f02f201a410b80ef01c6004c1c6806a82f3002c2ab8009099e36e405e860f0c260474033899f030223ac36c863703a9043e10f810f075a05e444a8597173207aa0c2c00b0012355c237809b1aca040c20b81848403008c063837f04f1038e1c980e281db0044076815a83930334418408d839202320ffc1c51d5d07ce3a9892283e32ccc3dc8b1e834b37a443381a50e9107360b280f8821b00443bb8005004a3c6412940d998ae31546018b6518be0a34086844301b1066e012819a834700440ad83fd079e1d6439081cd016a02744e6408b804a022c10f88a10346005c672846081172284157801706761de404541e989f2154a0f2cdff16e507665c8826918cd07461348c6705ba31020e3cb9105ba2e120dcc11701f106c6008861e82a701540db89ea81131ef45f34009801202240a980550fe1054e00481b101131bdc0e287f280370a0c4f64009801206e200bc01104250026008815b0af6076c0eb81d90ad207740e381e50012293c59081e906220b743478c04801302240a9857b0012005c2b4833b02b21a3c00d875d1f322302044c153002202240e883d10425074604481c703a20ef40ec81db056200440ad81d703ba077c0f48861112a156c0f88e5683d3076c0eb81d903ba293c0f48b2083e3076c0eb81d90fa607a61888bcc811300440ad81db03ae07640f281d103be051c04441d18fce01540e841e58802054a0e8c1b70ff5071e04e88390dde20d200dc01102b6076c0eb801b0012077472b8ee905be053c3c7415383b6075c008815b0baa142c2b485770c4212440dc857b1c560df47cc80d302a506e63f580550e2d06be0e281ae81cf10dc0738ea6835f015420941898312071420941898312) (q (ReplayFast.packedGroup 6 0xa5a14cc01101a90a5e012833c8227226c0898894852700440fd428f960a07ea146c18f03f50a2e156832885130a2c008828885170a2c0088d6b03f50a2e00880e901190a2650281fa850f00c46cc421180221472019c0250065067e19082b4833700940048bc50422026a00bcce5002d062630986b91b210376147802503120a241458ce510d2067c06e819a833f06241448055004a206a0c4c025033e06dc0c48025050e20b2145c28d004a0a2c144805512b10a3e00b828f0517067c145428f851201541468025002e2562146c6f7038a00944ad428b804a0622144c0250516249c14486c88517009460a89be85130094143c00108cd0a1601886da8507160c2d782250ba503ce62380f318a903d607a8010850330a46338263172109fe60d8c4104c62e1212bc0550279028612b80a084fb095c3d540ed84ae03b20adc25706e504ee12b813a8017002c0ad40df84ae037a008c01102b501a612b806882af095c0ab40b184ae02c213dcf5902b501de03b815a84ef095c471402784ae009a13ac257191909ce12b8f8c84e3095c346426f84ae10f2136c2571a8909ae12b893a84d33e2c0ad426798ea056a132c2571a410986538815a82db095c0b6425f84ae1eca12ac25711d1094e12b890084a3095c53d41e784ae079a0b4c25702d1093e12b87be8327095c0c9424d84ae1f72125c25710a5091e12b8cfa848b095c793424384ae2342120c2570a35026e04d815a847f095c521423384ae3532115c2570eed088e12b8308842b095c115421384ae341a106c2570f81080e12b8dac8403095c41541fd84ae18020fccd1502b507de12b860283eb3d3c0ad41f184ae3c1a0f5c2571e6907a612b8f08810302040ad41e584ae16220ecc2571b35075612b8e4483a3095c22041c984ae33520e3c2571a7d070612b8d128353095c65e41a784ae0be20d1c2571965062e13d815a830f095c0fe418584fe056a0bec27302b505e6136815a82e3095c0fb416f84ae07e20b3c25703e90576308815a82a7185c0ad414b84ae187a0a3c2570c41033e12b80ce825f095c128412b8c2a056a090c2570c35046612b8202821f09140ad40bb8176056a061c0c302b502866a28a4b0f961544050410798ba2ee41738bde82070c04181850281eb1dc4011838d071e0dfc4b840f384c2307a077c4f11d2604645c140e58e82000407940b5965607aa00ac01102b6039412e88e9002a04bc0128001016a26441ea86bb0f0237e41bb853d018a3992072c359002a04bc0458025000200440ad80b51322037477e8db70f02398c732863b0c6616240c380c501ca2f5c16f8be709ee04bc5bb8b9f17ba21040cc84751259039616d8c4104d22e1205ac015000203d43b88093906204c405f401581160094000801102b603941ac8103065e05643b884df020e043c077867d002a04845bb8049106202d400e85948093004477e8db70c66094200ac025000219f41af808b0022056c78c81e904a235b46db80930fd220c40248015016a3a843048b16824307440e3410f8022056c01280e506b20d5c004808b11c634fc11e85df014a09c45d98bb706222eba083c49f0462198a081c00101eb0094078c09d068103be008815b03ca2e9a072c25d1a7e1e3a005c00b0315038600580f08097002c02540d18016052a066c00b01a101de00580768197002c0be40c780160832060c00b0a2102f600583e88173002c07a40b380163e72054c00b134d029e0058be4814b002c3a1409b8016291204cc00b01c102460058cb880eb002c03a40838016353a040c00b1dd901ae005816680b7002c744405180162922026c00b08c500c6005899e805f002c2fe4029801615fa00fc00b003d007637386ef133a00040484015802a054c4c44015803a1b8c00a401d8002233c02a81b711c100560e0898680030cec000401388020dda000c0130002019439540138016005400083370012004c52a831880270cdc008840100250056000872a802703341198012800300540458015043e004401485e90106000400e80a719e500060088001066e087c0148d4d02b6099400a8cf100d6100a014c001066e087c0088029021e2152014c00b00020cdc0048015043e00440ad8051013e00c415f8029010623ac272802f00b602e40ef804d1ce62f3a02dc081189900a602880310022056c014805b01032f841338c5e80b700440288001112a0cc410f8b19023a3384014809f066e0054008815b009a14bc266878308bd013610f80b9071a0132028c001066e005410f801102b639e402888951632045a028c21f010605ec05c81df009a0e343ab404d843e17244c985cd12fd00c60058001066e002419880150022342404f803100de01e4475873b09ca06141b5804d1d6204aa026c331002a087c00883b313a900c610f8011112a2c6408e848b034e2a22000c337002a087c00880cb0036187c10f83370022032c0ad85d500360fe400080310662122c02d804d023900c6005833700120cc400a821f002201bc01789d509ca2c040d340018022056c10f8337019600542ea801b000200766718cf30bd210c4248848b1349000610f83370022032c0ad80ef1796006c2ea8331002a05c473e8895044639cc041817b003a39c45e9838d03de2e9c0728b9f17ba0b5c018859f00a202642028bd71d2219d4090869309ce) (ReplayFast.packedGroup 6 0x9400680850002071c200822d01160d0473281c9118207bc29d853d0282140c1bb87e90a263b840aa888e812b025407c41718b3e38ac6ce8ced02b5059e44a80e482c7078434180d682bb000404a4033804a00cc348808881c30594070804c82a707dc125885d034606920a2c7410efa20da0a0ca010a0902463a4885d012100b6605801107fa00b46c58159048603ba078c16702e2001c0a240e381c603c408281c31059038e02a814101e22324672801101ba008c071895c8283305c0a040f1982e03c40a0c1af12b103c60a080010ee203c20a0c1411112015443c4141836e21e2097c3e31e1d04ae138801081cf0464006406f80de039a086c25d18c903f6123800c81b3090400840cb842a0032063c213001902ae18f81408137077433a80288133000464a407d83ce004203cc53b06e901861688220804325dc0308ea280270464002c223065e069c0108025049e100411b8079002608ac01c80050b4e367478c822d06ee04bc03e82a7012f198c0454095803a1fa2049c09301b901f608b816080f3088c19d81188027004c03e80788027004c03ec02501560852009c025049e008408c822b00722b9c13a815b1eda08b433985a7198e1a54002822300fa004c116826506ae08dc33482a702c101f608c80250336143c06f8158804308ac01c800500060094106824f044614f42a5854d00420dbc573867102b609d424b8f3f0cba133c2608119080208a415980fd00db015c2c84021844601b419d806d045614f42a5867f05ee00841af810c8043088c114832f046e10041158039004a083412781d1004209fc62b808704c601f460f408781b2309a03ec26317e611d470a8311120501b6036853d00f30094137869080db02540574021804a08345c58b8f0b1a08ac01c8b5103a22dcc0108223043e037411b8229171a2df42218659009e0a0c3cf87a30ebe1c2c0364075846a097a039c0a10109018602a897680570d840fe400f801a009400481510cfa14d417a812909f2099c00f400d804a004414c800d0256002402c400d8022082c00680110a3a018414c8073025605740158025001200c4052800f01650036006818b178a018403982990256057401580250012004403a8211051e031a03acb251646009404c406180c200340c58be1053200440fd812b02ba0094004865b0a3a00c47dc406180ea171c039818b002201e40bd833300c101e603a82930022322203ac5c700e6062c012801100c70cf419f817b0479018644a81e2801b0a6400881fb001a04ac0ae80250012147401880b31f71003e2ab80250d2213d46cf86950196089c10e817719b100360128d9f05320094004809b0ce6003c144807302a617ec34a800d0b8e04ac01580110d2213d4531806117a2197428e8327045e1172030c219042e057c096400f804a0a64039818b001a171c007823d02f604ac6ce8011067e2f1404b400f801e0044012833d03f628340f9400f804a01cc34a800d0b8e00ac5e2818b0022087c03e821f0022057c50e81350a7e1504190837707562cc2006c07300562f14012801100f20034007821f00c21a5403a815f1439018610f80dd004a318c16e8b4516860262007c079001a0374007806105ba318a030c079001a30fa007c69500f20034039829900562f1401280090022003c03a808700c60184107809b0ce214a40afc4f50d21032e00483210149021e0158079004a057c0658321010d057e14c812b004a3672065c011178a032c146837703f5032e008802b00f200340078025010e02e619983c4810f367c10e40758ab2155c29f854107f60ddc1d58b4c801f1a5401580250022003c289851f1439003e14c812b004a1a3c14c80110ce6316479f8a26801b0a6401280090b72026c330807302a600ac0088087043e085c10c8003001a003c05c85fb00123ebc03a834481730b1c0fd4099943a05fc504409783f60f140c783e506ed021e14c815d0022032a03ec89502f6282203cc18500fa01e45c6407d853200ac5e280110cc2196c5ff8c2318b60a441714079853219440158bc5002231646008c250cba025c63082910b6217c40e984c50e7a1b2c3ad407380f207fc34a80250022367c71586910ce232842ac802503f6283419f833d02be14b403981830a52057c0048a0d16720cf4043807d017210e203cc1ff0d2a0a64015818b004a004403c86611b3e38ac3488a630ce20f1429682e1099228a46a9833300e61daa03cc01103f600441e281ff0d2a0a640c2802500220a5c16282e102c6054c004811f0236380c03780790132367c7158691087219c429686970a6e14a214bc297030a00447bc82e083ff0a64095815d178a0614012800900221474059803105262c1435d83e7078a0b8479f8c68833b06740ff8bb305ba2ef20ffc2db168107ce0ff81f280bb017470e42898ce238aa0cdc4870f6900ae14c802b0c7a0842015c02b0022066c105c35503f5066e008802b033619dc33c86e10a39066e015829902562f1401280090022026c5868a2f0336082c19e419f833e0ada063c031018e1b62143c02f06ed00ae015802500120a6432e812b02ba00440fd8287042100ae150801105120a741448185002200aa150c18b01ba0a845ef42a3850e1472150cc3d05b62ee2065c65b004a00240f180cb0a390a760bd83c48537063417042978022))) (q (ReplayFast.packedGroup 6 0x35d428985270a32067402ec557004a0cfc0bd80630ef2017403840a98b3e17e409040a78152000a02bc66b020a135471d80568137184c052408780220e4c1c3807681070764026408195f6056203ec67d01a61f2a00bc165002e0c1a03dc359048901c608b805700e1013e09b8ac8803f0c3c012820d00ea0c6c00f807b00fa098c62b8bf3184a2d7c112804e80fb2df447f8b8d17162d44027c04f00fa081203dc025041a0202017c0dd005e2bfc041826300f5020e61482df183502060438b8e80f72e145c882df16e501de4b9807710f602440dd8e19125101de4b98001012238640ba400b80160d6469e407180e206f409f406f80020542035c00119d1019606e898f0d0e1a14032899880bf154406f405b9dfa322c18b402f98ce2eec16f8c40804f08dc119401f863a08a4078400f85ce283a002c30502be002434884f9000a007c013833f1412081c04885350cfa04647e3800d021e07e4133800f056218fc0a7806b02ca0a2c07d8261022207d2013c305000a007c34880cd00f5007e045800514120c1419f8207003e3c6407e869109f2367c0af8009012214d408c8fc71416043c0fc810d025e099c32484b30b4e016c2aa8082803f0c14002803d0012007c08c804b005a1fa43768132803f0c140028ce9024a02440088100800b0c1434884df1b3e057c004817b02ee050c0a48091014e001400f802702320b8406180bb010201dc017805f09a6155403780ad188a04b4355405f860a002467386fe805f367c3d78209193d007e045829a800b0c1434880910292050c00f8005132a00bc08c800d04f500be18286910286007c0a4800902f606340488177014e03340b5401f860a1a4404881491b3e007c013c01108020004198833b04da009c0ec824904360ac200fc3050d2202440a48009028605dc0538d9f0232003408780cb0c7a00bc04d866b0d560c9417083e3022209a2002c3050d2205240488a0502f600240c682e1060a1a440a4800902f606340bb84df1b3e057c0088401019a0014198833b1e5a02d4124801f017a14a4228805f112a015c41140bd93ca0ed205ac029021a114406382b281370c1434881490136004420080b50002076415b409b869a1472017c6350c7200f418280090cbe1664348809b005e033c6748177017a01dc17040cf824e050c7e3837681970c1406580cf0222199a065c0cb0cc5033e4a286630d7e0c1400485990545032e0cf82b504620cf205ac0c70c7200441828009007a012c200815f0122032c00083310676009c0ec80b50561032e01e800902a2071c67480f91f8a06240948286818f18d431c8305001200342cf8915013619cc0638119007a100404883770a823f140008072818f0c14004859f122a19cc31c86350136031c32e80e7080202441bb853d0a96064427d8496806332ac36d85f300610246116829280ff133c00a407d8e6e1e4c398875f0886161c303828280f3000c042810c80d3010c283406183b600440668f5702b203b2014cb29164a096c58a4007819200040b140038006001c008822d06ae0dbc01285f9028e165c2d1814b03b600a401d885d0efa06b41ec809104ca079414f80f700fa19a426a807f068100ee01d804783c2010637780d6807700045a58194800f000c2fc8011028e167c2d1802908062e0400380230d8a00b60f080010329001e00883d307ba07a2001c04700520044003803b0b4603d406581d504fa0cdc001810b0059000e0088069008e00ec00380f503aa0cac2d180cb0006086c19b827d0352075c0308029027600b401181030182042201dc0470075001e0238029181600440ad80470052168c065800700820c0c34740078b46032c003801105de0b3419781d4808301e402040cb8022061c19a816e808f00440128401019607540f88047000a05641978007157215cc2fa853d059a0ddc11640cb802200a4065808901ba01841168efd00f60004067407b847220c2030c5f300c2031c06e8029002201ec0008047011208b4067cce502c501ee2f98061018e00a40d8865d0022011c044807b00d208b4067865d0cb617cc08d850901b2073c3bc8d6d0c9d036608980e480f7004420080250012037411680cf023e01ec02880c8819f03e43bc8591017e06fc4184047808e0042030c0290be6004460580478b46051a020cc0b00222ae4023804301de263a01dcc0b005300440148085022a09dc0aa8aa916f100a6008815504a2021455481b100d2056c07180290b3e051c2fc85f50be638ac195821b00c2386401d86d90632033c2898523112a2c4c020845b02750186008815b0052167c0a385f91c560c1406c40298362038c0088069010a00040aa825504a200a4674803d03820cac0b68197043600ec030410990620e1413c40619552004408e8b1305a500ee55480111c320c645898a72805306c4071801102b60214554815504aa018401d802901b23bf432e8b7881b300440428aa902aa00040b980be80530044034825101c60cac10d808502b62aa41298ee10bf20364014859702cd00ee0008341132200ea071c01102b62aa4042800102aa095419a8771065e071c166810880c3038c195806081c7038c16782d482e706140c18ba702e62d620c2c18514d205cc5da4185975605cc5ad418384b238520aac0cb004a003412a815b02aa02741664155813a) (q (ReplayFast.packedGroup 6 0x25ac2b08565014e001456980610b3a006a002c001016225541dd80f28007000401180eb070a0f1a000c0030002022a001c0d500030004001800d002600940ea81f1003214740008025000600340f88039002607542d181eb0012029400280af14160d54059802704523ee40608d93067d001600080030b46009400484010149000e00180470009000e0018011095a000c00880310065001610880038232000c000823f067610040008043004a053c0b287e90dde00b2001c401004a00040138013041a001c06e8003005e007c0788159067605040648280800710040008013004a0834003873f040600fc0ac832f0aca04ac2828255012214ec29e87d48003001400380dd00920044001878f021a002c0988137131e003c0008084801f00ac024400b802a20c2001c015106200a400a8003036603fa001c0490006002c4c780018aa201240088005001e005401280bf01220cec0008c071db214b416986bd04d60102005c049000600440028015000e037401284e7026e002c05f86910039002e5078ba6800b005c006800f002a009401a8003009600dc01e8a4b09220134091867d00fa0cec198817f000a002c1698135077100de00b80350006003c00a80371eda228201bc029002a00dc022404b802e00d40018029001a00540258037008a013601a802b80520004015404b824e15342a0802500d6028201bc035002e000c014800f002a3db40b5403581ce005a014c01500aa20c200bc007004a002402480110802043401e801700a2020a00bc049002a057400a8016801f01240128009001e00dc014840100a205ec015c015012900a6007803702f600940148401039a053a014c00f02f60232007c0150a3a001c008800f00061e3c01580150125003e0088015000e00a43c78093004a002420080070052043401a80110fa6003c00a80dd06760b4c34880ff03be1cbc0d08e71173d00a62008011001e005400380250d2a38ac71686910ce219cc397804b0052013419d8001030210840f6404d800e024458180948097009400786910aa2100400a8009006a12445298094801f0124008804b002a0194007809303021404015400f8022001c06e878f00061544460800f174d012e00380dd009200440448ee90006122c0834035806a012c02680e10145012600a851c808f1de40484015802a00440128067008e0cfc1a28d190171011e00a8011095a02440a687d100673a8c377813c8063071437b8138802b04642008033004a002406e806701221b6c28986a1002a000c04d80311c560f1c06d804f00ca2ef200ac401004a019c36d86a10a2602444c880330aae001c06e810d002a09341358df90d2206d200ac025000200547138e648067001c01280670232100436d80910a261a84055869d0a7a06440198001052a33a4715810c806704642008091000e009403386db01561a7429e8d4b0a26155c0048073021a00c47be80328057001c08c800100f1007608c800101ba0094248824d092610444c7806511fa04dc5de40198102000a005c0250d2a05c2003c025000e0044048800b06ae1a4426f810f02f200340be80d50a3a01645058d750aca16642d285130a4e0cfc19e805d19323f3c04c8e76800f0464003836f0006006404f8ee10902124c248807b0056143400e8047000a13fa023c00700320dbc04f802b00f60bfc00ec0030902124c2868491004a373c69a804900de09b200cc00706de00942008019003a05446b18001008d007600e85590aae02540008016803b001c001855109be0064200805f06de17e423e8193000a104469a85130a2a1b6c02b40198802001c02f800306de006419d815900a61b6c02d801c80bf0d84048405b8ab2025200ec5f90802000c2a88f0d003a137c1b7847d09fe145402bc1ab0129014e2a884df0a26147c23e84fe803b00940048067050900660488019003a0804072401d812210042eb801d028900660488007004a075420080030012006430980a5008303740ef8831174e06645bb401986b200940ea80dd01520672003c091000e004c0128f190d220d841af8357003200542a8804102ba06b407481528083137c01285570db6064c00280c48033005c10080410059005e45c8830800f0d5c00b800703ca32ac45088310cce01fc45c4007802e0d5c06e8053003237a40034053802e0d6406e819d013e014c1b0835f004a00f40e08a4b04da000429a81510aa213f402b811d156a1f1c79840578476023a029c053002e0d5c06e8de900ae001c00c405786ae0d7c1b0801700ae17fc0128009013e0704525826d0002018c450855701a2055c2d540579956198c4504053802e0d64024c19d01b9005e005801106ae009403a8027002e025c0f28049000236540e58d7500d901260058025002201d41af8357035a012404f81b880930d5c1af800b035a0044024816901f1012600b800b004a00440138075041a056428185050a5615440458bf700ae045c024401780160094008802700ea0d841af835704e601a400b833b02b203e402981e5022e04745158ab50a1e017a029c0dd0cc6032402d404980a601242c84063801600441af83570cc619ac0f2807f02c1002e005811902f1002e0058a0b0a390166012800900b20352005c11906b20d5c012801102fa043c19e806301aa14742ed85df0015018e00880dd0a3a) (ReplayFast.packedGroup 2 0x18005038a1bbc003800112f1001e000825680072fa40014005800212b2001c0210003000c01d83d30002100a001c003016e01da001c0010046021c00380050005001e000802300220e14418400587c200b2001c001004600440438003016e01dc3fb809d014a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23078 : (runProg 6 (evenMask 217) (s23078,get4 s23078 0) p23078).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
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
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h24 h48 h64 h78 h88 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s23078 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4216,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z945,Z5313,Z945,Z945⟩,⟨(R u92 Z1652 92),(R (R Z7507 u24 24) u88 88),(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u113 Z2725 113)⟩,⟨⟨Z184,(R (R Z4765 u78 78) u124 124),Z184,Z184⟩,⟨(R Z1142 u88 88),Z5598,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1979,Z7773,Z1979,Z1979⟩,Z2958⟩,⟨⟨Z351,Z4992,Z351,Z351⟩,⟨(R u92 Z1347 92),(R Z5857 u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,Z2204,Z3328⟩,⟨⟨(R u92 Z611 92),(R (R Z5163 u78 78) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1525,(R (R Z6959 u24 24) u88 88),Z1525,Z1525⟩,Z2522,Z3708⟩⟩,⟨⟨⟨Z35,(R Z4410 u124 124),Z35,Z35⟩,⟨Z992,Z5378,Z992,Z992⟩,⟨Z1775,(R (R Z7571 u24 24) u88 88),Z1775,Z1775⟩,(R Z2785 u126 126)⟩,⟨⟨(R u65 Z227 65),(R Z4823 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1187,Z5653,Z1187,Z1187⟩,Z1996,(R u107 Z3037 107)⟩,⟨⟨Z406,(R Z5056 u126 126),Z406,Z406⟩,⟨(R u92 Z1391 92),(R (R Z6188 u24 24) u88 88),(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u107 Z2237 107),Z3473⟩,⟨⟨(R u16 Z732 16),Z5194,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R (R Z1569 u78 78) u126 126),(R (R Z7109 u24 24) u88 88),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u113 Z2554 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4544 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R Z5452 u126 126),Z1044,Z1044⟩,⟨Z1847,(R (R Z7639 u24 24) u88 88),Z1847,Z1847⟩,Z2828⟩,⟨⟨Z286,(R Z4903 u126 126),Z286,Z286⟩,⟨Z1284,(R Z5714 u124 124),Z1284,Z1284⟩,Z2078,(R Z3153 u126 126)⟩,⟨⟨Z488,(R (R Z5086 u78 78) u126 126),Z488,Z488⟩,⟨(R (R u92 Z1463 92) u124 124),Z6501,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,(R u109 Z2321 109),Z3566⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z5241,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1586,Z7246,Z1586,Z1586⟩,(R u113 Z2616 113),Z3861⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4732 u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1104,(R Z5529 u124 124),Z1104,Z1104⟩,⟨Z1888,(R (R Z7679 u24 24) u88 88),Z1888,Z1888⟩,Z2878⟩,⟨⟨Z330,Z4929,Z330,Z330⟩,⟨Z1324,(R Z5772 u126 126),Z1324,Z1324⟩,(R u109 (R u107 Z2139 107) 109),Z3263⟩,⟨⟨(R u107 Z547 107),(R Z5127 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1501,(R (R Z6820 u24 24) u88 88),Z1501,Z1501⟩,(R u113 Z2506 113),Z3635⟩,⟨⟨Z906,(R Z5274 u124 124),Z906,Z906⟩,⟨Z1608,(R (R Z7429 u24 24) u88 88),Z1608,Z1608⟩,Z2673,(R Z4115 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4248 u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z968,Z5317,Z968,Z968⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7516 u40 40),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2754⟩,⟨⟨Z188,Z4771,Z188,Z188⟩,⟨(R Z1147 u88 88),(R Z5614 u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1984,(R Z7785 u40 40),Z1984,Z1984⟩,Z2971⟩,⟨⟨(R u16 Z355 16),(R Z5009 u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1351,(R Z5862 u126 126),Z1351,Z1351⟩,(R u43 Z2224 43),Z3353⟩,⟨⟨(R u45 Z634 45),(R Z5171 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1529,(R (R Z6974 u24 24) u88 88),Z1529,Z1529⟩,(R u49 Z2526 49),Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4458 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1017 92),(R Z5400 u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1782,(R (R Z7576 u24 24) u88 88),Z1782,Z1782⟩,Z2797⟩,⟨⟨(R u65 Z237 65),(R Z4856 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1191,(R Z5670 u126 126),Z1191,Z1191⟩,(R (R Z2020 u40 40) u47 47),(R u107 Z3045 107)⟩,⟨⟨(R u65 Z440 65),(R Z5062 u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1412,(R (R Z6404 u24 24) u88 88),Z1412,Z1412⟩,(R u107 Z2241 107),Z3493⟩,⟨⟨(R Z772 u80 80),(R Z5205 u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1573,Z7191,Z1573,Z1573⟩,(R u113 Z2558 113),Z3813⟩⟩,⟨⟨⟨Z87,(R Z4578 u124 124),Z87,Z87⟩,⟨Z1082,(R Z5471 u126 126),Z1082,Z1082⟩,⟨Z1870,(R (R Z7653 u24 24) u88 88),Z1870,Z1870⟩,Z2834⟩,⟨⟨(R Z295 u78 78),(R Z4908 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1301,(R Z5741 u126 126),Z1301,Z1301⟩,Z2085,(R Z3183 u46 46)⟩,⟨⟨Z500,(R (R Z5099 u78 78) u124 124),Z500,Z500⟩,⟨Z1471,Z6588,Z1471,Z1471⟩,(R u109 Z2325 109),Z3575⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z5247,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1590,(R Z7281 u40 40),Z1590,Z1590⟩,Z2645,Z3875⟩⟩,⟨⟨⟨Z162,Z4738,Z162,Z162⟩,⟨Z1114,Z5547,Z1114,Z1114⟩,⟨(R u109 Z1918 109),Z7697,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z334,Z4936,Z334,Z334⟩,⟨(R Z1330 u28 28),(R Z5784 u126 126),(R Z1330 u28 28),(R Z1330 u28 28)⟩,Z2175,(R u64 (R u48 Z3272 48) 64)⟩,⟨⟨(R u107 Z556 107),(R (R Z5135 u78 78) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1509,Z6851,Z1509,Z1509⟩,(R u113 Z2510 113),Z3653⟩,⟨⟨Z922,(R Z5290 u126 126),Z922,Z922⟩,⟨Z1612,Z7435,Z1612,Z1612⟩,(R Z2679 u124 124),(R Z4128 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4298,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,(R Z5337 u124 124),Z980,Z980⟩,⟨Z1754,Z7536,Z1754,Z1754⟩,Z2764⟩,⟨⟨Z192,Z4783,Z192,Z192⟩,⟨Z1161,(R Z5629 u124 124),Z1161,Z1161⟩,Z1988,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z383,(R Z5040 u126 126),Z383,Z383⟩,⟨Z1371,(R (R Z5872 u124 124) u126 126),Z1371,Z1371⟩,(R u107 Z2228 107),Z3417⟩,⟨⟨(R u109 Z663 109),(R (R Z5181 u78 78) u126 126),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1538,(R (R Z6980 u24 24) u88 88),Z1538,Z1538⟩,(R u49 Z2530 49),Z3741⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4470,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 Z1024 92),Z5414,(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨(R u107 Z1818 107),Z7597,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2812⟩,⟨⟨Z262,Z4867,Z262,Z262⟩,⟨(R Z1195 u88 88),(R Z5690 u124 124),(R Z1195 u88 88),(R Z1195 u88 88)⟩,Z2032,Z3105⟩,⟨⟨Z471,(R (R Z5070 u78 78) u124 124),Z471,Z471⟩,⟨(R u92 Z1445 92),(R (R Z6464 u24 24) u88 88),(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u45 Z2309 45),Z3500⟩,⟨⟨Z776,(R Z5219 u124 124),Z776,Z776⟩,⟨Z1578,(R (R Z7215 u24 24) u88 88),Z1578,Z1578⟩,(R u49 Z2588 49),Z3823⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4584 u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1091,(R Z5503 u124 124),Z1091,Z1091⟩,⟨Z1879,(R (R Z7657 u24 24) u88 88),Z1879,Z1879⟩,Z2840⟩,⟨⟨(R Z299 u78 78),(R Z4917 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1306,(R Z5751 u124 124),Z1306,Z1306⟩,Z2094,Z3248⟩,⟨⟨(R Z508 u78 78),(R Z5108 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1490,(R (R Z6719 u24 24) u88 88),Z1490,Z1490⟩,(R u109 Z2360 109),Z3591⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5256 u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1600,Z7403,Z1600,Z1600⟩,Z2650,Z3883⟩⟩,⟨⟨⟨Z173,(R Z4749 u126 126),Z173,Z173⟩,⟨Z1128,(R Z5574 u124 124),Z1128,Z1128⟩,⟨Z1939,Z7705,Z1939,Z1939⟩,(R u113 Z2921 113)⟩,⟨⟨Z341,(R Z4963 u124 124),Z341,Z341⟩,⟨(R u92 Z1336 92),(R Z5788 u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R Z2179 u44 44),(R u64 (R u48 Z3278 48) 64)⟩,⟨⟨Z565,(R (R Z5146 u78 78) u126 126),Z565,Z565⟩,⟨Z1515,Z6892,Z1515,Z1515⟩,(R u113 Z2514 113),Z3674⟩,⟨⟨Z927,(R Z5300 u124 124),Z927,Z927⟩,⟨Z1616,Z7459,Z1616,Z1616⟩,(R u49 Z2694 49),(R Z4150 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4308 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z985,(R Z5349 u124 124),Z985,Z985⟩,⟨Z1769,(R Z7554 u40 40),Z1769,Z1769⟩,(R Z2781 u126 126)⟩,⟨⟨(R u1 Z206 1),(R Z4797 u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1166,(R Z5648 u126 126),Z1166,Z1166⟩,Z1992,Z2999⟩,⟨⟨(R Z402 u88 88),(R Z5052 u126 126),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R Z1385 u28 28),(R (R Z6124 u24 24) u88 88),(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u107 Z2233 107),Z3439⟩,⟨⟨(R u16 Z682 16),(R (R (R Z5190 u78 78) u124 124) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1550,Z7004,Z1550,Z1550⟩,(R u113 Z2550 113),Z3767⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4506 u126 126),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R Z5429 u126 126),Z1031,Z1031⟩,⟨Z1833,(R (R Z7635 u24 24) u88 88),Z1833,Z1833⟩,Z2820⟩,⟨⟨Z270,(R Z4899 u126 126),Z270,Z270⟩,⟨(R Z1199 u88 88),(R Z5703 u126 126),(R Z1199 u88 88),(R Z1199 u88 88)⟩,Z2046,(R u109 Z3145 109)⟩,⟨⟨Z481,(R Z5078 u78 78),Z481,Z481⟩,⟨(R u92 Z1453 92),(R (R Z6480 u24 24) u88 88),(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u109 Z2315 109),Z3517⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z5232 u124 124),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1582,(R (R (R Z7232 u24 24) u40 40) u88 88),Z1582,Z1582⟩,(R u113 Z2605 113),Z3848⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4714 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1100,(R Z5508 u126 126),Z1100,Z1100⟩,⟨Z1883,(R (R (R Z7673 u24 24) u40 40) u88 88),Z1883,Z1883⟩,(R u64 Z2851 64)⟩,⟨⟨Z310,Z4921,Z310,Z310⟩,⟨Z1314,(R Z5765 u124 124),Z1314,Z1314⟩,(R Z2100 u112 112),(R Z3258 u128 128)⟩,⟨⟨(R u43 Z522 43),(R Z5117 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1497,(R (R Z6781 u24 24) u88 88),Z1497,Z1497⟩,(R u109 (R u107 Z2421 107) 109),Z3611⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5265 u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1604,(R (R Z7425 u24 24) u88 88),Z1604,Z1604⟩,Z2660,Z3988⟩⟩,⟨⟨⟨Z178,(R Z4755 u78 78),Z178,Z178⟩,⟨Z1138,(R (R Z5584 u124 124) u126 126),Z1138,Z1138⟩,⟨Z1972,Z7716,Z1972,Z1972⟩,(R u113 Z2937 113)⟩,⟨⟨Z347,(R Z4976 u124 124),Z347,Z347⟩,⟨Z1342,(R Z5836 u124 124),Z1342,Z1342⟩,Z2200,(R u64 (R u48 Z3284 48) 64)⟩,⟨⟨(R u92 Z599 92),(R (R Z5155 u78 78) u126 126),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1519,Z6935,Z1519,Z1519⟩,(R u113 Z2518 113),Z3682⟩,⟨⟨Z932,Z5309,Z932,Z932⟩,⟨Z1621,(R (R Z7503 u24 24) u88 88),Z1621,Z1621⟩,(R u113 Z2714 113),(R (R Z4184 u78 78) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4242 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z959,Z5314,Z959,Z959⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R Z7508 u24 24) u88 88),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,(R u113 Z2726 113)⟩,⟨⟨Z185,(R (R Z4766 u78 78) u126 126),Z185,Z185⟩,⟨(R Z1143 u88 88),(R Z5605 u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1981,Z7774,Z1981,Z1981⟩,Z2959⟩,⟨⟨Z352,Z4994,Z352,Z352⟩,⟨(R u92 Z1348 92),(R Z5858 u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,Z2205,Z3337⟩,⟨⟨(R Z613 u80 80),(R Z5165 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1526,Z6960,Z1526,Z1526⟩,(R u49 Z2523 49),Z3712⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4412 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z993,(R Z5379 u124 124),Z993,Z993⟩,⟨Z1778,(R (R (R Z7572 u24 24) u40 40) u88 88),Z1778,Z1778⟩,(R Z2786 u126 126)⟩,⟨⟨(R u65 Z231 65),(R Z4824 u126 126),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1188,(R Z5660 u124 124),Z1188,Z1188⟩,Z2012,(R u107 Z3041 107)⟩,⟨⟨(R u1 Z414 1),(R Z5057 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1394 92),(R (R Z6302 u24 24) u88 88),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u107 Z2238 107),Z3488⟩,⟨⟨(R Z750 u47 47),Z5198,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1570 u78 78) u126 126),Z7119,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u113 Z2555 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4546 u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,(R Z5461 u124 124),Z1065,Z1065⟩,⟨Z1853,(R (R Z7640 u24 24) u88 88),Z1853,Z1853⟩,Z2830⟩,⟨⟨Z289,(R Z4904 u78 78),Z289,Z289⟩,⟨Z1286,(R Z5715 u126 126),Z1286,Z1286⟩,Z2079,(R u64 Z3169 64)⟩,⟨⟨Z489,(R Z5087 u78 78),Z489,Z489⟩,⟨(R (R u92 Z1464 92) u124 124),Z6514,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,(R u109 Z2322 109),Z3569⟩,⟨⟨(R u48 (R u16 Z792 16) 48),Z5243,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1587,(R Z7259 u40 40),Z1587,Z1587⟩,(R u113 Z2617 113),Z3864⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4733 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,Z5532,Z1105,Z1105⟩,⟨Z1889,(R (R Z7680 u24 24) u88 88),Z1889,Z1889⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z331,Z4933,Z331,Z331⟩,⟨Z1325,(R Z5776 u124 124),Z1325,Z1325⟩,(R u109 (R u107 Z2140 107) 109),(R u64 Z3265 64)⟩,⟨⟨(R u107 Z548 107),(R Z5130 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1503,(R (R Z6824 u24 24) u88 88),Z1503,Z1503⟩,(R u113 Z2507 113),Z3637⟩,⟨⟨Z907,(R Z5275 u126 126),Z907,Z907⟩,⟨Z1609,(R (R Z7430 u24 24) u88 88),Z1609,Z1609⟩,(R Z2675 u124 124),(R Z4116 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z5324 u124 124),Z969,Z969⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7518,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2756⟩,⟨⟨Z189,Z4774,Z189,Z189⟩,⟨Z1148,(R Z5615 u126 126),Z1148,Z1148⟩,⟨Z1985,Z7844,Z1985,Z1985⟩,Z2982⟩,⟨⟨(R u16 Z358 16),(R Z5010 u126 126),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1353,(R (R Z5869 u124 124) u126 126),Z1353,Z1353⟩,(R (R (R u43 Z2225 43) u44 44) u47 47),Z3357⟩,⟨⟨(R u109 Z657 109),(R (R Z5175 u78 78) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1535,(R (R Z6975 u24 24) u88 88),Z1535,Z1535⟩,(R u49 Z2527 49),Z3733⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4460 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1018,(R Z5405 u124 124),Z1018,Z1018⟩,⟨Z1784,Z7579,Z1784,Z1784⟩,Z2807⟩,⟨⟨(R u65 Z239 65),(R Z4857 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1192,Z5671,Z1192,Z1192⟩,(R (R Z2021 u40 40) u47 47),(R Z3047 u124 124)⟩,⟨⟨(R u65 Z449 65),(R Z5063 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1440 92),(R (R Z6452 u24 24) u88 88),(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u107 Z2270 107),Z3495⟩,⟨⟨(R Z773 u80 80),(R Z5206 u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1574,Z7193,Z1574,Z1574⟩,Z2574,Z3817⟩⟩,⟨⟨⟨Z88,(R Z4580 u124 124),Z88,Z88⟩,⟨Z1083,(R Z5479 u126 126),Z1083,Z1083⟩,⟨Z1873,(R (R (R Z7654 u24 24) u40 40) u88 88),Z1873,Z1873⟩,Z2835⟩,⟨⟨Z296,(R Z4910 u78 78),Z296,Z296⟩,⟨Z1302,(R Z5747 u124 124),Z1302,Z1302⟩,Z2087,Z3211⟩,⟨⟨Z501,(R (R Z5100 u78 78) u126 126),Z501,Z501⟩,⟨Z1487,Z6596,Z1487,Z1487⟩,(R u109 Z2326 109),Z3578⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z5248,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1591,Z7398,Z1591,Z1591⟩,Z2646,Z3876⟩⟩,⟨⟨⟨Z164,Z4741,Z164,Z164⟩,⟨Z1115,(R Z5548 u124 124),Z1115,Z1115⟩,⟨(R u109 Z1924 109),(R Z7699 u40 40),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z335,Z4937,Z335,Z335⟩,⟨(R Z1333 u28 28),Z5785,(R Z1333 u28 28),(R Z1333 u28 28)⟩,(R (R Z2176 u44 44) u46 46),(R u64 (R u48 Z3274 48) 64)⟩,⟨⟨(R u107 Z557 107),(R (R Z5136 u78 78) u126 126),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1510,Z6852,Z1510,Z1510⟩,(R u113 Z2511 113),Z3654⟩,⟨⟨Z924,Z5291,Z924,Z924⟩,⟨Z1613,Z7436,Z1613,Z1613⟩,(R Z2680 u124 124),(R Z4138 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4302 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z981,(R Z5338 u126 126),Z981,Z981⟩,⟨Z1755,(R Z7540 u40 40),Z1755,Z1755⟩,Z2772⟩,⟨⟨Z193,Z4784,Z193,Z193⟩,⟨Z1163,(R Z5635 u124 124),Z1163,Z1163⟩,Z1989,(R Z2996 u124 124)⟩,⟨⟨Z386,(R Z5044 u124 124),Z386,Z386⟩,⟨(R Z1381 u28 28),(R (R Z5984 u24 24) u88 88),(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u107 Z2229 107),Z3418⟩,⟨⟨(R u109 Z664 109),(R (R Z5187 u78 78) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1539,Z6988,Z1539,Z1539⟩,(R u49 Z2531 49),Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4476,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z5415 u124 124) u126 126),Z1025,Z1025⟩,⟨(R u107 Z1819 107),(R Z7599 u40 40),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2815⟩,⟨⟨Z263,(R Z4891 u124 124),Z263,Z263⟩,⟨(R Z1196 u88 88),(R Z5695 u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,Z2038,(R u45 Z3115 45)⟩,⟨⟨Z472,(R (R Z5071 u78 78) u126 126),Z472,Z472⟩,⟨(R u92 Z1447 92),(R (R Z6466 u24 24) u88 88),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u45 Z2311 45),Z3501⟩,⟨⟨(R u16 Z778 16),(R Z5220 u126 126),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1579,(R (R Z7227 u24 24) u88 88),Z1579,Z1579⟩,(R u113 Z2602 113),Z3825⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4588,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1093,(R Z5504 u126 126),Z1093,Z1093⟩,⟨Z1880,(R (R Z7658 u24 24) u88 88),Z1880,Z1880⟩,Z2841⟩,⟨⟨Z300,(R (R Z4918 u78 78) u124 124),Z300,Z300⟩,⟨Z1307,(R Z5752 u126 126),Z1307,Z1307⟩,(R Z2096 u112 112),Z3250⟩,⟨⟨(R Z510 u78 78),(R (R Z5112 u78 78) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1492,Z6722,Z1492,Z1492⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3593⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5257,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1601,(R (R Z7411 u24 24) u88 88),Z1601,Z1601⟩,Z2651,Z3884⟩⟩,⟨⟨⟨Z175,(R Z4751 u78 78),Z175,Z175⟩,⟨Z1129,(R Z5575 u126 126),Z1129,Z1129⟩,⟨Z1943,Z7708,Z1943,Z1943⟩,(R u113 Z2924 113)⟩,⟨⟨Z343,(R Z4964 u126 126),Z343,Z343⟩,⟨(R u92 Z1337 92),(R (R Z5814 u124 124) u126 126),(R u92 Z1337 92),(R u92 Z1337 92)⟩,Z2193,(R u64 (R u48 Z3280 48) 64)⟩,⟨⟨(R u16 Z576 16),(R Z5147 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1516,(R (R Z6905 u24 24) u88 88),Z1516,Z1516⟩,(R u113 Z2515 113),Z3675⟩,⟨⟨Z928,(R Z5301 u126 126),Z928,Z928⟩,⟨Z1617,(R (R Z7489 u24 24) u88 88),Z1617,Z1617⟩,(R u113 Z2708 113),(R (R Z4178 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4312,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z986,(R Z5360 u124 124),Z986,Z986⟩,⟨Z1771,(R (R Z7567 u24 24) u88 88),Z1771,Z1771⟩,(R Z2782 u126 126)⟩,⟨⟨(R u65 Z221 65),Z4798,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,(R (R Z5650 u124 124) u126 126),Z1167,Z1167⟩,Z1993,(R u43 Z3005 43)⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5053,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1387 92),Z6134,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u107 Z2234 107),Z3462⟩,⟨⟨(R u16 Z683 16),(R (R Z5191 u78 78) u124 124),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1556,Z7007,Z1556,Z1556⟩,(R u113 Z2551 113),Z3769⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4508 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 Z1035 92),(R Z5440 u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1837,(R (R Z7636 u24 24) u88 88),Z1837,Z1837⟩,Z2821⟩,⟨⟨Z276,Z4900,Z276,Z276⟩,⟨Z1255,(R (R Z5705 u124 124) u126 126),Z1255,Z1255⟩,Z2047,(R u109 Z3147 109)⟩,⟨⟨Z483,(R Z5079 u78 78),Z483,Z483⟩,⟨(R u92 Z1456 92),(R (R Z6484 u24 24) u88 88),(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u109 Z2316 109),Z3521⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z5233 u126 126),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1583,(R (R Z7234 u24 24) u88 88),Z1583,Z1583⟩,(R u113 Z2612 113),Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4716 u126 126),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,Z5515,Z1101,Z1101⟩,⟨Z1885,(R (R (R Z7675 u24 24) u40 40) u88 88),Z1885,Z1885⟩,Z2867⟩,⟨⟨Z320,Z4924,Z320,Z320⟩,⟨Z1315,(R Z5766 u126 126),Z1315,Z1315⟩,(R Z2101 u112 112),(R Z3260 u128 128)⟩,⟨⟨(R u43 Z531 43),(R (R Z5124 u78 78) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1498,Z6784,Z1498,Z1498⟩,(R u49 Z2490 49),Z3613⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5266 u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1605,(R (R Z7426 u24 24) u88 88),Z1605,Z1605⟩,Z2661,Z4108⟩⟩,⟨⟨⟨Z179,(R Z4757 u78 78),Z179,Z179⟩,⟨Z1139,(R Z5585 u124 124),Z1139,Z1139⟩,⟨Z1973,(R Z7721 u40 40),Z1973,Z1973⟩,Z2942⟩,⟨⟨Z348,(R Z4977 u126 126),Z348,Z348⟩,⟨(R u92 Z1344 92),(R Z5847 u124 124),(R u92 Z1344 92),(R u92 Z1344 92)⟩,Z2201,Z3317⟩,⟨⟨(R u92 Z605 92),(R Z5156 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1522,Z6937,Z1522,Z1522⟩,(R u113 Z2519 113),Z3684⟩,⟨⟨Z933,(R (R Z5310 u124 124) u126 126),Z933,Z933⟩,⟨Z1623,(R (R Z7504 u24 24) u88 88),Z1623,Z1623⟩,(R u113 Z2718 113),Z4190⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4244 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z960,Z5315,Z960,Z960⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7510 u24 24) u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2731⟩,⟨⟨Z186,(R Z4767 u78 78),Z186,Z186⟩,⟨(R Z1144 u88 88),(R Z5606 u126 126),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1982,Z7778,Z1982,Z1982⟩,Z2962⟩,⟨⟨Z353,(R Z4999 u124 124),Z353,Z353⟩,⟨(R u92 Z1349 92),(R (R Z5860 u124 124) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,Z2206,Z3339⟩,⟨⟨(R u45 Z622 45),(R (R Z5169 u78 78) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1527,(R (R Z6971 u24 24) u88 88),Z1527,Z1527⟩,(R u49 Z2524 49),Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4414 u126 126),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z999,(R Z5380 u126 126),Z999,Z999⟩,⟨Z1780,(R (R Z7573 u24 24) u88 88),Z1780,Z1780⟩,Z2787⟩,⟨⟨(R u65 Z232 65),(R Z4835 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1189,Z5662,Z1189,Z1189⟩,(R (R Z2017 u40 40) u47 47),(R u107 Z3042 107)⟩,⟨⟨(R u65 Z434 65),(R Z5059 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1395 92),(R (R Z6304 u24 24) u88 88),(R u92 Z1395 92),(R u92 Z1395 92)⟩,(R u107 Z2239 107),Z3489⟩,⟨⟨Z761,Z5201,Z761,Z761⟩,⟨(R (R Z1571 u78 78) u126 126),Z7141,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R u113 Z2556 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4548 u126 126),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R Z5462 u126 126),Z1070,Z1070⟩,⟨(R (R Z1858 u40 40) u44 44),(R (R Z7641 u24 24) u88 88),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,Z2831⟩,⟨⟨Z292,(R Z4905 u78 78),Z292,Z292⟩,⟨Z1292,Z5716,Z1292,Z1292⟩,Z2081,(R u64 Z3171 64)⟩,⟨⟨Z495,(R Z5088 u78 78),Z495,Z495⟩,⟨(R (R u92 Z1465 92) u124 124),Z6516,(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,(R u109 Z2323 109),Z3570⟩,⟨⟨(R u48 (R u16 Z793 16) 48),(R Z5244 u124 124),(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1588,Z7263,Z1588,Z1588⟩,Z2626,Z3866⟩⟩,⟨⟨⟨Z139,Z4734,Z139,Z139⟩,⟨Z1112,(R Z5539 u124 124),Z1112,Z1112⟩,⟨(R u45 Z1892 45),(R (R Z7682 u24 24) u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2889 u88 88)⟩,⟨⟨Z332,(R Z4934 u124 124),Z332,Z332⟩,⟨Z1326,(R Z5777 u126 126),Z1326,Z1326⟩,(R u109 (R u107 Z2141 107) 109),(R u64 (R u48 Z3267 48) 64)⟩,⟨⟨(R u107 Z551 107),(R Z5131 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1506,(R (R Z6825 u24 24) u88 88),Z1506,Z1506⟩,(R u113 Z2508 113),Z3639⟩,⟨⟨Z908,Z5276,Z908,Z908⟩,⟨Z1610,(R (R Z7431 u24 24) u88 88),Z1610,Z1610⟩,(R Z2676 u124 124),(R Z4124 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4254,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,Z5326,Z971,Z971⟩,⟨Z1731,Z7531,Z1731,Z1731⟩,Z2757⟩,⟨⟨Z190,(R Z4781 u124 124),Z190,Z190⟩,⟨Z1159,Z5621,Z1159,Z1159⟩,⟨Z1986,Z7846,Z1986,Z1986⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u16 Z364 16),(R Z5018 u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1358,(R Z5870 u124 124),Z1358,Z1358⟩,(R u107 Z2226 107),Z3375⟩,⟨⟨(R u109 Z659 109),(R (R Z5176 u78 78) u126 126),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1536,(R (R Z6977 u24 24) u88 88),Z1536,Z1536⟩,(R u49 Z2528 49),Z3735⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4462 u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1019,(R Z5412 u124 124),Z1019,Z1019⟩,⟨(R u43 Z1789 43),Z7580,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2809⟩,⟨⟨Z244,(R Z4865 u124 124),Z244,Z244⟩,⟨Z1193,(R Z5677 u124 124),Z1193,Z1193⟩,Z2026,(R u64 Z3063 64)⟩,⟨⟨Z455,(R Z5065 u78 78),Z455,Z455⟩,⟨(R u92 Z1442 92),(R (R Z6458 u24 24) u88 88),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u107 Z2272 107),Z3496⟩,⟨⟨(R Z774 u80 80),Z5207,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1575,Z7200,Z1575,Z1575⟩,(R u49 Z2576 49),Z3818⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4582 u126 126),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1089,(R Z5496 u124 124),Z1089,Z1089⟩,⟨Z1875,(R (R Z7655 u24 24) u88 88),Z1875,Z1875⟩,Z2836⟩,⟨⟨(R Z297 u78 78),(R Z4911 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1304,(R Z5748 u126 126),Z1304,Z1304⟩,Z2088,(R u64 Z3220 64)⟩,⟨⟨Z505,(R Z5103 u78 78),Z505,Z505⟩,⟨Z1488,Z6612,Z1488,Z1488⟩,(R u109 Z2327 109),Z3579⟩,⟨⟨(R u16 Z798 16),Z5250,(R u16 Z798 16),(R u16 Z798 16)⟩,⟨Z1592,(R (R Z7399 u24 24) u88 88),Z1592,Z1592⟩,Z2647,Z3881⟩⟩,⟨⟨⟨Z165,Z4747,Z165,Z165⟩,⟨Z1126,(R Z5549 u126 126),Z1126,Z1126⟩,⟨(R u109 Z1925 109),Z7702,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2893⟩,⟨⟨Z336,(R Z4949 u124 124),Z336,Z336⟩,⟨(R u92 Z1334 92),(R (R Z5786 u124 124) u126 126),(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R (R Z2177 u44 44) u46 46),(R u64 Z3275 64)⟩,⟨⟨(R u107 Z558 107),(R Z5138 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1513,Z6854,Z1513,Z1513⟩,(R u113 Z2512 113),Z3671⟩,⟨⟨Z925,(R Z5295 u124 124),Z925,Z925⟩,⟨Z1614,Z7440,Z1614,Z1614⟩,(R u49 Z2682 49),(R Z4142 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4304 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z983,Z5343,Z983,Z983⟩,⟨Z1756,Z7542,Z1756,Z1756⟩,Z2773⟩,⟨⟨(R u1 Z195 1),Z4789,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1164,Z5639,Z1164,Z1164⟩,Z1990,(R Z2997 u126 126)⟩,⟨⟨Z392,(R Z5045 u126 126),Z392,Z392⟩,⟨(R Z1382 u28 28),(R (R Z6056 u24 24) u88 88),(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u107 Z2230 107),Z3432⟩,⟨⟨(R Z665 u78 78),(R (R Z5188 u78 78) u126 126),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1546,Z6990,Z1546,Z1546⟩,(R u49 Z2532 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4502 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 Z1029 92),(R Z5416 u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R u107 Z1827 107),Z7602,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2817⟩,⟨⟨Z267,(R Z4892 u126 126),Z267,Z267⟩,⟨(R Z1197 u88 88),(R Z5696 u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,Z2043,(R u45 Z3121 45)⟩,⟨⟨Z475,(R Z5072 u78 78),Z475,Z475⟩,⟨(R u92 Z1450 92),(R (R (R Z6472 u24 24) u40 40) u88 88),(R u92 Z1450 92),(R u92 Z1450 92)⟩,(R (R (R u45 Z2312 45) u46 46) u47 47),Z3505⟩,⟨⟨(R u16 Z779 16),Z5224,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1580,(R (R Z7229 u24 24) u88 88),Z1580,Z1580⟩,(R u113 Z2603 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4688 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1094,(R (R Z5506 u124 124) u126 126),Z1094,Z1094⟩,⟨Z1881,(R (R Z7663 u24 24) u88 88),Z1881,Z1881⟩,(R u64 Z2842 64)⟩,⟨⟨Z308,(R (R Z4919 u78 78) u126 126),Z308,Z308⟩,⟨Z1312,(R Z5758 u124 124),Z1312,Z1312⟩,(R Z2097 u112 112),Z3252⟩,⟨⟨(R Z511 u78 78),(R (R Z5113 u78 78) u126 126),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1493,(R (R Z6736 u24 24) u88 88),Z1493,Z1493⟩,(R u109 (R u107 Z2419 107) 109),Z3595⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5258,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1602,Z7412,Z1602,Z1602⟩,Z2653,(R Z3980 u78 78)⟩⟩,⟨⟨⟨Z176,(R Z4752 u78 78),Z176,Z176⟩,⟨Z1130,(R Z5581 u124 124),Z1130,Z1130⟩,⟨Z1962,Z7709,Z1962,Z1962⟩,(R u113 Z2928 113)⟩,⟨⟨Z344,Z4967,Z344,Z344⟩,⟨Z1339,(R Z5832 u124 124),Z1339,Z1339⟩,Z2197,(R u64 (R u48 Z3281 48) 64)⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5151 u78 78),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1517,Z6908,Z1517,Z1517⟩,(R u113 Z2516 113),Z3679⟩,⟨⟨Z930,(R Z5307 u124 124),Z930,Z930⟩,⟨Z1618,Z7492,Z1618,Z1618⟩,(R u113 Z2712 113),(R (R Z4180 u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4358 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R Z5370 u124 124),Z988,Z988⟩,⟨Z1772,(R (R Z7569 u24 24) u88 88),Z1772,Z1772⟩,Z2783⟩,⟨⟨(R u65 Z225 65),(R Z4811 u126 126),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1185,(R Z5651 u124 124),Z1185,Z1185⟩,Z1994,(R u43 Z3009 43)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5054 u124 124) u126 126),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1388 92),Z6136,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u107 Z2235 107),Z3464⟩,⟨⟨(R u16 Z685 16),(R (R Z5192 u78 78) u126 126),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R Z1566 u78 78),Z7032,(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u113 Z2552 113),Z3774⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4516,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1038 u88 88),(R Z5441 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1840,(R (R (R Z7637 u24 24) u40 40) u88 88),Z1840,Z1840⟩,Z2822⟩,⟨⟨Z277,(R (R Z4901 u124 124) u126 126),Z277,Z277⟩,⟨Z1278,(R Z5706 u124 124),Z1278,Z1278⟩,Z2048,(R u109 Z3150 109)⟩,⟨⟨Z484,(R Z5084 u78 78),Z484,Z484⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R Z6486 u24 24) u88 88),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,(R u109 Z2317 109),Z3525⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z5234,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1584,(R (R Z7236 u24 24) u88 88),Z1584,Z1584⟩,(R u113 Z2613 113),Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4724 u124 124) u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1102,(R Z5518 u124 124),Z1102,Z1102⟩,⟨Z1886,(R (R (R Z7676 u24 24) u40 40) u88 88),Z1886,Z1886⟩,Z2869⟩,⟨⟨Z328,Z4926,Z328,Z328⟩,⟨Z1316,Z5767,Z1316,Z1316⟩,(R u45 (R u43 Z2103 43) 45),(R Z3261 u128 128)⟩,⟨⟨(R u107 Z542 107),(R (R Z5125 u78 78) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1499,(R (R Z6794 u24 24) u88 88),Z1499,Z1499⟩,(R u49 Z2495 49),Z3620⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5267,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1606,(R (R Z7427 u24 24) u88 88),Z1606,Z1606⟩,Z2666,(R Z4112 u124 124)⟩⟩,⟨⟨⟨Z181,(R Z4758 u78 78),Z181,Z181⟩,⟨Z1140,(R Z5586 u126 126),Z1140,Z1140⟩,⟨Z1975,Z7728,Z1975,Z1975⟩,Z2946⟩,⟨⟨Z349,(R Z4988 u124 124),Z349,Z349⟩,⟨(R u92 Z1345 92),(R (R Z5850 u124 124) u126 126),(R u92 Z1345 92),(R u92 Z1345 92)⟩,Z2202,Z3322⟩,⟨⟨Z606,(R Z5161 u78 78),Z606,Z606⟩,⟨Z1523,(R (R Z6947 u24 24) u88 88),Z1523,Z1523⟩,(R u113 Z2520 113),Z3686⟩,⟨⟨Z934,(R Z5311 u124 124),Z934,Z934⟩,⟨Z1625,(R (R Z7505 u24 24) u88 88),Z1625,Z1625⟩,(R u113 Z2719 113),Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4246 u126 126),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z967,Z5316,Z967,Z967⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7514,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2750⟩,⟨⟨Z187,Z4768,Z187,Z187⟩,⟨(R Z1145 u88 88),Z5611,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1983,(R Z7784 u40 40),Z1983,Z1983⟩,Z2965⟩,⟨⟨Z354,(R Z5000 u126 126),Z354,Z354⟩,⟨Z1350,(R Z5861 u124 124),Z1350,Z1350⟩,(R u43 Z2223 43),Z3351⟩,⟨⟨(R u45 Z628 45),(R (R Z5170 u78 78) u126 126),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1528,(R (R Z6973 u24 24) u88 88),Z1528,Z1528⟩,(R u49 Z2525 49),Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4416 u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1005,Z5381,Z1005,Z1005⟩,⟨Z1781,(R (R Z7574 u24 24) u88 88),Z1781,Z1781⟩,Z2795⟩,⟨⟨(R u65 Z233 65),(R Z4836 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1190,(R Z5669 u124 124),Z1190,Z1190⟩,(R (R Z2018 u40 40) u47 47),(R u107 Z3044 107)⟩,⟨⟨(R u65 Z437 65),(R Z5060 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,(R (R Z6356 u24 24) u88 88),Z1403,Z1403⟩,(R u107 Z2240 107),Z3491⟩,⟨⟨Z767,Z5204,Z767,Z767⟩,⟨Z1572,(R (R Z7190 u24 24) u88 88),Z1572,Z1572⟩,(R u113 Z2557 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z5470 u124 124),Z1077,Z1077⟩,⟨Z1869,(R (R Z7652 u24 24) u88 88),Z1869,Z1869⟩,Z2833⟩,⟨⟨(R Z294 u78 78),(R Z4906 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1293,(R Z5740 u124 124),Z1293,Z1293⟩,Z2082,(R u64 Z3173 64)⟩,⟨⟨Z499,(R Z5095 u78 78),Z499,Z499⟩,⟨Z1466,(R Z6580 u40 40),Z1466,Z1466⟩,(R u109 Z2324 109),Z3574⟩,⟨⟨(R u48 (R u16 Z795 16) 48),(R Z5245 u126 126),(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1589,Z7270,Z1589,Z1589⟩,Z2628,Z3868⟩⟩,⟨⟨⟨Z161,Z4735,Z161,Z161⟩,⟨Z1113,Z5541,Z1113,Z1113⟩,⟨(R u45 Z1904 45),(R (R Z7683 u24 24) u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨Z333,(R Z4935 u126 126),Z333,Z333⟩,⟨Z1327,(R Z5783 u124 124),Z1327,Z1327⟩,Z2155,(R u64 (R u48 Z3270 48) 64)⟩,⟨⟨(R u107 Z554 107),(R Z5134 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1507,Z6835,Z1507,Z1507⟩,(R u113 Z2509 113),Z3641⟩,⟨⟨Z920,(R Z5283 u126 126),Z920,Z920⟩,⟨Z1611,(R (R Z7432 u24 24) u88 88),Z1611,Z1611⟩,(R Z2678 u124 124),(R Z4126 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4256,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z972,Z5333,Z972,Z972⟩,⟨Z1742,(R Z7533 u40 40),Z1742,Z1742⟩,Z2763⟩,⟨⟨Z191,(R Z4782 u126 126),Z191,Z191⟩,⟨Z1160,(R Z5622 u124 124),Z1160,Z1160⟩,⟨Z1987,Z7849,Z1987,Z1987⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨Z380,(R Z5019 u126 126),Z380,Z380⟩,⟨Z1360,(R Z5871 u126 126),Z1360,Z1360⟩,(R u107 Z2227 107),Z3412⟩,⟨⟨(R u109 Z660 109),(R (R Z5180 u78 78) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1537,(R (R Z6978 u24 24) u88 88),Z1537,Z1537⟩,(R u49 Z2529 49),Z3739⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4464 u126 126),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1023 92),(R Z5413 u126 126),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨(R u107 Z1815 107),Z7584,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2811⟩,⟨⟨Z247,(R Z4866 u126 126),Z247,Z247⟩,⟨Z1194,(R Z5684 u124 124),Z1194,Z1194⟩,Z2029,(R (R Z3076 u28 28) u44 44)⟩,⟨⟨Z459,(R Z5069 u78 78),Z459,Z459⟩,⟨(R u92 Z1444 92),(R (R Z6460 u24 24) u88 88),(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u107 Z2277 107),Z3498⟩,⟨⟨(R Z775 u80 80),Z5208,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1576,(R (R Z7203 u24 24) u88 88),Z1576,Z1576⟩,(R u49 Z2579 49),Z3821⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4583 u126 126),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1090,(R Z5497 u126 126),Z1090,Z1090⟩,⟨Z1876,(R (R Z7656 u24 24) u88 88),Z1876,Z1876⟩,Z2839⟩,⟨⟨(R Z298 u78 78),(R Z4913 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1305,(R (R Z5750 u124 124) u126 126),Z1305,Z1305⟩,Z2091,(R Z3237 u47 47)⟩,⟨⟨(R Z506 u78 78),(R Z5107 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1489,Z6696,Z1489,Z1489⟩,(R u109 Z2328 109),Z3589⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5255 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1593,Z7402,Z1593,Z1593⟩,Z2648,Z3882⟩⟩,⟨⟨⟨Z172,(R Z4748 u124 124),Z172,Z172⟩,⟨Z1127,Z5550,Z1127,Z1127⟩,⟨(R u109 Z1930 109),Z7703,(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u49 Z2902 49)⟩,⟨⟨Z340,(R Z4950 u126 126),Z340,Z340⟩,⟨(R u92 Z1335 92),(R Z5787 u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R (R Z2178 u44 44) u46 46),(R u64 (R u48 Z3276 48) 64)⟩,⟨⟨Z559,(R (R Z5145 u78 78) u124 124),Z559,Z559⟩,⟨Z1514,(R (R Z6889 u24 24) u88 88),Z1514,Z1514⟩,(R u113 Z2513 113),Z3672⟩,⟨⟨Z926,(R Z5296 u126 126),Z926,Z926⟩,⟨Z1615,Z7442,Z1615,Z1615⟩,(R u49 Z2688 49),(R Z4144 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4306 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z984,Z5348,Z984,Z984⟩,⟨Z1768,Z7544,Z1768,Z1768⟩,Z2776⟩,⟨⟨(R u1 Z200 1),(R Z4796 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1165,(R Z5647 u124 124),Z1165,Z1165⟩,Z1991,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z5051 u124 124),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R Z1383 u28 28),Z6088,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u107 Z2232 107),Z3437⟩,⟨⟨Z676,(R Z5189 u78 78),Z676,Z676⟩,⟨Z1547,Z7002,Z1547,Z1547⟩,(R u113 Z2549 113),Z3765⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4504 u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 Z1030 92),(R Z5417 u126 126),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R u107 Z1828 107),(R (R Z7634 u24 24) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2818⟩,⟨⟨Z269,(R Z4898 u124 124),Z269,Z269⟩,⟨(R Z1198 u88 88),(R Z5702 u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,Z2044,(R u109 Z3143 109)⟩,⟨⟨Z478,(R Z5073 u78 78),Z478,Z478⟩,⟨(R u92 Z1451 92),(R (R Z6476 u24 24) u88 88),(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u109 Z2313 109),Z3506⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z5225,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨Z1581,(R (R Z7230 u24 24) u88 88),Z1581,Z1581⟩,(R u113 Z2604 113),Z3845⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4712 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1095,(R Z5507 u124 124),Z1095,Z1095⟩,⟨Z1882,(R (R Z7669 u24 24) u88 88),Z1882,Z1882⟩,(R u64 Z2845 64)⟩,⟨⟨Z309,(R Z4920 u78 78),Z309,Z309⟩,⟨Z1313,(R Z5759 u126 126),Z1313,Z1313⟩,(R Z2099 u112 112),Z3255⟩,⟨⟨Z512,(R Z5116 u78 78),Z512,Z512⟩,⟨Z1494,Z6739,Z1494,Z1494⟩,(R u109 (R u107 Z2420 107) 109),Z3596⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5264,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1603,(R (R Z7423 u24 24) u88 88),Z1603,Z1603⟩,Z2654,Z3984⟩⟩,⟨⟨⟨Z177,(R Z4754 u78 78),Z177,Z177⟩,⟨Z1131,(R Z5582 u126 126),Z1131,Z1131⟩,⟨(R (R Z1965 u40 40) u46 46),Z7710,(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,(R u113 Z2934 113)⟩,⟨⟨Z346,Z4975,Z346,Z346⟩,⟨Z1340,(R (R Z5835 u124 124) u126 126),Z1340,Z1340⟩,Z2198,(R u64 (R u48 Z3283 48) 64)⟩,⟨⟨(R u92 Z594 92),(R (R Z5154 u78 78) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1518,(R (R Z6934 u24 24) u88 88),Z1518,Z1518⟩,(R u113 Z2517 113),Z3680⟩,⟨⟨Z931,(R Z5308 u126 126),Z931,Z931⟩,⟨Z1619,(R (R Z7501 u24 24) u88 88),Z1619,Z1619⟩,(R u113 Z2713 113),(R (R Z4182 u78 78) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4362 u126 126),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z5375,Z989,Z989⟩,⟨Z1774,(R (R Z7570 u24 24) u88 88),Z1774,Z1774⟩,(R Z2784 u126 126)⟩,⟨⟨(R u65 Z226 65),Z4822,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1186,(R Z5652 u126 126),Z1186,Z1186⟩,Z1995,(R u43 Z3018 43)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R Z5055 u124 124),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1390 92),(R (R Z6186 u24 24) u88 88),(R u92 Z1390 92),(R u92 Z1390 92)⟩,(R u107 Z2236 107),Z3465⟩,⟨⟨Z724,Z5193,Z724,Z724⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R Z7070 u24 24) u88 88),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,(R u113 Z2553 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4542 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R Z5451 u124 124),Z1042,Z1042⟩,⟨Z1841,(R (R Z7638 u24 24) u88 88),Z1841,Z1841⟩,Z2823⟩,⟨⟨Z285,(R Z4902 u124 124),Z285,Z285⟩,⟨Z1281,(R Z5707 u126 126),Z1281,Z1281⟩,Z2076,(R u109 Z3151 109)⟩,⟨⟨Z485,(R (R Z5085 u78 78) u124 124),Z485,Z485⟩,⟨(R (R u92 Z1462 92) u124 124),(R (R Z6488 u24 24) u88 88),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u109 Z2320 109),Z3553⟩,⟨⟨(R u16 Z788 16),Z5237,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1585,Z7239,Z1585,Z1585⟩,(R u113 Z2614 113),Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4728 u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1103,(R Z5519 u126 126),Z1103,Z1103⟩,⟨Z1887,(R (R Z7678 u24 24) u88 88),Z1887,Z1887⟩,Z2872⟩,⟨⟨Z329,Z4927,Z329,Z329⟩,⟨Z1317,(R Z5771 u124 124),Z1317,Z1317⟩,(R u109 (R u107 Z2129 107) 109),(R Z3262 u128 128)⟩,⟨⟨(R u107 Z545 107),(R Z5126 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1500,(R (R Z6806 u24 24) u88 88),Z1500,Z1500⟩,(R u49 Z2505 49),Z3633⟩,⟨⟨Z894,Z5271,Z894,Z894⟩,⟨Z1607,(R (R (R Z7428 u24 24) u40 40) u88 88),Z1607,Z1607⟩,Z2667,(R Z4114 u126 126)⟩⟩,⟨⟨⟨Z183,(R Z4764 u78 78),Z183,Z183⟩,⟨Z1141,(R Z5595 u124 124),Z1141,Z1141⟩,⟨Z1976,Z7772,Z1976,Z1976⟩,Z2956⟩,⟨⟨Z350,(R Z4989 u126 126),Z350,Z350⟩,⟨(R u92 Z1346 92),(R Z5851 u124 124),(R u92 Z1346 92),(R u92 Z1346 92)⟩,Z2203,Z3326⟩,⟨⟨(R u92 Z607 92),(R (R Z5162 u78 78) u124 124),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1524,Z6950,Z1524,Z1524⟩,(R u113 Z2521 113),Z3707⟩,⟨⟨Z941,(R Z5312 u126 126),Z941,Z941⟩,⟨(R u64 (R u16 Z1635 16) 64),(R (R (R Z7506 u24 24) u40 40) u88 88),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,(R u113 Z2720 113),Z4214⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23078 ok23078)
