import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s36880 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260675) (lf 8781496949281563050026) (lf 57349)) (node (lf 26940786663461) (lf 9371720687753653223440) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 116012436029452) (lf 1614019) (lf 1614019)) (node (lf 942181) (lf 792723697592205324) (lf 942181) (lf 942181))) (node (node (lf 84122371432583) (lf 3391803) (lf 9445669812326908952626) (lf 84122371432583)) (node (lf 61027123601455) (lf 98967589650476) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302231115) (lf 950373881725190182) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 666610817424326670) (lf 15638257865) (lf 15638257865))) (node (node (lf 3288473609) (lf 3285391) (lf 9445804950002544263272) (lf 3288473609)) (node (lf 64324987297813) (lf 13825343566) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858316945) (lf 1098994320306765886) (lf 114912858316945) (lf 114912858316945)) (node (lf 7852679219) (lf 882786898073387028) (lf 7852679219) (lf 7852679219))) (node (node (lf 119307280490633) (lf 13691805772) (lf 119307280490633) (lf 119307280490633)) (node (lf 105015911211163) (lf 1144037459110920238) (lf 105015911211163) (lf 105015911211163)) (node (lf 1777877) (lf 6567788562548890320904) (lf 1777877) (lf 1777877)) (node (lf 16846250171) (lf 9445777891021384646692) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1204363) (lf 3162383) (lf 801737497943359536) (lf 1204363)) (node (lf 90068884532267570048622626) (lf 98966247473176) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 125907840311429) (lf 1098994317085540366) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892515) (lf 792726996127137804) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3260741) (lf 9445615774628938547260) (lf 11476787339)) (node (lf 26941189365801) (lf 13825065006) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912724082885) (lf 1071972721200316458) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727060930637) (lf 7674692289463813898254) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (node (lf 12148056213) (lf 918821190502826014) (lf 12148056213) (lf 12148056213)) (node (lf 1728707) (lf 127558314983528) (lf 1728707) (lf 1728707)) (node (lf 139104664576181) (lf 8560036937906308562980) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 87421577519247) (lf 17046986878) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107765) (lf 1144026463994773580) (lf 8389107765) (lf 8389107765)) (node (lf 1810643) (lf 792708308456046600) (lf 1810643) (lf 1810643)) (node (lf 141304224768189) (lf 8781442903887011250214) (lf 141304224768189) (lf 141304224768189)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 7674728336952530599984) (lf 4630814725)) (node (lf 24741897609229) (lf 83570400280600) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503777927) (lf 1098994317488193556) (lf 15503777927) (lf 15503777927)) (node (lf 7852564517) (lf 1098975073886666764) (lf 7852564517) (lf 7852564517))) (node (node (lf 43433863536647) (lf 3375445) (lf 9445615775728450175038) (lf 43433863536647)) (node (lf 1450156) (lf 102266795671606) (lf 1450156) (lf 1450156)) (node (lf 131405666967695) (lf 950363986925699122) (lf 131405666967695) (lf 131405666967695)) (node (lf 140203773452495) (lf 6567779561946705330196) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235091) (lf 13087408144) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388723) (lf 123151745138728) (lf 16577388723) (lf 16577388723)) (node (lf 9003002017000365523092) (lf 738665108095467528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089207) (lf 8560081973902582349860) (lf 2089207) (lf 2089207))) (node (node (lf 303139) (lf 954873085252239432) (lf 303139) (lf 303139)) (node (lf 4228309039) (lf 950349690455752712) (lf 4228309039) (lf 4228309039)) (node (lf 6510321749) (lf 9445579717244617195528) (lf 6510321749) (lf 6510321749)) (node (lf 115457101795695841518534718) (lf 8560145025396877279270) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10134610055) (lf 3211569) (lf 9445804919216218685488) (lf 10134610055)) (node (lf 103915460059301) (lf 138549069316126) (lf 103915460059301) (lf 103915460059301)) (node (lf 128106595147913) (lf 1044951123033391140) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257831) (lf 1044942872669356044) (lf 15638257831) (lf 15638257831))) (node (node (lf 927828394254614662) (lf 3514795) (lf 1153029265337188420) (lf 927828394254614662)) (node (lf 133603213615283) (lf 139650460008506) (lf 133603213615283) (lf 133603213615283)) (node (lf 62128917192783) (lf 1044951124644003900) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 7231916391796985692180) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10671562903) (lf 11544059948) (lf 10671562903) (lf 10671562903)) (node (lf 33539064487979) (lf 1144014369366392878) (lf 33539064487979) (lf 33539064487979)) (node (lf 1728663) (lf 639585921125171208) (lf 1728663) (lf 1728663)) (node (lf 2105577) (lf 9445579732637779984420) (lf 2105577) (lf 2105577))) (node (node (lf 125905692565637) (lf 9664053264) (lf 125905692565637) (lf 125905692565637)) (node (lf 105015844192414) (lf 1098994316682887176) (lf 105015844192414) (lf 105015844192414)) (node (lf 778271) (lf 1071931485487726600) (lf 778271) (lf 778271)) (node (lf 8658083953) (lf 1153012772662771750) (lf 8658083953) (lf 8658083953))))) (node (node (node (node (lf 155659) (lf 3514795) (lf 882798992701292586) (lf 155659)) (node (lf 57727649128487) (lf 7600977371862391160848) (lf 57727649128487) (lf 57727649128487)) (node (lf 46734412161093) (lf 140751649374220) (lf 46734412161093) (lf 46734412161093)) (node (lf 942187) (lf 1044925280483049484) (lf 942187) (lf 942187))) (node (node (lf 110510650499205) (lf 3277117) (lf 9445831941913494585394) (lf 110510650499205)) (node (lf 61026049810471) (lf 112161729380396) (lf 61026049810471) (lf 61026049810471)) (node (lf 15772278987) (lf 1071972720931880998) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 738668411462385678) (lf 7449976939) (lf 7449976939))) (node (node (lf 114908697059465) (lf 3441009) (lf 1153055653616320620) (lf 114908697059465)) (node (lf 12685058227) (lf 14227996756) (lf 12685058227) (lf 12685058227)) (node (lf 123709085556937) (lf 1044951125180874820) (lf 123709085556937) (lf 123709085556937)) (node (lf 16846315699) (lf 1044916484659019796) (lf 16846315699) (lf 16846315699))) (node (node (lf 1269787) (lf 14228676692) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 6863008549512073887796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 8560036922513145774088) (lf 15101272217) (lf 15101272217)) (node (lf 70926889558125) (lf 9445804912619148918820) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597587) (lf 3178773) (lf 7231970450385677025328) (lf 1597587)) (node (lf 129205167038635) (lf 112160387203096) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412634141899923931268) (lf 950352989795991572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 882798990016725004) (lf 1990851) (lf 1990851))) (node (node (lf 909820593553129611) (lf 3424585) (lf 9002947960054632546364) (lf 909820593553129611)) (node (lf 3288719377) (lf 16912449582) (lf 3288719377) (lf 3288719377)) (node (lf 120960239378634) (lf 950362887279837232) (lf 120960239378634) (lf 120960239378634)) (node (lf 68726792233005) (lf 9445579720543152078862) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12013756563) (lf 3473789) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460757) (lf 6863008537417445982238) (lf 134702859460757) (lf 134702859460757)) (node (lf 64327135043605) (lf 1153049062921994344) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980549813) (lf 9445480653445977653284) (lf 16980549813) (lf 16980549813))) (node (node (lf 999903581552459926) (lf 139651063988264) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 139100906021045) (lf 1008919573745631310) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827027) (lf 6936777487219280986120) (lf 1827027) (lf 1827027)) (node (lf 141304224522429) (lf 7010564480006927826982) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 8560226095687728234544) (lf 11074183301)) (node (lf 59926403964941) (lf 10603528222) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 950352990869733412) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638241445) (lf 97863783038988) (lf 15638241445) (lf 15638241445))) (node (node (lf 81605370723237347941498886) (lf 3490133) (lf 9445777905315035807806) (lf 81605370723237347941498886)) (node (lf 11879678096) (lf 116560447045686) (lf 11879678096) (lf 11879678096)) (node (lf 8191291231262545068174) (lf 1044951123972915250) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654017663182) (lf 9002749779680795328532) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 117110136316053) (lf 107212584632344) (lf 117110136316053) (lf 117110136316053)) (node (lf 16577388711) (lf 954875276826345512) (lf 16577388711) (lf 16577388711)) (node (lf 680007) (lf 801715503818178568) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 6936777502612443775012) (lf 16577880247) (lf 16577880247))) (node (node (lf 1351843) (lf 1144026468625399884) (lf 1351843) (lf 1351843)) (node (lf 8523341871) (lf 950352988990685192) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 9445588724443871952904) (lf 8389369941) (lf 8389369941)) (node (lf 141304358887615) (lf 882796793678037030) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13356032135) (lf 3195187) (lf 846774593728774194) (lf 13356032135)) (node (lf 96768634470564) (lf 12080021544) (lf 96768634470564) (lf 96768634470564)) (node (lf 128107668906181) (lf 1071972720797663268) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577781927) (lf 1044949469739221004) (lf 16577781927) (lf 16577781927))) (node (node (lf 26939175854093) (lf 3309923) (lf 8781695128555888640080) (lf 26939175854093)) (node (lf 8929061900174174208146) (lf 123158724870216) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 62127843418185) (lf 1071979319478042684) (lf 62127843418185) (lf 62127843418185)) (node (lf 70926084186161) (lf 9445525680646158417940) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 12282159251) (lf 1597486) (lf 12282159251) (lf 12282159251)) (node (lf 94902964506261946789871642) (lf 918844280247222318) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023623) (lf 6493992579054663139336) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 9002866882067200196644) (lf 2056315) (lf 2056315))) (node (node (lf 1026919682161262724) (lf 109960827043856) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 139650796011678) (lf 116009482878988) (lf 139650796011678) (lf 139650796011678)) (node (lf 1826975) (lf 9445831918823750402056) (lf 1826975) (lf 1826975)) (node (lf 8658067553) (lf 6936768498711723900970) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1138821) (lf 3293449) (lf 1071950177185398826) (lf 1138821)) (node (lf 57727112224777) (lf 927820695592353808) (lf 57727112224777) (lf 57727112224777)) (node (lf 97926681115943859833552900) (lf 950352989393338382) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1892581) (lf 765703198936973324) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3440961) (lf 855787290541670460) (lf 900799099506311300)) (node (lf 34637770711055) (lf 11543642156) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162629) (lf 950357389318963242) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943819) (lf 747675610717143054) (lf 16040943819) (lf 16040943819))) (node (node (lf 114358941237384) (lf 3178869) (lf 114358941237384) (lf 114358941237384)) (node (lf 103915996995749) (lf 138553498501216) (lf 103915996995749) (lf 103915996995749)) (node (lf 1008921229322191048) (lf 1153037516237963332) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 68727329300565) (lf 1153002877058121748) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 10671579283) (lf 15033983072) (lf 10671579283) (lf 10671579283)) (node (lf 9224227823600260169882) (lf 7600977402648716738632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 761931) (lf 6494019600652427411464) (lf 761931) (lf 761931)) (node (lf 68727329235005) (lf 8560054953404329705510) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 8781496952580097933360) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 10201464856) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302198343) (lf 950362885400789012) (lf 5302198343) (lf 5302198343)) (node (lf 7315726437) (lf 1153014971685486604) (lf 7315726437) (lf 7315726437))) (node (node (lf 9887797105876965343236) (lf 3457357) (lf 9003056046445689634876) (lf 9887797105876965343236)) (node (lf 3288702993) (lf 109963242962996) (lf 3288702993) (lf 3288702993)) (node (lf 61028331806735) (lf 1044957720908464176) (lf 61028331806735) (lf 61028331806735)) (node (lf 1957999) (lf 1044913186124136462) (lf 1957999) (lf 1957999))) (node (node (lf 46730922074117) (lf 3383707) (lf 46730922074117) (lf 46730922074117)) (node (lf 34638307680295) (lf 918821192918990878) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704738771141) (lf 140751649374316) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461525) (lf 765702103854563364) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253977) (lf 138546787147822) (lf 253977) (lf 253977)) (node (lf 138551150198964) (lf 1135030259722092640) (lf 138551150198964) (lf 138551150198964)) (node (lf 1728715) (lf 9002812823478508863496) (lf 1728715) (lf 1728715)) (node (lf 1153060609606779068) (lf 7010609516003201613862) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 1105927) (lf 3244331) (lf 9445669811227397324848) (lf 1105927)) (node (lf 33538393350157) (lf 100066161770526) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135164195684672269221896) (lf 950357388916310052) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1099005867796758692) (lf 1044938474622779404) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 113809185431687) (lf 3359067) (lf 9445804926912800079934) (lf 113809185431687)) (node (lf 32439284424723) (lf 139650191573046) (lf 32439284424723) (lf 32439284424723)) (node (lf 1712209) (lf 1098994319501459506) (lf 1712209) (lf 1712209)) (node (lf 70926084202605) (lf 747678909252026388) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 954862087250813074) (lf 954870333587488792) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282405017) (lf 139646433361960) (lf 12282405017) (lf 12282405017)) (node (lf 103367511432038938879508502) (lf 74774038544392) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2023669) (lf 9002812838871671652388) (lf 2023669) (lf 2023669))) (node (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 950362884595482632) (lf 69823216705591) (lf 69823216705591)) (node (lf 16980386013) (lf 936823496532164616) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099733975230) (lf 9002947947960004640806) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 40134926016521) (lf 3391797) (lf 7674701316454277955634) (lf 40134926016521)) (node (lf 26941189349415) (lf 13690830888) (lf 26941189349415) (lf 26941189349415)) (node (lf 128107132035209) (lf 1153044111160246308) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129454243881) (lf 1071984262045827084) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 44531361898505) (lf 3309929) (lf 1098992666073202768) (lf 44531361898505)) (node (lf 33538661834773) (lf 113263388508236) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843418129) (lf 1153044112770859068) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129454063665) (lf 9445534687845413175316) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6715326495144419672198) (lf 13087719478) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105016045559987) (lf 954876376337989678) (lf 105016045559987) (lf 105016045559987)) (node (lf 6510288981) (lf 7674584199774221926408) (lf 6510288981) (lf 6510288981)) (node (lf 17114833147) (lf 8560226089090658467876) (lf 17114833147) (lf 17114833147))) (node (node (lf 88859811120685952419553314) (lf 123154966773776) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 8657559613) (lf 122606955347980) (lf 8657559613) (lf 8657559613)) (node (lf 141302345474257) (lf 765693303332175884) (lf 141302345474257) (lf 141302345474257)) (node (lf 17249067233) (lf 9445525692740786323498) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 9445831937515448074282) (lf 1138823)) (node (lf 10920940892388331929608) (lf 86871619387416) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 125908377215173) (lf 1004407180038225934) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876131) (lf 1044926379994693644) (lf 1876131) (lf 1876131))) (node (node (lf 1138699) (lf 3547567) (lf 7674728343549600366652) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 12214255662) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114947140) (lf 950367284923760682) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1126030764498567338) (lf 792711606990929934) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 134702322573461) (lf 139654889193596) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229187940496) (lf 1071972723750453328) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 112434676543674628493180980) (lf 6567788577942053109796) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12550627467) (lf 1597552) (lf 12550627467) (lf 12550627467)) (node (lf 8389107771) (lf 1135017065582559304) (lf 8389107771) (lf 8389107771)) (node (lf 614427) (lf 6936768480020026228744) (lf 614427) (lf 614427)) (node (lf 114852675792889672658288700) (lf 7010555472807673069606) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2483134469) (lf 3195173) (lf 855780693471903792) (lf 2483134469)) (node (lf 33538393350187) (lf 83570400231448) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503794375) (lf 950373880517230612) (lf 15503794375) (lf 15503794375)) (node (lf 7852630117) (lf 936845484885409804) (lf 7852630117) (lf 7852630117))) (node (node (lf 9887797121270329483268) (lf 3457359) (lf 1153024867290677308) (lf 9887797121270329483268)) (node (lf 7583703081) (lf 123157382692916) (lf 7583703081) (lf 7583703081)) (node (lf 100949364644900102929432590) (lf 1099000916437008432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826438094895) (lf 1098956382189486094) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 83418980840614172431630340) (lf 3506559) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544503480342) (lf 1134993975838375966) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9003002018649834406084) (lf 1153052361456877678) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2023543) (lf 6936768495413189017636) (lf 2023543) (lf 2023543))) (node (node (lf 204817) (lf 1144021519950659638) (lf 204817) (lf 204817)) (node (lf 4228341815) (lf 116007603634184) (lf 4228341815) (lf 4228341815)) (node (lf 1663131) (lf 8560136001704948105224) (lf 1663131) (lf 1663131)) (node (lf 115457138711704186634747998) (lf 846767996659007526) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9445777897618454413360) (lf 9597689991)) (node (lf 59927477723173) (lf 113260301500446) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147973) (lf 950363985986175012) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 1153024867290284044) (lf 7449927719) (lf 7449927719))) (node (node (lf 711647915559436422) (lf 3408225) (lf 9445669822222513602628) (lf 711647915559436422)) (node (lf 92487031301390908245950482) (lf 116560715481146) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523155985) (lf 950363987596787772) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 9445498659048394145812) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3691192343) (lf 1144021517937393688) (lf 3691192343) (lf 3691192343)) (node (lf 12215287960) (lf 1144008871808729132) (lf 12215287960) (lf 12215287960)) (node (lf 2023641) (lf 6493893499862860808200) (lf 2023641) (lf 2023641)) (node (lf 2105589) (lf 8560136017098110894116) (lf 2105589) (lf 2105589))) (node (node (lf 88255274414891845003001860) (lf 684626315713904656) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 105015911309471) (lf 1044951121154342920) (lf 105015911309471) (lf 105015911309471)) (node (lf 1135030266232471756) (lf 1044909887589253128) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2105473) (lf 9003056034351061729318) (lf 2105473) (lf 2105473)))) (node (node (node (lf 79791760605864921497911300) (lf 3424567) (lf 9445588747533616136242) (lf 79791760605864921497911300)) (node (lf 34637904994343) (lf 917544) (lf 34637904994343) (lf 34637904994343)) (node (lf 8560262138234951729288) (lf 950362886608748582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282160193960349040712) (lf 134148204101644) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361882121) (lf 3244397) (lf 1071984262045859944) (lf 44531361882121)) (node (lf 64324987412501) (lf 138552156323916) (lf 64324987412501) (lf 64324987412501)) (node (lf 62128917192721) (lf 116011228299326) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991998988336) (lf 9445579723841686962196) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 84122774184073) (lf 13423370312) (lf 84122774184073) (lf 84122774184073)) (node (lf 103916399648939) (lf 116555749425198) (lf 103916399648939) (lf 103916399648939)) (node (lf 6510288921) (lf 9002749773083725561864) (lf 6510288921) (lf 6510288921)) (node (lf 17114816755) (lf 9445669804630327558180) (lf 17114816755) (lf 17114816755))) (node (node (lf 126456052375714) (lf 711647908646338576) (lf 126456052375714) (lf 126456052375714)) (node (lf 1056829) (lf 122608163454988) (lf 1056829) (lf 1056829)) (node (lf 1153045214564942032) (lf 81371108376588) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3187075) (lf 7010609518202224869418) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3293443) (lf 9002857878166480322602) (lf 90117)) (node (lf 22542605918217) (lf 1008885487811018768) (lf 22542605918217) (lf 22542605918217)) (node (lf 1630403) (lf 127557509644300) (lf 1630403) (lf 1630403)) (node (lf 827459) (lf 801730896981164044) (lf 827459) (lf 827459))) (node (node (lf 110510650499207) (lf 3506491) (lf 1098976173398786098) (lf 110510650499207)) (node (lf 61026184060943) (lf 100067101294636) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893214411) (lf 1044951123167608870) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 6125057700878335901710) (lf 15638241481) (lf 15638241481))) (node (node (lf 5435957257) (lf 3342703) (lf 9445831971600308535400) (lf 5435957257)) (node (lf 11363464594523139899412) (lf 138552290541646) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 123709085573321) (lf 1099000917376532542) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 9445615752638705991700) (lf 16846332147) (lf 16846332147))) (node (node (lf 14563877013) (lf 13825761358) (lf 14563877013) (lf 14563877013)) (node (lf 138001528610987) (lf 138546787516462) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 6936723444023752441864) (lf 14564368537) (lf 14564368537)) (node (lf 9372081034555501134010) (lf 1071946878650515492) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1335435) (lf 3293455) (lf 9002812845468741419056) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 100065759117336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125908377182341) (lf 1153037512614084622) (lf 125908377182341) (lf 125908377182341)) (node (lf 1990891) (lf 801734195516096524) (lf 1990891) (lf 1990891))) (node (node (lf 13624270987) (lf 3293509) (lf 8560226102284798001212) (lf 13624270987)) (node (lf 3288719405) (lf 14227767342) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 1098994318964588586) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930605) (lf 8560136005003482988558) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013707411) (lf 3391869) (lf 12013707411) (lf 12013707411)) (node (lf 16443154597) (lf 1008893184392413214) (lf 16443154597) (lf 16443154597)) (node (lf 1990867) (lf 1071984268823871592) (lf 1990867) (lf 1990867)) (node (lf 134706483601589) (lf 747687705345048612) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 105014032031887) (lf 17047249022) (lf 105014032031887) (lf 105014032031887)) (node (lf 8389107757) (lf 8265096221399022469198) (lf 8389107757) (lf 8389107757)) (node (lf 1810635) (lf 8781442887394336833544) (lf 1810635) (lf 1810635)) (node (lf 139105067245757) (lf 9002803832771928522790) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 10000343173) (lf 3162407) (lf 8560172052492199690288) (lf 10000343173)) (node (lf 59926403964965) (lf 7822320290746845429784) (lf 59926403964965) (lf 59926403964965)) (node (lf 8486430125394151096454) (lf 1153037513016737812) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 6778560549) (lf 1153018270220419084) (lf 6778560549) (lf 6778560549))) (node (node (lf 43433863667727) (lf 3391829) (lf 8560226103384309628990) (lf 43433863667727)) (node (lf 11879678096) (lf 109963377180726) (lf 11879678096) (lf 11879678096)) (node (lf 113813078204559) (lf 1004407182454145074) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 6936714443421567451156) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283283) (lf 89619861667856) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292327) (lf 7516569640) (lf 12819292327) (lf 12819292327)) (node (lf 729159) (lf 747672307484426248) (lf 729159) (lf 729159)) (node (lf 2023655) (lf 792723701618835492) (lf 2023655) (lf 2023655))) (node (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 4228309023) (lf 1004392885984198664) (lf 4228309023) (lf 4228309023)) (node (lf 6510321741) (lf 7674701293364533772296) (lf 6510321741) (lf 6510321741)) (node (lf 141304358985967) (lf 9445588740936546369574) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11208351879) (lf 3309873) (lf 9445831940813982957616) (lf 11208351879)) (node (lf 103915728511141) (lf 139648580960286) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311039013061) (lf 1044957720103157796) (lf 119311039013061) (lf 119311039013061)) (node (lf 16577847527) (lf 107759387836428) (lf 16577847527) (lf 16577847527))) (node (node (lf 1187857) (lf 3539297) (lf 9445804930211334963268) (lf 1187857)) (node (lf 6863008549520194945170) (lf 112163608428616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412305) (lf 116011094081596) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 792714905525813268) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10268893319) (lf 13087637548) (lf 10268893319) (lf 10268893319)) (node (lf 33539064487963) (lf 102262098051118) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827015) (lf 7674512142180183867400) (lf 1827015) (lf 1827015)) (node (lf 2105561) (lf 7674701308757696561188) (lf 2105561) (lf 2105561))) (node (node (lf 810742502000967812) (lf 98965710602256) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 139650796044470) (lf 1153037512211431432) (lf 139650796044470) (lf 139650796044470)) (node (lf 1843423) (lf 1098953083654602760) (lf 1843423) (lf 1843423)) (node (lf 8658083937) (lf 9445804913718660546598) (lf 8658083937) (lf 8658083937))))) (node (node (node (node (lf 548875) (lf 3178761) (lf 1044928579286925354) (lf 548875)) (node (lf 57727112241161) (lf 8265060158517142978576) (lf 57727112241161) (lf 57727112241161)) (node (lf 46734412128261) (lf 950340894765252622) (lf 46734412128261) (lf 46734412128261)) (node (lf 876611) (lf 90167201529868) (lf 876611) (lf 876611))) (node (node (lf 110511187370117) (lf 3350935) (lf 7231979464182001549372) (lf 110511187370117)) (node (lf 34637770743823) (lf 113261241024556) (lf 34637770743823) (lf 34637770743823)) (node (lf 13893197963) (lf 1098994318696153126) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 6936723447322287325198) (lf 7315742763) (lf 7315742763))) (node (node (lf 114910844559503) (lf 3457393) (lf 9445831974898843418734) (lf 114910844559503)) (node (lf 12148170917) (lf 138552693194836) (lf 12148170917) (lf 12148170917)) (node (lf 114912724066449) (lf 116011630952516) (lf 114912724066449) (lf 114912724066449)) (node (lf 9224480056519836713138) (lf 9003056024455457079316) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959676955) (lf 15033172003) (lf 3959676955) (lf 3959676955)) (node (lf 9224227824150620029082) (lf 7822338320538517733428) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1777865) (lf 747672312182259720) (lf 1777865) (lf 1777865)) (node (lf 70926889558077) (lf 9445831934216913190948) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 7158066364012550996100) (lf 3227925) (lf 7674692308155511570480) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 113259898847256) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670170696942895236) (lf 950356288330924052) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1597603) (lf 1044928579017981964) (lf 1597603) (lf 1597603))) (node (node (lf 42334217674763) (lf 3490121) (lf 9445669817824467091516) (lf 42334217674763)) (node (lf 7583703087) (lf 17046683694) (lf 7583703087) (lf 7583703087)) (node (lf 120960038027460) (lf 1004406082808283184) (lf 120960038027460) (lf 120960038027460)) (node (lf 110016824881924623630630956) (lf 8781505941087655018510) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 9371765731446508404766) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 130856044576876) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16443547861) (lf 6494019616045590200356) (lf 16443547861) (lf 16443547861))) (node (node (lf 999903581552459918) (lf 107214597963822) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 139100906021037) (lf 9371954909019137376334) (lf 139100906021037) (lf 139100906021037)) (node (lf 1827019) (lf 7674647250169005228040) (lf 1827019) (lf 1827019)) (node (lf 1153060609606975708) (lf 8560090982201348735014) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 936845486764720176) (lf 13221666949)) (node (lf 33538393350181) (lf 94568603549726) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 1004396186398179364) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443547845) (lf 1153019369732063244) (lf 16443547845) (lf 16443547845))) (node (node (lf 87420906365067) (lf 3539285) (lf 1071961172301676606) (lf 87420906365067)) (node (lf 1466419) (lf 123157516910646) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 116010422992946) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 139654017630414) (lf 9445471637450629873684) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 117110136283269) (lf 878301993096364056) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 113257214492712) (lf 105015642841255) (lf 105015642841255)) (node (lf 974919) (lf 846751500762972168) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 7010564478907416199204) (lf 17114783975) (lf 17114783975))) (node (node (lf 1368227) (lf 116561319690324) (lf 1368227) (lf 1368227)) (node (lf 8523341855) (lf 950356287525617672) (lf 8523341855) (lf 8523341855)) (node (lf 8389369933) (lf 7674728314962298044424) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824383) (lf 9445615762534310641702) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 7305658333200028598407) (lf 3227955) (lf 8781496953679609561138) (lf 7305658333200028598407)) (node (lf 103365905588394) (lf 12214255656) (lf 103365905588394) (lf 103365905588394)) (node (lf 119310502109321) (lf 1098994318561935396) (lf 119310502109321) (lf 119310502109321)) (node (lf 15503777959) (lf 114356457701388) (lf 15503777959) (lf 15503777959))) (node (node (lf 44531361898509) (lf 3342691) (lf 9003056057440805912656) (lf 44531361898509)) (node (lf 8929061901273685835922) (lf 13422690376) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 44535388905489) (lf 1098994320172548156) (lf 44535388905489) (lf 44535388905489)) (node (lf 62129722499121) (lf 6936777493816350752788) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546503) (lf 12080930868) (lf 10671546503) (lf 10671546503)) (node (lf 94905178124558541550665770) (lf 927853678659469358) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1630359) (lf 6567779555349635563528) (lf 1630359) (lf 1630359)) (node (lf 8523849851) (lf 9445588739837034741796) (lf 8523849851) (lf 8523849851))) (node (node (lf 8412526040113556504708) (lf 112159850332176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1144019321196298398) (lf 122606552645644) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1843297) (lf 792711602964119564) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 7231916403891613597738) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 1204357) (lf 3326217) (lf 1098971775352274986) (lf 1204357)) (node (lf 57727649128457) (lf 1008885488885170192) (lf 57727649128457) (lf 57727649128457)) (node (lf 117111747322053) (lf 950357387439915022) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925349) (lf 792724797103849484) (lf 1925349) (lf 1925349))) (node (node (lf 900803497552822404) (lf 3473729) (lf 8781505966376422457404) (lf 900803497552822404)) (node (lf 61027123585063) (lf 138550008840236) (lf 61027123585063) (lf 61027123585063)) (node (lf 44535388872717) (lf 950362886877184042) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943787) (lf 6936741461720796839950) (lf 16040943787) (lf 16040943787))) (node (node (lf 114361021636750) (lf 3228021) (lf 114361021636750) (lf 114361021636750)) (node (lf 134702859460787) (lf 139653010145376) (lf 134702859460787) (lf 134702859460787)) (node (lf 941365585509941392) (lf 1153044113307729988) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 68727329169461) (lf 9445804903823055896596) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10671579275) (lf 917539) (lf 10671579275) (lf 10671579275)) (node (lf 1548349) (lf 8265060189303468556360) (lf 1548349) (lf 1548349)) (node (lf 1007709) (lf 7010528434717234380808) (lf 1007709) (lf 1007709)) (node (lf 68726792364093) (lf 765703203366191142) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 2483101701) (lf 3244321) (lf 9002857881465015205936) (lf 2483101701)) (node (lf 1053944578863022218) (lf 138548666662936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 6912860231) (lf 950363984912433172) (lf 6912860231) (lf 6912860231)) (node (lf 7852597349) (lf 801737494051029004) (lf 7852597349) (lf 7852597349))) (node (node (lf 81000834017446539126980612) (lf 3359055) (lf 9445777904215524180028) (lf 81000834017446539126980612)) (node (lf 7583703085) (lf 112162266251316) (lf 7583703085) (lf 7583703085)) (node (lf 100949364644900102929465414) (lf 116010288775216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826572574799) (lf 9003056021156922195982) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 3408255) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437260579116744491030) (lf 927828392173748254) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307415701) (lf 140752454680684) (lf 119311307415701) (lf 119311307415701)) (node (lf 139104664461493) (lf 9002776810074652622884) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6509813785) (lf 139651063988270) (lf 6509813785) (lf 6509813785)) (node (lf 138551150198956) (lf 1144037459111051360) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056403) (lf 7010609499510527197192) (lf 2056403) (lf 2056403)) (node (lf 1139548161054572732) (lf 7231970444888118886438) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1006706695) (lf 3260715) (lf 1044931877821808688) (lf 1006706695)) (node (lf 59927477755949) (lf 102265185058846) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877768) (lf 1004400584444756004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1892455) (lf 103361341259788) (lf 1892455) (lf 1892455))) (node (node (lf 113810124972175) (lf 3391835) (lf 9445831948510564352062) (lf 113810124972175)) (node (lf 63225878470707) (lf 109963645616186) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523156041) (lf 1099000916571226162) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946257) (lf 6494019607249497178132) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7822230218758660702340) (lf 1008913529116033048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1499317) (lf 7527082324569524437036) (lf 1499317) (lf 1499317)) (node (lf 1777875) (lf 1098953083653816328) (lf 1777875) (lf 1777875)) (node (lf 2105591) (lf 9445534696641506197540) (lf 2105591) (lf 2105591))) (node (node (lf 29140078370853) (lf 139651063988336) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705583) (lf 950363984107126792) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832804045) (lf 8781587002582412951560) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099197104318) (lf 9445669805729839185958) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 40134926082057) (lf 3506485) (lf 8560145031993947045938) (lf 40134926082057)) (node (lf 34637904994347) (lf 13825065000) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769540) (lf 950352991003951142) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129454227529) (lf 1099005860212703244) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3288473615) (lf 3342697) (lf 1153035862406955088) (lf 3288473615)) (node (lf 64325524299827) (lf 116561923440716) (lf 64325524299827) (lf 64325524299827)) (node (lf 62128917192777) (lf 950367286265937982) (lf 62128917192777) (lf 62128917192777)) (node (lf 111225898279995991999184976) (lf 8560136008302017871892) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1253401) (lf 12483584058) (lf 1253401) (lf 1253401)) (node (lf 105016045559979) (lf 1008919572671741998) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385289) (lf 8560027915313891016712) (lf 5973385289) (lf 5973385289)) (node (lf 16980599027) (lf 936838889694953508) (lf 16980599027) (lf 16980599027))) (node (node (lf 88859811084653856798556166) (lf 9664593936) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 516145) (lf 122607358050316) (lf 516145) (lf 516145)) (node (lf 9445746397716005191888) (lf 792714901499052044) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 17249050849) (lf 6936777505910978658346) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1204359) (lf 3260685) (lf 6936777509209513541680) (lf 1204359)) (node (lf 1400875) (lf 10200875032) (lf 1400875) (lf 1400875)) (node (lf 117111478853765) (lf 950367283044712462) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925351) (lf 91266713174028) (lf 1925351) (lf 1925351))) (node (node (lf 1006739467) (lf 3178821) (lf 8560172059089269456956) (lf 1006739467)) (node (lf 91277957943850287122169870) (lf 12482723886) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344827885064449117683724) (lf 950373881993625642) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930667) (lf 9445525677347623534606) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3422724115) (lf 3449251) (lf 3422724115) (lf 3422724115)) (node (lf 12685058213) (lf 86864505929758) (lf 12685058213) (lf 12685058213)) (node (lf 696403) (lf 1098994321514725456) (lf 696403) (lf 696403)) (node (lf 16980549875) (lf 6936723459416915230756) (lf 16980549875) (lf 16980549875))) (node (node (lf 837756402512576650) (lf 16912769148) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723570860085) (lf 8265069198701746569292) (lf 68723570860085) (lf 68723570860085)) (node (lf 1007643) (lf 7010555456314998652936) (lf 1007643) (lf 1007643)) (node (lf 114852675792889672121417788) (lf 7674638259462424887334) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4630618117) (lf 3227941) (lf 8781505959779352690736) (lf 4630618117)) (node (lf 26941055131661) (lf 774702701878804504) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512007) (lf 1044951121959649300) (lf 13490512007) (lf 13490512007)) (node (lf 7315693637) (lf 1044931877552914444) (lf 7315693637) (lf 7315693637))) (node (node (lf 1171471) (lf 3490127) (lf 9003083068043453907004) (lf 1171471)) (node (lf 62125695639569) (lf 12080513076) (lf 62125695639569) (lf 62125695639569)) (node (lf 100949364644899552838074382) (lf 1153037514895786032) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110621361578709332567834670) (lf 9445804900524521013262) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10182981059645083369476) (lf 3539327) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819292339) (lf 918828887084204072) (lf 12819292339) (lf 12819292339)) (node (lf 8117540287063797563540) (lf 1153055659186454644) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523800631) (lf 7010555471708161441828) (lf 8523800631) (lf 8523800631))) (node (node (lf 794649) (lf 918841538850160698) (lf 794649) (lf 794649)) (node (lf 4228341807) (lf 122604673400840) (lf 4228341807) (lf 4228341807)) (node (lf 2056347) (lf 846751503984590856) (lf 2056347) (lf 2056347)) (node (lf 115457138711704186634616894) (lf 8781496947082539794470) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 1071953475720282160) (lf 10134560903)) (node (lf 59926403915789) (lf 116558836432926) (lf 59926403915789) (lf 59926403915789)) (node (lf 110514274869385) (lf 1004407181514620964) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040927463) (lf 1044939574134423564) (lf 16040927463) (lf 16040927463))) (node (node (lf 927820697673220230) (lf 3440993) (lf 9445777908613570691140) (lf 927820697673220230)) (node (lf 92487031319405306755432466) (lf 123157785346106) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412361) (lf 1004407183125233724) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 6567833605142233874452) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691175955) (lf 10940039198) (lf 3691175955) (lf 3691175955)) (node (lf 1531963) (lf 9372080991117006307372) (lf 1531963) (lf 1531963)) (node (lf 1777815) (lf 6936615357632695353352) (lf 1777815) (lf 1777815)) (node (lf 16443580633) (lf 846766897147379748) (lf 16443580633) (lf 16443580633))) (node (node (lf 88255274414894044026257412) (lf 86871082516496) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 140200551866551) (lf 1044957718224109576) (lf 140200551866551) (lf 140200551866551)) (node (lf 794719) (lf 8781695088973470040072) (lf 794719) (lf 794719)) (node (lf 70927023841393) (lf 9445777892120896274470) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 79791760605869319544422404) (lf 3473719) (lf 7674728338052042227762) (lf 79791760605869319544422404)) (node (lf 26941189316623) (lf 16912449576) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769480) (lf 950363986120392742) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13282160193960349040680) (lf 140746079174668) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 3288473613) (lf 3309933) (lf 1099005860212736104) (lf 3288473613)) (node (lf 33538661720085) (lf 139651667968076) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901283135817486237712) (lf 122608298065982) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 111225898279995991730552880) (lf 8560145015501272629268) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10268893333) (lf 13690830883) (lf 10268893333) (lf 10268893333)) (node (lf 103916399648923) (lf 1144030862041055278) (lf 103916399648923) (lf 103916399648923)) (node (lf 5973286937) (lf 9445471630853560107016) (lf 5973286937) (lf 5973286937)) (node (lf 17114816747) (lf 1044925280752042020) (lf 17114816747) (lf 17114816747))) (node (node (lf 126455045701766) (lf 6346391609265000529936) (lf 126455045701766) (lf 126455045701766)) (node (lf 1056817) (lf 116011227922444) (lf 1056817) (lf 1056817)) (node (lf 1153045214564909264) (lf 1153002877057400844) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3195139) (lf 7231970447087142141994) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 90119) (lf 3318163) (lf 9445579735936314867754) (lf 90119)) (node (lf 57727112241189) (lf 810727105280507920) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663171) (lf 14160855052) (lf 1663171) (lf 1663171)) (node (lf 876647) (lf 846766893925957644) (lf 876647) (lf 876647))) (node (node (lf 110511187370119) (lf 3522875) (lf 1153019369732538418) (lf 110511187370119)) (node (lf 34637770743847) (lf 102266124582956) (lf 34637770743847) (lf 34637770743847)) (node (lf 15772262603) (lf 1044957720237375526) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 6936714440123032567822) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219409) (lf 3375473) (lf 1099009158747635820) (lf 5436219409)) (node (lf 11363716799950764785684) (lf 139651802185806) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 114912858284177) (lf 1153044112905076798) (lf 114912858284177) (lf 114912858284177)) (node (lf 16443662515) (lf 936830093601931284) (lf 16443662515) (lf 16443662515))) (node (node (lf 14563877001) (lf 13826023502) (lf 14563877001) (lf 14563877001)) (node (lf 138001260109995) (lf 139646433361966) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 7010510420318724866056) (lf 15101272265) (lf 15101272265)) (node (lf 2072701) (lf 1098968476817391652) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1597579) (lf 3326223) (lf 9445534703238575964208) (lf 1597579)) (node (lf 90068884532266470469812234) (lf 102264782405656) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172896167502018) (lf 950349691261059092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925315) (lf 846770192460890124) (lf 1925315) (lf 1925315))) (node (node (lf 11476885643) (lf 3342661) (lf 936852083834486844) (lf 11476885643)) (node (lf 3288719401) (lf 15033172014) (lf 3288719401) (lf 3288719401)) (node (lf 990906280989769924) (lf 950357389721616432) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 62129722466349) (lf 846754802519474190) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 103915996881045) (lf 1134993975837835294) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728659) (lf 1099005866588143720) (lf 1728659) (lf 1728659)) (node (lf 16980549861) (lf 8781397866791225835556) (lf 16980549861) (lf 16980549861))) (node (node (lf 105014031999119) (lf 4496670760) (lf 105014031999119) (lf 105014031999119)) (node (lf 11658900734477227950124) (lf 954876378217087054) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2056413) (lf 9002803816279254106120) (lf 2056413) (lf 2056413)) (node (lf 141304224719069) (lf 9445525690541763067942) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 11074084997) (lf 3211559) (lf 882802291236175920) (lf 11074084997)) (node (lf 33538124898317) (lf 900803495874592792) (lf 33538124898317) (lf 33538124898317)) (node (lf 1646665) (lf 950350791846445092) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 855781789896425484) (lf 16443580645) (lf 16443580645))) (node (node (lf 81604190059559036492267526) (lf 3424597) (lf 9002947961154144174142) (lf 81604190059559036492267526)) (node (lf 11879678096) (lf 112162400469046) (lf 11879678096) (lf 11879678096)) (node (lf 131405532684431) (lf 950367285460631602) (lf 131405532684431) (lf 131405532684431)) (node (lf 139654017663206) (lf 7010501419716539875348) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 99516071190661) (lf 10939990040) (lf 99516071190661) (lf 99516071190661)) (node (lf 12819292311) (lf 139646432821288) (lf 12819292311) (lf 12819292311)) (node (lf 974937) (lf 765686706262343688) (lf 974937) (lf 974937)) (node (lf 2023607) (lf 9002803831672416895012) (lf 2023607) (lf 2023607))) (node (node (lf 352291) (lf 112163273179212) (lf 352291) (lf 352291)) (node (lf 8523341879) (lf 950350789967396872) (lf 8523341879) (lf 8523341879)) (node (lf 8389402717) (lf 8560145008904202862600) (lf 8389402717) (lf 8389402717)) (node (lf 141304358985919) (lf 7674728331454972461094) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13355835527) (lf 3326257) (lf 7010609522600271380530) (lf 13355835527)) (node (lf 846773498580123812) (lf 11543085096) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 128107132035269) (lf 116009483468836) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911047) (lf 1098986069003108364) (lf 16040911047) (lf 16040911047))) (node (node (lf 9346855575561) (lf 3162467) (lf 9445831951809099235396) (lf 9346855575561)) (node (lf 8929061901273753084066) (lf 113263120072776) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434513) (lf 122608163848252) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129722695729) (lf 8781442893991406600212) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12282175639) (lf 1335342) (lf 12282175639) (lf 12282175639)) (node (lf 67624059232307) (lf 1135009369000722478) (lf 67624059232307) (lf 67624059232307)) (node (lf 2023647) (lf 666607518889443336) (lf 2023647) (lf 2023647)) (node (lf 1908953) (lf 8560145024297365651492) (lf 1908953) (lf 1908953))) (node (node (lf 1026919682631049378) (lf 100065222246416) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1144019321196298398) (lf 1153044109281198088) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1827023) (lf 1152996279988355080) (lf 1827023) (lf 1827023)) (node (lf 70926889525345) (lf 9445831935316424818726) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 9003056036550084984874) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 918813496337596432) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681079912863791333380) (lf 950349690858405902) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942147) (lf 1098968476816801804) (lf 942147) (lf 942147))) (node (node (lf 110511187435657) (lf 3375425) (lf 7674701321951836094524) (lf 110511187435657)) (node (lf 61027123585067) (lf 116559775957036) (lf 61027123585067) (lf 61027123585067)) (node (lf 8634004080183119200394) (lf 1153037514224697382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960491) (lf 7010510423617259749390) (lf 7449960491) (lf 7449960491))) (node (node (lf 114910844559497) (lf 3482023) (lf 114910844559497) (lf 114910844559497)) (node (lf 12148170901) (lf 139652204838996) (lf 12148170901) (lf 12148170901)) (node (lf 123709085556881) (lf 1071972722945146948) (lf 123709085556881) (lf 123709085556881)) (node (lf 2007157) (lf 9445777882225291624468) (lf 2007157) (lf 2007157))) (node (node (lf 3959644179) (lf 15033720928) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150619963546) (lf 1008905280094470196) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 8781397851398063046664) (lf 14564270233) (lf 14564270233)) (node (lf 70926889492541) (lf 6494019617145101828134) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1089541) (lf 3277077) (lf 8560136023695180660784) (lf 1089541)) (node (lf 1053944578930204834) (lf 116558433779736) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 8412670172895966150788) (lf 1004399483859370004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8929278100447367282850) (lf 93465736462348) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 3375437) (lf 1044938474891575356) (lf 42334217707533)) (node (lf 62125695688721) (lf 100067638165556) (lf 62125695688721) (lf 62125695688721)) (node (lf 120960239378628) (lf 950367285326413872) (lf 120960239378628) (lf 120960239378628)) (node (lf 110016382146554406048989228) (lf 9445588727742406836238) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 9002857884217955877012) (lf 9371783745845017919518) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 102762089264516544363790356) (lf 134154579509356) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 6567806592340562624548) (lf 16443547829) (lf 16443547829))) (node (node (lf 999903581552427150) (lf 112163272884270) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 139100905971885) (lf 1135020364117442638) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056415) (lf 8560090965708674318344) (lf 2056415) (lf 2056415)) (node (lf 1153060609606975676) (lf 801732000385220646) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 13221798021) (lf 3424553) (lf 8781587024572645507120) (lf 13221798021)) (node (lf 26941055082509) (lf 10603577374) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 950356289404665892) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443547813) (lf 882808885621522444) (lf 16443547813) (lf 16443547813))) (node (node (lf 113809185431691) (lf 3424599) (lf 1098982770468552766) (lf 113809185431691)) (node (lf 32439284441139) (lf 12214730806) (lf 32439284441139) (lf 32439284441139)) (node (lf 8781650092566125265038) (lf 122607492759602) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144045712696983758) (lf 6936723450620822208532) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 810731505810817156) (lf 878304192119652376) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015642742935) (lf 123152819290152) (lf 105015642742935) (lf 105015642742935)) (node (lf 581655) (lf 936823494652559368) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 8560090981101837107236) (lf 17114783927) (lf 17114783927))) (node (node (lf 1400995) (lf 1144030866671910996) (lf 1400995) (lf 1400995)) (node (lf 34638576148527) (lf 1004399483054063624) (lf 34638576148527) (lf 34638576148527)) (node (lf 15101305045) (lf 882780301003620360) (lf 15101305045) (lf 15101305045)) (node (lf 140204310388927) (lf 8560226090190170095654) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1122313) (lf 3309875) (lf 9002857882564526833714) (lf 1122313)) (node (lf 103365704237220) (lf 12482723880) (lf 103365704237220) (lf 103365704237220)) (node (lf 128106595131529) (lf 1099000915631702052) (lf 128106595131529) (lf 128106595131529)) (node (lf 9076870068535266164902) (lf 1153035862406725644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1140973577) (lf 3211625) (lf 9445777915210640457808) (lf 1140973577)) (node (lf 1482805) (lf 138551887888456) (lf 1482805) (lf 1482805)) (node (lf 62128917192781) (lf 1099000917242314812) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084153425) (lf 7010564470111323176980) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 12282224791) (lf 13087703092) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558541550665754) (lf 1008918473160097838) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023575) (lf 6936714436824497684488) (lf 2023575) (lf 2023575)) (node (lf 8389615675) (lf 7674728330355460833316) (lf 8389615675) (lf 8389615675))) (node (node (lf 30239724216359) (lf 113259361976336) (lf 30239724216359) (lf 30239724216359)) (node (lf 4228358193) (lf 116009617113100) (lf 4228358193) (lf 4228358193)) (node (lf 8657838161) (lf 1044913185854963724) (lf 8657838161) (lf 8657838161)) (node (lf 17249067261) (lf 792727000153718826) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 1335429) (lf 3178765) (lf 1153014971686027306) (lf 1335429)) (node (lf 10920688686960707141640) (lf 9298167898639304491024) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 125907840344261) (lf 950362884998135822) (lf 125907840344261) (lf 125907840344261)) (node (lf 1990885) (lf 846767993437601804) (lf 1990885) (lf 1990885))) (node (node (lf 900803498022609030) (lf 3506497) (lf 9002866895261339729980) (lf 900803498022609030)) (node (lf 61026049777679) (lf 139649520484396) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 950363986388828202) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846250155) (lf 6936768483318561112078) (lf 16846250155) (lf 16846250155))) (node (node (lf 936845489248256136) (lf 3277173) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 99517816152213) (lf 16912449648) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008921229322190992) (lf 1044951125986181200) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13724936101522781798452) (lf 9445831925420820168724) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 12550660251) (lf 1335408) (lf 12550660251) (lf 12550660251)) (node (lf 4094124085) (lf 918844282663174216) (lf 4094124085) (lf 4094124085)) (node (lf 680011) (lf 7674611221371986198536) (lf 680011) (lf 680011)) (node (lf 114852675792889672658419804) (lf 9002776811174164250662) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 4630585349) (lf 3277089) (lf 9445579739234849751088) (lf 4630585349)) (node (lf 1417261) (lf 139648178307096) (lf 1417261) (lf 1417261)) (node (lf 5302181895) (lf 1004407180440879124) (lf 5302181895) (lf 5302181895)) (node (lf 7047258181) (lf 846773490995822604) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270329483274) (lf 3408207) (lf 1071960072790048828) (lf 9887797121270329483274)) (node (lf 62125695672337) (lf 113261777895476) (lf 62125695672337) (lf 62125695672337)) (node (lf 100948774286038799349235726) (lf 122607358541872) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574767) (lf 9445777878926756741134) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 10182836929063844724740) (lf 3441023) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11437512784544503578662) (lf 1008893185466564638) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 121510330671253) (lf 1099009165123027054) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664330421) (lf 9445498667844487168036) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 253969) (lf 918841538581725238) (lf 253969) (lf 253969)) (node (lf 138551150149804) (lf 9372081019704308629600) (lf 138551150149804) (lf 138551150149804)) (node (lf 1728667) (lf 7231970428395444469768) (lf 1728667) (lf 1728667)) (node (lf 1153060609204125884) (lf 7674692302657953431590) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 2617319431) (lf 3309867) (lf 8781695110963702595632) (lf 2617319431)) (node (lf 59926672416781) (lf 109961766567966) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485861384) (lf 950362886474530852) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449944167) (lf 1071960072789655564) (lf 7449944167) (lf 7449944167))) (node (node (lf 113810124955787) (lf 3318163) (lf 936856481880997956) (lf 113810124955787)) (node (lf 92484965266054652776169490) (lf 112162668904506) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750412365) (lf 1153037515030003762) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946225) (lf 6936741465019331723284) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087049461892) (lf 107212585173016) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1499289) (lf 7527172396562072010796) (lf 1499289) (lf 1499289)) (node (lf 1827033) (lf 6051171642093026263048) (lf 1827033) (lf 1827033)) (node (lf 2023657) (lf 7010609514903689986084) (lf 2023657) (lf 2023657))) (node (node (lf 88253503491431971867082756) (lf 1144052856904466556) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 950367282642059272) (lf 69823216672815) (lf 69823216672815)) (node (lf 16980353237) (lf 9002947931467330224136) (lf 16980353237) (lf 16980353237)) (node (lf 9445881518900173848766) (lf 1044926380263669798) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 79790579942186610048679940) (lf 3359031) (lf 855781792983531570) (lf 79790579942186610048679940)) (node (lf 26941189349391) (lf 14227767336) (lf 26941189349391) (lf 26941189349391)) (node (lf 7969930299079227113608) (lf 950356289538883622) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129454227497) (lf 1153049056546455564) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1140957193) (lf 3178861) (lf 9445804936808404729936) (lf 1140957193)) (node (lf 29140480991253) (lf 123158993305676) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750363153) (lf 950373883335802942) (lf 53331750363153) (lf 53331750363153)) (node (lf 111225898279995991999184944) (lf 846758101054357524) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 1677893641) (lf 13087752250) (lf 1677893641) (lf 1677893641)) (node (lf 105016045559963) (lf 113257214492718) (lf 105016045559963) (lf 105016045559963)) (node (lf 5973385241) (lf 738665112927502344) (lf 5973385241) (lf 5973385241)) (node (lf 16980599019) (lf 8781587017975575740452) (lf 16980599019) (lf 16980599019))) (node (node (lf 88859811120682653817520134) (lf 138548129792016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1056831) (lf 116010422517772) (lf 1056831) (lf 1056831)) (node (lf 1013431976714764496) (lf 846758097832804364) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 141304291885280) (lf 801734199408476202) (lf 141304291885280) (lf 141304291885280))))) (node (node (node (node (lf 1335431) (lf 3293453) (lf 7010564485504485965872) (lf 1335431)) (node (lf 32438747504683) (lf 94568200896536) (lf 32438747504683) (lf 32438747504683)) (node (lf 125908377247941) (lf 116008007073806) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990887) (lf 1098969576328445964) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3195205) (lf 882808888305942588) (lf 2885787659)) (node (lf 91277957943850287122137102) (lf 13422362670) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 1044951123436044330) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792478797) (lf 6936777490517815869454) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 82814444134824463330082835) (lf 3187075) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685058197) (lf 819741997224280094) (lf 12685058197) (lf 12685058197)) (node (lf 679955) (lf 1153037517043269712) (lf 679955) (lf 679955)) (node (lf 16443662549) (lf 7010510435711887654948) (lf 16443662549) (lf 16443662549))) (node (node (lf 1302559) (lf 16912449603) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 927853680941187148) (lf 68723570860077) (lf 68723570860077)) (node (lf 104576584825608356753915930) (lf 7674638242969750470664) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 114852675792886373586534460) (lf 8560081975002093977638) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 9002866888664269963312) (lf 2483200005)) (node (lf 59926672416811) (lf 774702706307989528) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503843527) (lf 116008409726996) (lf 15503843527) (lf 15503843527)) (node (lf 7315693605) (lf 96764271394828) (lf 7315693605) (lf 7315693605))) (node (node (lf 43433863553039) (lf 3539279) (lf 9445804925813288452156) (lf 43433863553039)) (node (lf 7583703057) (lf 138550545711156) (lf 7583703057) (lf 7583703057)) (node (lf 131405666967751) (lf 950362887414054962) (lf 131405666967751) (lf 131405666967751)) (node (lf 110620845065368920025317422) (lf 6125057704176870785044) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981059645284720644) (lf 10939924496) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12282388647) (lf 100059182383144) (lf 12282388647) (lf 12282388647)) (node (lf 9003002018649834406036) (lf 1153055659991761012) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986798647) (lf 7231916400593078714404) (lf 7986798647) (lf 7986798647))) (node (node (lf 794641) (lf 1008913531397734458) (lf 794641) (lf 794641)) (node (lf 4228341791) (lf 950337595827666952) (lf 4228341791) (lf 4228341791)) (node (lf 9224371956932425629850) (lf 8781496930589865377800) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 115457138711704186097745982) (lf 9002857875967457067046) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11208302727) (lf 3522863) (lf 1098975073887158320) (lf 11208302727)) (node (lf 59927477723149) (lf 123155906297886) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035271) (lf 950367284521107492) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 104460852903948) (lf 16577798375) (lf 16577798375))) (node (node (lf 927828394321764490) (lf 3473761) (lf 1071964470836559940) (lf 927828394321764490)) (node (lf 102816619602099) (lf 12483166266) (lf 102816619602099) (lf 102816619602099)) (node (lf 62127843434569) (lf 950367286131720252) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926084202545) (lf 6936768486617095995412) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 3691241495) (lf 13087522846) (lf 3691241495) (lf 3691241495)) (node (lf 34638710399027) (lf 837769590141796398) (lf 34638710399027) (lf 34638710399027)) (node (lf 1728711) (lf 7674485120582419595272) (lf 1728711) (lf 1728711)) (node (lf 2007273) (lf 8781496945983028166692) (lf 2007273) (lf 2007273))) (node (node (lf 99517413499013) (lf 9664004112) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200551866527) (lf 116007604420616) (lf 140200551866527) (lf 140200551866527)) (node (lf 778319) (lf 9003056017858387312648) (lf 778319) (lf 778319)) (node (lf 8658083965) (lf 1071947978162143270) (lf 8658083965) (lf 8658083965)))) (node (node (node (lf 79791760605869320014209030) (lf 3522871) (lf 882803390747803698) (lf 79791760605869320014209030)) (node (lf 61026184060967) (lf 17046683688) (lf 61026184060967) (lf 61026184060967)) (node (lf 8560262142083443753096) (lf 1004407181648838694) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 108807456308923179341512744) (lf 1153052355081388044) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5435957261) (lf 3342701) (lf 1153049056546488424) (lf 5435957261)) (node (lf 64325524299813) (lf 116562057658446) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 1071972722542493758) (lf 114912858317001) (lf 114912858317001)) (node (lf 111225898279994892218925104) (lf 9002866873271107174420) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10268893321) (lf 13691543628) (lf 10268893321) (lf 10268893321)) (node (lf 103916399583387) (lf 123152819290158) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101272277) (lf 6272640657369000624136) (lf 15101272277) (lf 15101272277)) (node (lf 17114816699) (lf 8781695104366632828964) (lf 17114816699) (lf 17114816699))) (node (node (lf 1035927981061849222) (lf 6715389541134645952528) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441222253663977520) (lf 122608297689100) (lf 1441222253663977520) (lf 1441222253663977520)) (node (lf 843877) (lf 747687700647411724) (lf 843877) (lf 843877)) (node (lf 3227907) (lf 8560136020396645777450) (lf 3227907) (lf 3227907)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 9445588743135569625130) (lf 155655)) (node (lf 26940786663433) (lf 7527172381168909221904) (lf 26940786663433) (lf 26940786663433)) (node (lf 1613893) (lf 134154579509260) (lf 1613893) (lf 1613893)) (node (lf 843843) (lf 936838887815544844) (lf 843843) (lf 843843))) (node (node (lf 84122371432581) (lf 3178813) (lf 9445804920315730313266) (lf 84122371432581)) (node (lf 25841409253391) (lf 109962706092076) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980235) (lf 116009617686566) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 8560027918612425900046) (lf 1925227) (lf 1925227))) (node (node (lf 97316511015049) (lf 3408241) (lf 1153052355081388140) (lf 97316511015049)) (node (lf 93091568025196665124454420) (lf 123159530176596) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085573265) (lf 950373883738456132) (lf 123709085573265) (lf 123709085573265)) (node (lf 16577880243) (lf 9445669795834234535956) (lf 16577880243) (lf 16577880243))) (node (node (lf 972861642219094152) (lf 14228414548) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 7010609527555859234970) (lf 1144052852273938478) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843417) (lf 7674593206973476683784) (lf 1843417) (lf 1843417)) (node (lf 68727732084797) (lf 1153011673151143972) (lf 68727732084797) (lf 68727732084797)))) (node (node (node (lf 1335443) (lf 3490067) (lf 7010609521500759752752) (lf 1335443)) (node (lf 102815948431499) (lf 109961363914776) (lf 102815948431499) (lf 102815948431499)) (node (lf 7822338331541218279556) (lf 950350790772703252) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925283) (lf 855777391849848844) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3375433) (lf 8781587031169715273788) (lf 13624500363)) (node (lf 62125695688745) (lf 917550) (lf 62125695688745) (lf 62125695688745)) (node (lf 114362968260804) (lf 1004400585250062384) (lf 114362968260804) (lf 114362968260804)) (node (lf 68726792429645) (lf 8781496933888400261134) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 12013723795) (lf 3441021) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 1144001175226794014) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 1153049062116687976) (lf 1744981) (lf 1744981)) (node (lf 16980549845) (lf 9002758795676143108132) (lf 16980549845) (lf 16980549845))) (node (node (lf 999886538786652302) (lf 107214866432040) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 103916399665325) (lf 9371900865823608832078) (lf 103916399665325) (lf 103916399665325)) (node (lf 1810587) (lf 9445525674049088651272) (lf 1810587) (lf 1810587)) (node (lf 141304224719037) (lf 6936777503711955402790) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13221568645) (lf 3227943) (lf 9445615768031868780592) (lf 13221568645)) (node (lf 59927477723179) (lf 918817894384107544) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874309) (lf 1004393987374891044) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241477) (lf 1044932977064558604) (lf 15638241477) (lf 15638241477))) (node (node (lf 81605370651179753903570950) (lf 3473749) (lf 9003056047545201262654) (lf 81605370651179753903570950)) (node (lf 1450128) (lf 113261912113206) (lf 1450128) (lf 1450128)) (node (lf 8781650092566125297862) (lf 950373882530496562) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407344877774) (lf 8560027921910960783380) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 117108257235077) (lf 13087473688) (lf 117108257235077) (lf 117108257235077)) (node (lf 12282290327) (lf 954873077803057192) (lf 12282290327) (lf 12282290327)) (node (lf 729111) (lf 792708304429219848) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 9445525689442251440164) (lf 17114783987) (lf 17114783987))) (node (node (lf 417827) (lf 1135019269370642508) (lf 417827) (lf 417827)) (node (lf 4228243487) (lf 1004393985495842824) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 855758703239348232) (lf 6241820749) (lf 6241820749)) (node (lf 141304358953151) (lf 8560172046994641551398) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 11208417415) (lf 3162419) (lf 7674692309255023198258) (lf 11208417415)) (node (lf 846773498580123812) (lf 376872) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912455598217) (lf 122606553235492) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040911015) (lf 1153029265336860684) (lf 16040911015) (lf 16040911015))) (node (node (lf 1140973581) (lf 3228003) (lf 1044949470007853136) (lf 1140973581)) (node (lf 8929043885775664726162) (lf 116561655005256) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 1071972722408276028) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084186193) (lf 9002803822876323872788) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10671546515) (lf 548910) (lf 10671546515) (lf 10671546515)) (node (lf 34638576115755) (lf 1144016568389681198) (lf 34638576115755) (lf 34638576115755)) (node (lf 1826967) (lf 6125057697579801018376) (lf 1826967) (lf 1826967)) (node (lf 1153056760913527000) (lf 855774096402137124) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 1026915284114751620) (lf 102264245534736) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 139650796044446) (lf 116008409006092) (lf 139650796044446) (lf 139650796044446)) (node (lf 2089183) (lf 9445804897225986129928) (lf 2089183) (lf 2089183)) (node (lf 8658067569) (lf 6567833617236861780010) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 9445777894319919530026) (lf 1106053)) (node (lf 57727649128485) (lf 8265069165716397735952) (lf 57727649128485) (lf 57727649128485)) (node (lf 97926681115941660810297348) (lf 950350790370050062) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 106994141370981130044981282) (lf 1153011673150554124) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 684626317392527492) (lf 3408193) (lf 8560145037491505184828) (lf 684626317392527492)) (node (lf 61026049810447) (lf 123156845821996) (lf 61026049810447) (lf 61026049810447)) (node (lf 1679437) (lf 950356289807319082) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 8560036925811680657422) (lf 16846282987) (lf 16846282987))) (node (node (lf 96766755192968) (lf 3506545) (lf 96766755192968) (lf 96766755192968)) (node (lf 16443154611) (lf 15033303136) (lf 16443154611) (lf 16443154611)) (node (lf 123709085524113) (lf 1098994320709419076) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727329415253) (lf 1071938082557493268) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3959644171) (lf 15033172035) (lf 3959644171) (lf 3959644171)) (node (lf 9224218816401005428890) (lf 9371783759039157452854) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1777817) (lf 9445480638052814864392) (lf 1777817) (lf 1777817)) (node (lf 68727329366077) (lf 6936741474914936373286) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 872488965) (lf 3293461) (lf 846773494217146416) (lf 872488965)) (node (lf 1053936882281627786) (lf 123155503644696) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1630279) (lf 950357387842568212) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1098971775351734284) (lf 1876069) (lf 1876069))) (node (node (lf 9887652990688889487364) (lf 3391821) (lf 8781695117560772362300) (lf 9887652990688889487364)) (node (lf 3288703017) (lf 102266661453876) (lf 3288703017) (lf 3288703017)) (node (lf 1695823) (lf 1044951123838697520) (lf 1695823) (lf 1695823)) (node (lf 110016824868412175078228012) (lf 882783599538503694) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 46732801122323) (lf 3359103) (lf 46732801122323) (lf 46732801122323)) (node (lf 1499191) (lf 900806794409476126) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 134155384815724) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443416757) (lf 6936741473815424745508) (lf 16443416757) (lf 16443416757))) (node (node (lf 8191210140077751713934) (lf 13087146030) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 103916332548268) (lf 1144030862041284692) (lf 103916332548268) (lf 103916332548268)) (node (lf 1826971) (lf 801715507710803976) (lf 1826971) (lf 1826971)) (node (lf 9445872513900345000124) (lf 9445534697741017825318) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 882795696851320965) (lf 3162411) (lf 9002947953457562779696) (lf 882795696851320965)) (node (lf 59926672416805) (lf 98966650126366) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 1004399484933111844) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15369543845) (lf 936852081955274764) (lf 15369543845) (lf 15369543845))) (node (node (lf 87420906365063) (lf 3490135) (lf 1153025966802305086) (lf 87420906365063)) (node (lf 32439150206995) (lf 138550679928886) (lf 32439150206995) (lf 32439150206995)) (node (lf 8781650092016033906830) (lf 1071972721737187378) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129856946281) (lf 7010510426915794632724) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954846693886673028) (lf 918841536568459288) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 138546787516456) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 974871) (lf 1044909887320064008) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 801730900873592868) (lf 16577781943) (lf 16577781943))) (node (node (lf 1466531) (lf 1135030264486920288) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 950357387037261832) (lf 34638576148511) (lf 34638576148511)) (node (lf 15101305037) (lf 8560226073697495678984) (lf 15101305037) (lf 15101305037)) (node (lf 9445881521099734106334) (lf 936839989206581286) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 22541666230281) (lf 3375413) (lf 9445579740334361378866) (lf 22541666230281)) (node (lf 103365905588388) (lf 13422362664) (lf 103365905588388) (lf 103365905588388)) (node (lf 128107668971721) (lf 1153037514090479652) (lf 128107668971721) (lf 128107668971721)) (node (lf 1908841) (lf 127550597431308) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 3228009) (lf 1071971067906326608) (lf 26939175854089)) (node (lf 33538661834789) (lf 139651399532616) (lf 33538661834789) (lf 33538661834789)) (node (lf 53331750395921) (lf 1153037515701092412) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084153393) (lf 9002812830075578630164) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 12282159239) (lf 12215148598) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 112157702848558) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9076798002143725928598) (lf 7010501413119470108680) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 882795694166409252) (lf 8523833403) (lf 8523833403))) (node (node (lf 56628540203047) (lf 116557896908816) (lf 56628540203047) (lf 56628540203047)) (node (lf 516157) (lf 116009885581324) (lf 516157) (lf 516157)) (node (lf 106390194929471084095537232) (lf 738671705165299724) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 141304359002337) (lf 9002803834970951778346) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 9445804915917683802154) (lf 1597573)) (node (lf 10920940892388331929636) (lf 1134986279256981520) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 112713432342661) (lf 950363984509779982) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876163) (lf 936839987327189004) (lf 1876163) (lf 1876163))) (node (node (lf 900803498022609028) (lf 3522881) (lf 9445588753031174275132) (lf 900803498022609028)) (node (lf 61027123585039) (lf 12080021550) (lf 61027123585039) (lf 61027123585039)) (node (lf 59928551661581) (lf 1004407181917274154) (lf 59928551661581) (lf 59928551661581)) (node (lf 15772246187) (lf 8560081961807954444302) (lf 15772246187) (lf 15772246187))) (node (node (lf 114361021636744) (lf 3309941) (lf 114361021636744) (lf 114361021636744)) (node (lf 134702322573477) (lf 17046683760) (lf 134702322573477) (lf 134702322573477)) (node (lf 1008921229322158224) (lf 116012436258896) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 13724904574675183108148) (lf 6494001601647080685604) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 12550627475) (lf 917571) (lf 12550627475) (lf 12550627475)) (node (lf 4094124077) (lf 927851481917931592) (lf 4094124077) (lf 4094124077)) (node (lf 1007691) (lf 765686710691774472) (lf 1007691) (lf 1007691)) (node (lf 114852675792889672658419772) (lf 6936768496512700645414) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1409392645) (lf 3178789) (lf 8560145030894435418160) (lf 1409392645)) (node (lf 26941055131685) (lf 918817891967893528) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893181639) (lf 950367283447365652) (lf 13893181639) (lf 13893181639)) (node (lf 7047258149) (lf 882802288551657484) (lf 7047258149) (lf 7047258149))) (node (node (lf 9887797121270128132100) (lf 3440975) (lf 1098981670956924988) (lf 9887797121270128132100)) (node (lf 3288670225) (lf 116560312827956) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 1098994319367241776) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856700463) (lf 1071934784022609934) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 10182981044251920580612) (lf 3473791) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578646) (lf 9298167906335885885470) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 134704470204565) (lf 1153052360651571310) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298262528114529304756) (lf 6567833613938326896676) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 794655) (lf 1135014320695902262) (lf 794655) (lf 794655)) (node (lf 1564735) (lf 1144052852273938544) (lf 1564735) (lf 1564735)) (node (lf 2056395) (lf 7674692286165279014920) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 8560136018197622521894) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3326251) (lf 9003056039848619868208) (lf 2617368583)) (node (lf 33538124849165) (lf 112160789856286) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912455614661) (lf 1004406082002976804) (lf 114912455614661) (lf 114912455614661)) (node (lf 7047274535) (lf 1098981670956531724) (lf 7047274535) (lf 7047274535))) (node (node (lf 113810124955783) (lf 3375457) (lf 9002947964452679057476) (lf 113810124955783)) (node (lf 92487031319406406334308386) (lf 113262180548666) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62127843434573) (lf 1153044112099770418) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084202601) (lf 765693307761541140) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 954862087250813060) (lf 1135014318682636312) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1482905) (lf 7822338316140471222316) (lf 1482905) (lf 1482905)) (node (lf 1777863) (lf 6124958618387998687240) (lf 1777863) (lf 1777863)) (node (lf 17248985321) (lf 7674692301558441803812) (lf 17248985321) (lf 17248985321))) (node (node (lf 88255274378863047984037892) (lf 83572547584016) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 950373879711924232) (lf 69823216672799) (lf 69823216672799)) (node (lf 16980353229) (lf 9445669789237164769288) (lf 16980353229) (lf 16980353229)) (node (lf 9408965512754617893054) (lf 8781695105466144456742) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 79791760533807327459983364) (lf 3408183) (lf 9002866889763781591090) (lf 79791760533807327459983364)) (node (lf 61026184060971) (lf 15033172008) (lf 61026184060971) (lf 61026184060971)) (node (lf 8560226109437932765320) (lf 950357389050527782) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129453998121) (lf 130849266565132) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 26939175837705) (lf 3195245) (lf 9445831958406169002064) (lf 26939175837705)) (node (lf 64324987412517) (lf 13691125836) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843385361) (lf 1044951124778221630) (lf 62127843385361) (lf 62127843385361)) (node (lf 111225344864161882050265136) (lf 9002857866071852417044) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 10330573011789929414664) (lf 13423108168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528627387) (lf 1135020364117164078) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288969) (lf 8781388844198808289288) (lf 6510288969) (lf 6510288969)) (node (lf 16980598971) (lf 9002947946860493013028) (lf 16980598971) (lf 16980598971))) (node (node (lf 100066766635142) (lf 139647641436176) (lf 100066766635142) (lf 100066766635142)) (node (lf 499761) (lf 116011093688332) (lf 499761) (lf 499761)) (node (lf 1153045214564942040) (lf 1044916484389896204) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3162371) (lf 9445534699940041080874) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597575) (lf 3326221) (lf 8560090987698906873904) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 10200924184) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 117111747289221) (lf 1071972719321268238) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892547) (lf 1153012772662198284) (lf 1892547) (lf 1892547))) (node (node (lf 2885804043) (lf 3227973) (lf 9002893916859104002108) (lf 2885804043)) (node (lf 1450033) (lf 13690830894) (lf 1450033) (lf 1450033)) (node (lf 100344827939109294114897932) (lf 116009886122026) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930661) (lf 7010609502809062080526) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 16443220149) (lf 837756396002197534) (lf 16443220149) (lf 16443220149)) (node (lf 1745107) (lf 127557509677160) (lf 1745107) (lf 1745107)) (node (lf 16443662517) (lf 7674593222366639472676) (lf 16443662517) (lf 16443662517))) (node (node (lf 4228112399) (lf 16913031292) (lf 4228112399) (lf 4228112399)) (node (lf 4094074925) (lf 1008918474234003532) (lf 4094074925) (lf 4094074925)) (node (lf 1827037) (lf 8560081958509419560968) (lf 1827037) (lf 1827037)) (node (lf 141304224768245) (lf 792724801130463270) (lf 141304224768245) (lf 141304224768245)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 9445588746434104508464) (lf 4630683653)) (node (lf 33538124898341) (lf 837753097467314200) (lf 33538124898341) (lf 33538124898341)) (node (lf 13893165191) (lf 1071972719723921428) (lf 13893165191) (lf 13893165191)) (node (lf 7852564549) (lf 1071953475719790604) (lf 7852564549) (lf 7852564549))) (node (node (lf 43433863536651) (lf 3244369) (lf 9445831947411052724284) (lf 43433863536651)) (node (lf 91882494582086001678942224) (lf 139650057355316) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 114912858267791) (lf 1004406082942500914) (lf 114912858267791) (lf 114912858267791)) (node (lf 140203773485263) (lf 6493992585651732906004) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516071190675) (lf 9664225296) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388631) (lf 112155286683688) (lf 12282388631) (lf 12282388631)) (node (lf 9002984002601856041108) (lf 639585914816921608) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023667) (lf 7674638258362913259556) (lf 2023667) (lf 2023667))) (node (node (lf 1297089471254298640) (lf 1144021520219095098) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 8523341883) (lf 950340894362599432) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 9002857859474782650376) (lf 1810525) (lf 1810525)) (node (lf 115457138711701987074490430) (lf 9445579733737291612198) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13355786375) (lf 3178801) (lf 1153018270220910640) (lf 13355786375)) (node (lf 97318390292645) (lf 10604118046) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455614601) (lf 950373881590972452) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257863) (lf 1153025966801928204) (lf 15638257863) (lf 15638257863))) (node (node (lf 927828394321764486) (lf 3490145) (lf 1098986069003436100) (lf 927828394321764486)) (node (lf 102816485367955) (lf 138550948364346) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535523123217) (lf 950373883201585212) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129856716849) (lf 7010555462912068419604) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893331) (lf 1597480) (lf 10268893331) (lf 10268893331)) (node (lf 34638710399019) (lf 1135007169977434158) (lf 34638710399019) (lf 34638710399019)) (node (lf 2023635) (lf 8559928836122088685576) (lf 2023635) (lf 2023635)) (node (lf 2007257) (lf 9002857874867945439268) (lf 2007257) (lf 2007257))) (node (node (lf 125906229502117) (lf 94567664025616) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551833759) (lf 1071972718918615048) (lf 140200551833759) (lf 140200551833759)) (node (lf 1040479) (lf 9445777875628221857800) (lf 1040479) (lf 1040479)) (node (lf 70927023743073) (lf 1098969576329019430) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 79791760605869320014209028) (lf 3359035) (lf 9445615769131380408370) (lf 79791760605869320014209028)) (node (lf 34637904994319) (lf 11543101484) (lf 34637904994319) (lf 34637904994319)) (node (lf 1663051) (lf 950367284655325222) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 1153055653616320524) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 44533509398541) (lf 3162479) (lf 9003083092232709718120) (lf 44533509398541)) (node (lf 64325524299797) (lf 123159127523406) (lf 64325524299797) (lf 64325524299797)) (node (lf 123709085573325) (lf 1071979319612260414) (lf 123709085573325) (lf 123709085573325)) (node (lf 1990771) (lf 9445588731040941719572) (lf 1990771) (lf 1990771))) (node (node (lf 10268876937) (lf 13690830915) (lf 10268876937) (lf 10268876937)) (node (lf 105015911276715) (lf 1135030259721961518) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564368585) (lf 6494001586253917896712) (lf 14564368585) (lf 14564368585)) (node (lf 16846315707) (lf 9003056033251550101540) (lf 16846315707) (lf 16846315707))) (node (node (lf 1035927981061849222) (lf 774698308261478416) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 565315) (lf 116011630624780) (lf 565315) (lf 565315)) (node (lf 876645) (lf 765702099425329164) (lf 876645) (lf 876645)) (node (lf 3252619) (lf 846770195682263082) (lf 3252619) (lf 3252619)))))))
set_option maxRecDepth 524288 in
private def p36880 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc6c40e8dd50ff224446ce8dc31b9618fc42786491b9e37443728d4d094e125c5a982611b2a1ffc34581c5013a125c402484f903a37546e18dcb0c7e0ffc0e481e503d2098401680491b2a1ffc6a68dd11ac6071404e868b092e14a41118411109e247444d4d5d80c607ea59dc1f703f2006430d8232903b291c32681c9103a35346e887f9009a07746e584a7092e2aca523c64d03920c8c0f2481d864607a2402d15304451ffe6ca89111b3a451c13a87ff00c635723ffcd95122236740e4914704ee07ec3338dd28ff32cec11a87f9100a37523fcc2ed03921fe40f480491ac635340168013167608d46e18dcb2312375c1ad891105f20bfc6d58db705c609848c18d951ba2291c04e849722de088a3fccd4d167608d440e8d95122236743248dcf1ba21b943268dd5148e0784317861105da370c6e583ff2312072401d809d092e1ab447a88f90ff21ffc427889f044610448a385270a5207ec6b1801b02a92cee4888d9d1ba245c459d48fd83924542403c80711f9462e48e8842a31307146ca9159103b201459d881d1ba9375e4888d9d1bae37448b8c2551a99375e1768dc31b9607246e888051baa291c59d881d1b2a375c0f4802d1a9a027424b91709baf20146ea8b3b103a36545238dd10c720bb46e18dcb122236743248dcf0dca353404e849722a608926e1c1c9009a193c0f44b3b900a37546e882ed122236740e4916103ca078c6e586110c92003c0248dcf1a9a129c6b1849705f22cec6d5833d03fd291e4028dd51ba20bb40e486870d16365440e81e3002208ba40ecdd105da24446ce81c904c236dc6a682f305fe36ac6b1804903d21854324864f221e373c6e584a7067a0cec24b8d87148e370a402cdd105da24446ce81c90c9a07940f48013002e00b402680491a9a372c2538d63092e207440286870d121a2c6e98d9504c236dc1788dab0e0a4594173862d06fe0cf432d8dc31b0e373c523c20904f22cfa40ecdd11b3a1b943748dcf0eae375a402cdd10c76125c1ff82ed03921ab447c88fb0ffe201444f881d082204cc05b809d1b2a09846db82f11b561c141738355148d211e3ff884691d7183c40388ea906b240441a5187880601942628665088546163458220a30736546ce914704e60d2c6e1485f9086247442f51818042089c17451599a9a24446ce82551ba124468ac8910895b07248c081e70c22184c2565181801e00440fd861b045d0b5608d82d4910f45b4443517fa2da20528bec401009a193c214517b88020134327842aa2f3160429f482f900a20ba8b6c91d109d459e4228869923e21a2003c1c7000e014416c832f03f912b60fd8019045d129e25685a3094d45660e4826304be37446db8d4d1b2a459c8ac8dcb0c9e07a48ac8dcb0c9e37441318db71a9a097c6ca91670d1608d417683211ac645b41858daaa2ef02dc8bac8fb22e7235440e516d806e100404e81c506c2046c112884f0ff2205441480b70276123c293842ca2b3353412f8d95013a374434581c504c636dc11a863b092e00ec8ac916d1b560d848b8c22522df213c3fc9156a2db00ec1ff8315062e358c6ea8529016e10448b5c81922d3246444f51599a9a00ec6e884970c760ffc1318db704be36548b3809d0d16071411a81c903d218543268dd50f1e1abc47a88f90ff21ffc427889f044a10441ad83610a5236ac8ac8d62a2cf027434581c5046a0724009802d009a07740248dcb1ac60ffc31d8497016e205440c87f90ffe213c44f822508220d6c1b085291b5637548b2c70505d124460e491611b962444008802d0092358c8b281e505da0c2c191831b1b5637546db81c702361c04294813b10521fe443382db06b60d841158d94a2cb01246b18d4d005a00441ff81c90c2618bc3268dd11baa125c2948411113e1ffc40c822f1b2a458e04e8249016d24468b08dcb0392078c0f382ed06420c2c191831b0c2618bc6b18dab1baa36dc6e8811b0a52071c380878f0e3224443fc886705b60d6c1b0822d1b2945860e4804d0c9e079a8afc8f91077246441d515d8c7a00f40ed515b8d2e029c118515982460ba259dcd8704122cea8abc815016d239e3ff88e70c1d45560508693045d454e356884f123a23d28a8c2e305ca004c30a81eaa29f17342be85f481bf071402b828703e5037606e801901bd3b1e8a78ec705fe3d628a7c2fd06023bca8a6c0550cae07ca6cdcd9b0dc21b3c8854d9ba20a1b5c8844d939b3635f46c882791b25366e6cd8d8504e635fa6cdc28504e2366a8a5c0a70b79452605185bca28f361c6ce82711b2945162f185850a1e17d28a1c5e30a3e15f42b75141841208046b9513f9e86124479f446988d211642b7513d8d261b1a5fdcbfb17fa15ba89dc7cd0d9144e634a822ea26f0e3c89ac7810efe18b2899d11b035e11f60c9802a88ef11f42ab8476a263100429b864b085944be348868f0b7944b646c88c3924a230a895c193015122ee49288d89013202445d51298bca10dc24184fd0991449e21b85e30a061322892c77d0fa5448e2f185090b9e17ca890c7770f651b2e34982328d931b2c30d86c8a23f1a5c2de438986fa02941184387871216ec1c3511d8caa1a3435e511b82ce06440d75119832a06a288bc3b9059a0cda88ac2cd072a0c12889c6d90da642b2888c6270c2601240f5510f82460b9a886c1c103ad) (ReplayFast.packedGroup 6 0x13262f284c88bf7178c2fd44438806110a119c1cd046508b60e6822c84630734118422f839a08ba265c5e50995131e2f284c6899b179426644cf8bca133a3ebc5e70fad1f3e2f387ce8fa7179c3e947f98ff235c2174c1cf05d10bae0e782ea85cf073c17342e3839e0b8a172c1cf05c9443e0e7910e835b17a40d641a78bd2069a0d4c5e903511f462f387d08fab179c3ea49098b0a2422924c3d9249148263b8925c8e8f1d1c90451b5839646d28adc1cd22b512b612f84aca2471614891511b8bd2446a954c15f030d17de2f185870bed06be2f481aea54f10e42b752a588121142951d1db06b14a8627686a121e54a7e21b850508f54a7600d8152a537120c2545299a3da00aa0d5c5e9035514e628f87310a7147563a591d4a52f05b42b7528d8bca10dc2b751ed8bd247b26ebc529196d24262f1928c913f375c44f48a98df624244545295919224aa949c6490d094a460f68fbea51f032c067802aa51b173c28485f4a393178c8e4521b8392486a945c1ed1f2d4a262e89144a50f225c1fe5285a39e0ff2941c7750ee618b2940c5a70b761eca93fc91b115148360b0808d030d24be49782a5241949f649885df125e1eea913c5e3244d21ae48c886aa4f71dbc2ef83d10e761eea93cc5250add49de1aa83e29b1b178c6c652038bd210dc2829202a4eb1adc0f68fa0a44b160c91251c18bd20f7c8e048a79166229a296c51b0a5949ce2f48d8d8ba23632938c5e30bed114e218845290b7243442d829c9213246c48452198b024862937c409089d200e00688d51005489639a92248a7b147c2ea853ca4db066424385bca387179c8e1526b811a045a934c56b030d232647088c8a4cf178c6c6c5890bed35de6ed8d77040a3632459c93111654996897865b0d85494e1ea9252a4c747ac48252198a3e48628fec5470a8a0ce28e3c51f23f921c628f91c68607249443883029217243448552618bae1eaa92fc77707ba497229cc4190a7149762f387ed0e821f426d5c51f0baa1cd46d551558e9a4554902525b87ba179c8e452198e4e486292cc5e9239144662f49118a4af3ee424a8e14a44b147c2ea9224a4ab175c3d8485d91322172929c1ed0671494649b924f921a216a926c51f2449492e8ef888ea2ab1df41ed8195249245541c652498bd205b40ca81aea48f17543d95245890616f2921c5b90955490619e832ca47f0e6c3cc523d8b4a169c1c551db8bd2476a8e1c3db238548ee26080dca3df169c2cf91eea473021c040802aa46f062c19b836d10ee22064928880a46b146c204852aa4671dac8f24875926221d2918c7470e9618b229ec5830a79225e44c8896a45f24dc45cc90d117148b639a85d50f5d48ae2f483dd223148a63f792278ba217da912c1490a79488e2bb84f30bdd48860699128a43f1984342521d8ee61eba90dc64903c948662ea853ca42f24c449791e8a35f147c8d752158b9e14342fa52138c261a12908c2fd1ea521e648d88789063246c418520f8e861cfc3164923924a248c3cd520d926248328e7d1cf125d483644683fc92272464489520b8ef61de431652098a461de438551798a3e45e2903c28f206148162f3877d07ba1f5a901c0d30991480628f85d30a7947fe28f853ca3fb104c29c51fb8a02120c25251f98a3e14e246fc8e111bd47de09182e2812f10ec2b74095812a003c04b472d8e3e1cb431651f58eda0e643cc51f3859a41928f8c2dd071547be0b681a8a3db064c06581a690fb226443e51cd874247328f5c931125d47a62ef873b078a1eea8f3c1950bd244641c5816702da0b9a8f2c5df0e760f5c3dd51e38e760f148ec51d18bc647428f0c43708f5477e4928922918b23143cc891b124d477648d88c4a3b70f640b69118a3b3177c3b587dd239a1eec8ebc923124a24ca8e8c58723a1475632d87ce917722ec49151d38e361c9431651d18ba21fcc2fb51cf926222328e6c7dd23971dac3cc51c982c244628a7c5e3229d075e02081d6a38f174c209853aa24f122c893484380f2202e421891d1015471634986c4a3871df48e0c74d0fa107f60e5866b03f946b60e591c1069215bc33591aca383072c0fc91898e8646228dfc6230c4e04a417451bd90ce20da8ddc0a50b7946e62c5856e8633073c18c51b78d1a0a3c04f8222a36b19846ae48899202222218cc123063245928d9c09f050e088a8d8c1cf069607e28d7c5cd0a7946b603481faa357028411751a9809605528d3c3ff092e10428d2d16d106d228e46a88a2a347462c41b4d87840a361a33fc6570cfd468634586aea33f1974316519d81c60b1a48ac6cf1229466e21d802aa333027405b519787fe14a420751958f920f8a8c9c09b01d202ba8c8c17b06b1463e2bf856ea31b11a434241fd80d207f28c4c66b0add44c6025913091df246447751838332065c0154817923e205a8b8c78f0d5d45be428884701bd1fde3fb800ca2b3065c1c5481d8cb620723fdc7fb0019454e0d280d8a2a3195436d867aa28f1a542de4dd7923223e26eac3ff0c7e14a42084dab8afe14f23fcd1590ff1219e48e88669b2b16dc2544d638e3204ec48bc82f122d2d4e435891910a12456344865512231aac3dac60f11ea247447247ad8f5a16943da47f98ff236dc48883f71b39213e07d80ae885b1004216481d8f921b12402c65b0d091ffe48089148ff3)) (q (ReplayFast.packedGroup 6 0x46240ff4903a2364b540d789030b7210fc26452d58ad605ac264848b005521c62bf88708f831ae4218848125aa1f02947d383251e11f69c181ad035605ac23e47998eda1e629c7c61505c94e3633e938b91a221029c4c19503554e1e2ad856b08f14e1621f80d109914e0e0c8816703514e0639d8336a6ff0bcc19b5337a66e103295dc19125754df633e8079102223c29bdc1910b794de62608514a6ef120425b52cd8b6e1f4a899c16b25992e9e2748481086244ca2fcc5cf0bf12dee5d386b716f54dd62c2850f0bf517e628685f8a6e71db4350879a860b14bc4398304a10343dc84082f71ef14dc641d8818a6df1aa43cd5369a6d24db49b58fe904ae38829b4d3691e7238041228f2aa6d34da46ff82511e5d4db611b824f04963ffa9b5c23f048640ba9b4c23b047238129b3c11f02e14a76007929ca6cb19340f553638d6a43429b0c04b085911be237845d0add4d7e32f865d0add4d762e0852ea6b74a0c9abc6450f5948469ab935b242241ba9adc2f305ee3d829abcf8b26ae42fa0abc1570bdd4d6606981a687d717a42f383ea9a6734cc3c78d3ca52b10242964cd3a52a472a65fc011045d31b604f8275043d314e6298ced18ae0bdc65f4c5398da334c17e8c5298db0bcc1778c6ca6af0bbc8445355845218b243ec87d127521ce4648872a4fb201c3564157a4fa235a0a8c157002605429a9d30909714d4635a87bea69f0284015534d8982145a9a5c60f11354d263b783d30f754d1e023842ca68b10142de53438e2648fa9a0c65b24154cfe1e992eca47f1db491f533d85ba4cee3be838aa67345ac2065337914a210299ad0470a523ba2999c6c10d7e18b2998c19301aa069a997c4430add4cb63b6859ca657192c212488586da22144965329890e12aa993c77d0fad4c9621b84c6a6474a0c3d552fd8d424bf424c53218e7e1c2a98fc5590ada061a98ec5b909514c6e325842aa63310c492952d18b8215c4273840925a14c5e068802aa62b018c0ff5313a5f21eca988c7ed0ee24c3e3a087cea61b1cec965530b8c9e10b2984c8b911b94c1e26a9252a60b15a4267530387be06a2980c8b9126e1efa400c5df02b21cec40089390f714bfe259922f0f714bf62cb8794a5f7172409987130a5d4be62db84aaa5ef1d341ef87d6a5eb0f7497852f380360532978c77d0fa1154649a81590aa1025e0308096a5df4a0c2de52ed8d6a1ef2975c047094d4ba62cb87b8923315f448c52e7832a06ba972c02102994b8e349822ea5c310dc26452df890e129296ec43109694b6e023842682df12142de416982de05a296cc58724294b5e2c387f30be544b6896852aa5ab48bc25952d3897248bc3de52d18a5a230c46c85eea59f12cc37988099012243a966c16700554b2e3b587baa59306b4963c1a7032a0f8a962c6a10df14b0e3258428a583120c26352bf886212e295ec6b709714aee0b3812aa57344bc363436586ca167295bc80311994ad68de82d8a567191c21452b18fee20a2957c04d0c9e07aa956c7710f9d494e24084b2a36722cc25951a7a3f247fc0a58428a30b165c3cd5181809610a28aecb3b0165453624184c8a2831ad41ea87bea2671acc2594b3b8ffa2062498c83f22e602e2492c43708e5247e02c805f0991247602180470a75246e02f856e883b10748fc49198b9a17ca0b4c1690055243626b86a1093212cc45988ac800f072c00349038bd244ca480c73b24a5075e32181d691ff073459d48f7838646ca479c63b234d23a6103914091cb008c8c042d5838e0b52470c20b229923560e29184913307048ae42d9838e0b6216bc1c705ad0b6e0e382da83e7070c0f941f1838607c2111c1c50445087e0e2821e844b07141124221838a0882206c3ff0819103e1ff840e88230ffc20841db8382076a25ac5dd096914be28d852e8a57146c29545ef8bb617ba3ddc5df0f751ef62ef87bc8f73177c3dc47c18bbe1f0225dc5dd097512e62ee84b88967177425944b78bba12da0ecc1c103b107560e081d4910b2264442480191c2200208ec8e1023922ae47088aa8ffb24643fe482b923220aa407c919101d1fee48f87fa913b247c44e4839923e20e2469c91f11ed22c648688b08aa3246c2a8484d92362132413c925104d22be49288ae8b3b24c42ce487f926221fa42cc93110b1222e445890291a3222c47948a591162292411c8d51045204646a8810905b2404416460f923a183a3fbc91d0fed233e48e88fe90432474410460f91ca183a466c8e90c1d1676468859c904f234c2ce4551919a1542400c8cf0aa10476413811c801b200400647fd8ffa00320fac1c303e9488e2ed9222a5570c3c3828127067e0b9a8e3c57f0ba6471a92ec16103511efe2ef87be8a73175429c51d58bce475290ac5e3242948362c6920ca3ef073c8fb52298bce48a26eac03f1ba946de0e291b6a35707348d54d5d839635728b2c1cf22c944e6333913ca24b073489c4d718bce4492365c1cd0d9507ae0e481ea83d307240f4442588021092215c40108551c2e291870a871307341c4412b8a4a04aa0f2c1c903c9079e0e481e683c707240f141ff839607fa115c1cd045517e62f185f88beb178c2fa45f38bc617ca0fdc1cb03f507e60e581f883ef072c0fb45418a3e150229dc51f0a7514fe28f853e891b101424644278802109a214c4010851) (q (ReplayFast.packedGroup 6 0x315e066848b0991312e2b885ee988f13c49624c2d8b9a14ea2cdc53708550dae3ee91e886d30dac2cd83688f3b196c347862c8f2f1e5c2c9879c97fb16249144bf981424b8a5f9c00f002203825f8c1cf039a0e3a5edc70b0c592f360d88a2691c3070c4704bc7a37a0b6a5e1cbc7188e318c1058bc2978f2f345e3820517b52f3610182111909221e16e83e88aab159c2aa81868367221c5e64135826a0fc4160413597e20bb42f185e903662fcc62b830b06420c8c5fc8cab185a329c65c8397006e046c38082db10da20bc661813497f32fc4157942e97e72fcc1fb8bf897e30fc42f185e9149606dc54741b386362fc40d98c4f04b632d20d9c31b0bce17a41f9824d055e08ec62d81b328ae312a5f8c31b0bce17a45f98beb07e60abc11b8bfd03662fc4a2bc37307c951561a194538cc207e2a24c70105b5315ea248c4f04a2315aa28c20f289f0934532544b807231f2a24c24d04ae32aaa12c649284301140f352b5a56a20faa05c49515114ad64088074a34b01e4681c811107d33a60d88a4a976f14a45854b55892e2d523c6c6410f192ec65db87e31761221e4438bdb041a318a443c20f110d336e01b9192998706ec658c1b114b9325e01c809b18fb50d40ed4bcd989e2f341088cb0986b19840ff4c19a34a076a5d6c66100ba07fa592c68b04450fc61f883a7281608d4176831b063a0c2418f8b25289d2c9e5b08a4c964b17a42f383e7164a0cbc5938c5b1a0630d46618641007a2dde380811b256a076a592c5e90bce0f9c5938c5b1a0630d46618641007a1c0408d81db106e219c16c81ed18fa2d7c0fb88ff19fe018c64b828f1831221e1098bc28f1b00e40ed43f18bca179c36494210b5a167c3d883f08b5f221c1d243f187e21e342f285e70b5e2c945c38b830d662dda592c5e50bce2c945db86b917592c962f285e70bc61adc35a87eb175516bea25878d1a0a2c9c2d78b25078e336a1f8c5e70bd251246748cff28420fc469c4b5f8cce07e2592c5e70bd22e1c59283d716bd33ee03181f6964f50945934cdb8bca179c2f48d3914c61ae452c4b61836e2a923c6d44b16c2336c67d878d284234125b3c6890d592d86a258b610792179c2f483c7284a0f042d78b2a96c3512c2f385e9164e16bc5b083cb078a2c72593c5e70bd22c9c5b383cb163d2c9e2f385e9077a0efc593511d89624472a27c5e3154a17a4a26c1b7149947c63f487dd170116be2d785ad23e1512e2f385e928930d4c1f454338cc250caa23c05d03f5511602e81f6a8870174a20c66103f534ce6998ced19e21e246724d339a661e343c58d2ea87f03940298074a87b11142884365a346505a1b1c36306c950ee52e81bd13b550e60da81b713e150de1e583c5077e2ca25b0cb2707862d82a1ad371015d50ce0fd801f0c5950c68b980aea85f17a452485e3285b06dc53b541180aa5042a15c66703f550a638082d6a84f0a2c04f8222976b1fac3f087e7176950962f385e907920f1c1dd8b2c83eb01540fa5423889a19f2a10c5ad0bce178c2cf87f50e521ecaa0fc68d0445507632a867ca837179c2f187f4a8330d0c1f4541780ae0a54a08541580ba00aa58dcb1b07ae2d12a09c6550cf5504632c81f283670d440d9540f81421b2aa06c67d11a2212aa05c3570367178ca0581b314ed502e2f48a48836706cc50d54098cce35722a7c03903a90cd62f285e90142018c0704333866a153c19954078b16163c049540582f24d9aa01c03b081a45ac0585401806644328afc63d27fe457c356538d8caa18dc9c693ff807244329fec46722f9217e02b865704f60afc42f81f28bfb17f430286aca7f7229440953f9813a09c411153f78b1248529fac6b90f794fce35b93f189c212da9f7c56d0f9e1f44333834d03fd2e5e38282e6972b2e5c5ca84db17392e4627684e109e62e425cbc4d509ce2e5a950c7e525414fb602d817927994fae2c085d50e4e47e2977c5d725dd4fa62368647008e10aa9f3c57709b617ba9f2c57727c717142f749158c62245299fc76f267d4f860319396a7bf138435993dd0f7215142a585ef261212ca9eec937127222e446f84b30a8617ba980c6b3174e1cec98053db8b06021c0a38186a7b315dc2798156a7af38d479c825b205d4f56137822ca7a7011c323846d08514f4648588dca75f17542eb842c9aff192c3d64d699ad2083c10482131acd35a66b48211040a35fa6b4d3af1ad14f3e7a382571c853eae723910f1bed36b66d68211040a36026d6cfab040636b29e6c04301254f2e0bf8150a7734f2c9dc8e25048638129dcc24927714f2e7298f5b04823ffa11fc23f048a095c798423f9c5a08fc70553c9850a08829e3c0110042053a9e2c00f0036053a9e1c20504123ce29e0c1ed14c94efe00e801f24614ef610282091e754eee32681e4a773096c79753b78baa1cc43d553b585ee3c529d9cf471c1e09547c353b18d2608b29d6c1ed27594ebe1058f16a75b0a8478b4f2d9e5a4eb412182411c914eb67a782491c053cb67fa8f2d04b6388a9d5c02102a94ea63339314a74f17342be92708fa71f4c3ea874b24154e962e185eea747170c27685eea743170c27385ee81ab035c06a802aa73f01242a0539d8092013429d539b8c3e189436353998c261b1a9cbc1ff0e96199c3eb5395a3f247fc025814ca72716942d3838ca723) (ReplayFast.packedGroup 6 0x112ca33556b8ed61ef2a5ac483296955a62c09200aacf1c3c38888cc98af141462b5565890e02a29a2c5212689558e33286c6aac312ac25384830a2d557e28084830995557641688a0aab7149429182eaa48b17949225559a1561e3c8795555913a23b26cfc2bb00e2367a6e7cdcf1ee2080c7e654bfaaaa24ca45bc5c3297d114645b927f08a1555e8ff85410afe45f2aaac88106dd554e0918a3d809205522cdc04b0b3528ee51d8a41054628f25aec3c316b9554629285bca58714ec96191feaa9f0ef41e58ae0aa9b175ca95554b8092078aa49c13f292555261e183cb15a1551e2c68147009d0d8e1b18336896b043c08b80bb09a212d2596c3cb165955160db8ae8aa874f4437d5541839e07341c3553f9afe10b2a9ec50b022d491e39a9246aa7716943e844518862134c2285539a55200aaa9bc4dd0862030c35b8808a29b14048a655359b8612aa95ec431257953862e494e0aa67142c20984a4aa0b541429652fd8b964bf2a98cb0b15da102457c5493832e524aa97c50d229d2d761e38b5caa5b11fca31552b8906140425455298c6e076aa93c1b11461549658482b914e9548e16d860103b554861e383c31531036603180d889331264a728794809f106c48e939d009d547e1528a78a633134c98c551d836e2c42a8dc1b11451546625085bcaa2f06c4a8ac1b7145d47d62e491f4aa2713fc2fa55118a1e453aa87c5890be9202637d8809097112f625e856eaa1b172c3cd85970931542e4858928aa13299c15b89e0aa0f06c45165505880e11daa81c6a1161d54060918390a9e30e541fe5287a9e216f23a7c74f254d0f6e3a683db264d232e94388caa9ff0abc1fe54fda4960ff29b7c5cb07464dbaa7dd0791dfe0bd47b554f9a4a20a6aa7bc8471031528e15994a2a9eb13a493754f38b0a140c2f954f18efa52c41c694ef8d2e1232a76d099092e393aa75c9070df946be2be91aea9d3161421b850308e9466e201919aa9cf205c40654e5880e1c3479254e38a0e453aa70c13311892d3624088269087238402a884296832d345be82b916812d3615282ab1699221e1c7888707191cc639887b2a9bf135c0619376a9bb22e4463459d890222cc2ce854924a548fe08b84c1021d2216442923ea9b707fc21e8667099d3f5e30f84030c4a10147eb530b809a4c2aa6ccd7f0849535e19094d5809207a2a69c12305d153460fb81f900ce4622a67c6a5056a02b471e54cd814e08caa65c43b231d53268ad85bca18f431c0cf8eb2893f07240e682648937126c2c8849ea8cb519449452b388ca4acaa63c123061a0b9aa62c78f21f9530e0398176a9830164047532d8e9a1f522f0c5e1265952fe24084d50d7252f69ee87bea97713549d25317819a4c5aa5cc227071952de32681e8a96b10fc26754b383ba09ba62bc43718ad44b62738409225a17baa58c5e70efa452c1c6543787fa1bec5c7c90b112528ee15582b314752cb61e183bd171d2caea1b8b2b165952be1fe924b0f2d52b635b937710121be2a55c4f10d6e4ddc4048c46a6ef1adc9bb51e18b0a140c8f054a9a1e23c1429490d4a94f32cc68f86db1a5507ae118861303d5529620185210add528e35286f8a9432504a4fc1bd132152764ae81b713214aa62c181412551526e4c69499836e256aa1dd4392875525e8398efb05f2431aa4ac43f0a21524e16f812aa923154c2b08186a91f39042948df29fd73fac12a823b20113fae82282491fd504ae0af812aa91b058c035548b83ca19343d554899b9243241088f6aa90f40a481985291db949a62ab926896570ef4595548588f611d4323842c941f13c427684d7141d520e499888106d9209e28d85c7104d52064c38989005525c64b8896f005501fe9bb807d90121bea000c07d000201faa3fc6b328fb1efc9179376a65b062c996547b82c602140c35479a4c61be2a3bc5850a0617d2a3ac1ad0356156c2d385f4a8e70efc1dc8ad0a8e31acc26b86f8a8df141c2fa85570ab613242dc81a6a52b171c94a4b2b87720efc595546d837250ce0dd89f0a7f3072ca19515f84b6457a42fc20910bd4f7e3ef93dea6e7172c9b94b9584764fe25c8cb911729450639d9140a6d7059c0d3533d846e4daa28ec3db2679047628e811ca8bb179ca2e4c4b8b82312a2cdc64b0b350dae3b5836aa7df019c9f7540580b65012a35c04503c54c0e0b69302a5f715d497d41d78382075a479c03b11e551a638386230c3a1b1c38487d6985b15f461652d78ba24b5a29cc57f0a711d1e1708746a8cf488c27988dd28cb242c37e518f8a3e463aa31c4db086212ca486c4810b962432a30c1950bd21ddc2eb85bca8bf06540d3545d8a42100c2c7945b8e8215baa2cc76f27bd48a61cc93729a5f1ca43d64ccd999a319c17b8d2e918b1c4c462852e9e4b15f42e691f89aef101431284030c3e141c9144cb5996a35dc10582111e49515e2c385cf24e150be2858cb882f305e42b752c5a1ce412436a90e8a4531b142634fd78d8a133a7bec5bb0f61362635c89ae9ad31adc35989b2996b376c7eb82031ef923a66b48cb511d23c841068d889f3b1d442b74f41a7364c3a661c1d12772096411f4381870216f265cc401080602342c68474996b35a46cf8f4104063e72631c7eb18c5329e2c0853a990b163c29084030e8a05942b74c63932218b262dc1610add)))) (q (q (ReplayFast.packedGroup 6 0x590e3f183c9116d59063238766ac7f184432d87370ecd58f62c5928cac13170c26a9608aa6716e42d39532ac77175c98954d589821b22653c64d29aa0e1c9c983170e0a370c65356398c9a5352a9dc7412a764762ac1c6352b0558de0ca877d07ba0e32af2c6590d1a0a24af246f78d421bdab1ad6351e3e082c6e7563583a208446e756338b0e17eab18d0bd200a0a247df562f854e1adc14e50bba16e42ec36790b0ac5b1a2c04e80b722fe088ab15c52305d12ca60b081a6963f0bfc1fe40a38146036a58ecb5d163e2ca41dd8b1c963f0ee41e08b1eac5340dc81d86cf2071589e8b580b681db03b40738d46ac4b112ca0153bda77a3e62b11c16312352d761de8b5caac7026c0738f2aa6db125ca014f2b84b618f463e4deb84923caa22fc45f00be110a6accd5901ea37aa897c56f225e558a99ec16502c20f8232ec65d26be11a48dcc5810855444e342874523713ce679c911321461b3c8524f39a14e42bc37190b49e5f3cbc9b6933d1fd13cbe79c8f5b047a3cbab10c193034d5316a629102a97300ac8c194b8ac3f163c3a081610bd21fc493385a10b4a169c2b7930f230e069a38fc62d226a1c7c1709320ac3705fcb0d561d84c651aab0dc043020e5302b0cd4d1068e46b2b0bc37905d1585631e825b27fd435686a8f730c763db286ac6430c7a4352b09c27d0d7958460b0945eac1f1acc272876b188e2414b06c8b323d6494c2a587b8aa27173ca89560b80860552a3cc6b528f122ee45d93a4a9070b34a41927aac07534494852ed8ed64bb21b4c933126a24ec4408879112e0da4b018332ac131ae424093dd27e9581e8e096058b764c0ab01c27107f958060b7862cabff01a40fd48858eda0b341cd8884abfb07b44468875066557eeac988d6abf30e841fe55f7a39e49eaafac77707561ec2af9c2dd07214b0e8ef95de923b247496155f18ed61f6c3dc5595ab2a1d34a04834ea2df45bc47b4bc78e821f522ffc5ff0c122f1c0ed55ef8f921b22af6c6470855509e3459426aa471244224840ca773119421248d5a2da2352963c5890bf513ee36984b109f541b62ad83471ddd3d7e428883b10d6548a7a8c263063607927a4c09d1def1a2c1124eef83fa07fc033856e86cb0c0444c41d986ca0762775d2c707d13b2612188989d87006400880909d833b048368eeb05fa0bbc7774ec19d823b0c7af82f91e913b0e17882ff1ea13b067608ec305e63b22775d06d1dd60bdc77b506d86020bec17a906c847f4ee411f825d048e37faaaec6d516cd02ae3698b66801b0c0429481c10c7e0ffcaf781db015657b400640ab8156557409d55ef8a5220f4af6c82d027504e608d8138abd71c0416c55e98c820c0401e81d8ab7b00d4ade8078abcf212c42b95e583e6001411155e382da5654af0c5bb035d577e3ee9570abbb1f6c62355db896e039c24e55d9853e0ff225dc4bb2baf48bc9fa55d587ae4c02ae9c6a1055652b2ae8c1090322069aa37c50728dd551e0b180cf034d4b7e046858d0ba6104c438850b2a8e11d40a092df233551fe26b947e922f046c29487010272245c38c55cf82725576aae8410ab9b080c1068fa4ab97572cae68ecb05e23d4aae6c2fb05de3bc2ae5cf611df20bd483755c99b82112c85055c78036008406d55c5801e006c0aa947aab870b8c8fb8127030d5706090819aab7f17042e18af2ab7b340c0eb55bb814208ca9fdc3dd032a4bc46b8856d17f206ba864c635089600049fd840c9f8707b47e1503f9256237c6254dc9a07e3f0c1048207040243246e48f6b2b730114adbc64903d156d6050822aab67149428f8154ab631c1417254d586565352ad7c053005e039403c55738c62195c22686e30cf9227631a88e1081a227442253e18022036a12bc2572ae54a1e1ee81950efa179c9435397832a1df49028bf9071905ae9cb93e102d606ba926c5832499013e2bf804eab5b55bc66a5593916647acac955ab83da0a72ad4c01903f5329e653873683d70c4413083792b0e0ba401081eaab4f00dc05755a5864652daad1c20f27fd4f5e02b827b03e5096602e809284af096412b824b049a394a12bc2591c7a095c9eb425984b2096c1278e34aae7568cab98e0104ba4f5aab9c2532ae5568e7a18e0b04a23d6aad0c52906022e2aacfc73b06714ac634a822c826f4ac409b559d875a34ba0abc73b0fc6055aacdc5d50ee21eaaaccc1210299565e28f85230e6d4d461e49350ab1b0584963958cab2b1d343eb5593897212dc2a592e8ab23470c3a682330d2a1f3aa37c0d328de168c2d384c92b1f15ac0d3558d82c206b2ac5c77d0f9d5626346828d04414dde009800f26ee0b9aac3c01300220de413082310c460ba28abc49722ad56160178631092e560e225840cab03027c10f557f86fe1b2aabec06100ca15bc0c1858125394dde30e81fea3b3161c3f89270918b1c4c462854523b11a5e34b822e8e571a0c340920a883b1cac2c0841c965b135c9bb4b2b965a2caa914c7e724514d762b8935ca52b15cc94a547b8b1a51ea9b5c19126d5533634b94cca2af00ec8ab53d98fbe4f623e0c4d30f814b560b392d4a3cf55048f354598fbe5162914c5cb24514c1698287d4aaf71c9c8e34da58f1e3692abcc7050e6d55de21784baaaeb199c36354678cee519aab9c2551c0955c63b5879aaadf149429182e6aadb) (ReplayFast.packedGroup 6 0x1eee3dd895092ab0efcb6d4951836e25723ddcf412ca25b747a0898512a2251c3b685e90b1e0584a52895511ae47ac3dd927b134525562e293e712aa17ac62584d112f232e4a5049558b8a4f9c2f48c850b8a0e6420080170052009400f89a3131225c44bc91e30e1a49ac8e3896d2d3626024a8d6dd0bd23d044a889d512ae32144db927b1272237c4aa96df8b825b624aac98527ce270c4aa84d109c6138465c8a1692ab312cb6c4951adba3d044c2840127d65b7c4ac89510ede0efc4aa8c4b11ae47ac9fa894892ab26142708954adbf26142f48c85002e00a4012801f12e210049f580170052009400f9481077217ac2b885c12942268c3b7815709a2136c65c8978adbb1f8c4d18f412ca351744a34451881215d4b28931902ea1142b6ac1b912813d067a096d4adb71dbc35987bcadab06c4b6d899f23a25b52b67c9d1137205b4b6756db802e00a4012801f12ba268cb6a85872d9a25c41b589330372477c4a09215133248a44c047bb8e721d144dc83bf0f755b6620080170052009400f948127d6267ab6bc3df24113d06b6a87f123b216947a056d583762642b67c7452d9d5b2e2c396caada71ddc9a256d18aea0e84a70545d82c251729a2c5e9032a4d12935c58324d55b3e2f1858729495b363a296cb8bd205b4a5256c98b6616b42b756c78112045a7bec5a71ef94d6e9ad87b0ad8b098cb4556c38baa47e2b60c5cf0be55afe44588568d7b1a2435e432580920c940f140018206113400056bd8c66112c8cb56bb8b0e1fc43b3490d8862102448656b984be50829a1c68b172940fe2e2903f26855adead28766ad6b2a7454f96b388122a8a9f0c155001e4f82761c0591d86036a193c327296d5ac6389935ca71f4e3c0f456af9df205d46e056ad81a61b22b3dc5d724894d4e9f3843126a553c654a94f1079229faa78ca9122aa2d64547967b23b629fc54282ab267e24ec44b81bb143a0d44a788a80acf759ec54196ad02c225844b18b5914fe0f8c35a81ad251e02ec06993db15162a3427095faad5b2d6453f91410d6a24dc45c81bb143a584405d80d31516138425c84b70a86165c2c88156ad571accb0656a9a50a4cfab53c4e10d6657eab52c3552cf55a6e166927b1272237c49a887907a21ceca5d8547066d5a5e0d385b924055a0649b88b926312e3e5c786f8abe71c9c3d753c18d9241828aad1d115250f6e924819507b61df48aa8bf92be60ed2935c1490a7d438e39d964294031ad487149ff967602ba4fec0bb249127ee54396972d3627ec0da8a4b24b64724b0891db152a0edc05d8a8314fe0aa4548873b12122a245ac91410d6a51fc49b8a8b121651dc62385d1152527ee4848b5913f62a244ef914526ea16fc2e88a9315221fc41aa86a1152a2a0c3b591e51266477caef83572d0127ee4fd925b239258448ed83b7017629fc4ff926b05562d6450089fd0e761ad49a88937249e4f0414e49ffa4d627fa4fdc9fb24d7143c160926aad47135c350876b2bbe1accb068920ad431dac2e586a109e21204359960f2c1a03ec456849cad3f0aec532569b950e2424b4b969b15225a7c5fe89df15122a141d98a93057a1a841cc82c9205d5a7e542969f23a25a6c5ac89df152a0ecc54982bd09e21a841cc960f214a140c545569f92122a22b4dca91228a174428789092d364dd2b4ec16107c606a2b4dcb5915122a14549839926e61db43f8835512422a54b4d8a8323d647945255697950e2874b4b91452cd95a5e5488ce91212174454496970be206e44ef87f12d372a5454986a128de2a2c26b86b32d331b248775697a6ea59b23e0c73b07aa1f02b4ac5cf24cd5a4e28392c6a6cb4e749b256918b9e4762b47c64b268d4dee292937aad1b1d142b7511fa23e0e42b42c5c92d095a2e19393baad130564480568790ea445aac1c0352b055a162b9852ea683142c2544bc78e822f1c9a087d0ad0716948ec4b5996b22a4c3f38a90ad030e84540567f8bce2d7ca688ecd8b664c3a47ec2cd07363e9c17291f711fa1c147668f1b06023ef2b3ec20f1e392d665ac967d17fa2a3c3f58a90acfb4744547967b83762872b3cc34316bd2d6e025842696b32d643ee8a9323a259e25acd67923a22d6c3f38b58acf32a3c3f18a94acef060c0bd856eaceb07e45af874b255959ce43c8332ace30094014819b268959be9dd87aca3e70ee48f95237859a48dab36c1b913bd59ae1b8830905c92e162328684904b2df43f487e317064c445c246bd8da6196425880c90d7a222c41255cf838a027c02987f6922f14a431d811b122e1aa4ae756698b0647e2a06c20b0cae112c01a863b113a2384352940ca32f00fc8cb566780b605f40475665834e0f82a24c11b2891598e452881300f515a62b48766acc3188c39b4d638a5200fc08d870105f2358ab2fd17301655946b289294a73f01349cf565da26615ba25ac431090212d2b2dc43109be12e2969c6b925a559663b787bcabf757ec625421583da085242ec85d1179595e36a86e51a454ba69f386b911ae22cc8f592e928c559562eb95f4aca7175439387aaaca323044599318ac9f1fc4978c74125e1469e2e6857d0e5e3c94b2091a6ac9b02ec0d553058e824bd2966d2cd2609013e0a5804eac971cbcab4542985e650a2b24c7410fe24bd2b23c5d50b795916397924caba305848f695d12471)) (q (ReplayFast.packedGroup 6 0x8ec79855239bfe382c11b8e2c9bff08f41278dfea9df093412a8c64a97b15cc29554bb892e341aa58c6110c261b12881c4951a1537a67f29103041637a291ac573246952b67368e6721b3436424a90e0898717942ae84c30b79435e2d884c69cdb39b487984931cf539b624884971cd9399686f90d7092a3992a55d1c504d95296ab085189a0700cc0ea8d0300f5523e44383e684431a341448220a8eb0e04a07519f8e8a1d041f4438187060e0245fc02f01f201e235ec0570d7913ee974844922d222fc27d46bd852a026c35e47498e92467a501ca0305520af45be4a0394060aac5095449a8da28bc0de89d6a87f523c71b533b832a4cea995c425265659029ecd33326214e6e225840ea72f1f6cb07400d807a0032795c0391e554d4601c9562a68b0f749cb5337806e04ea44ec0351139432601a90c89d1b0ab47464a118082284299ac02f287d26ee13089ba9347040c4d152ed8a165b1a6b1c63f1ac54ba631d9522a4d70934ad1522f8fc24d424e5c5c3139510463218410938f08f44e351978e825aea865c2f9289141b619d966aa0231fc4a9d4fdd8c7e465a12cc04504b10c4618895869faf3f5c00f4d779aee007a79fc0452b493c7e05394ee8d2f029c34b441d8ba610722cec5dd0b393aae26b94ac9d1b02f4a55407f89ae01fa6c4c1992961104602084108f731ee4917965a9ad31bec9e88c4a990b0fac77741ff8c3607fa631c16127b64a3a520c09d2c4d2846321933703ad275602e942a93a743f47c382111bc92746024832103c5273e52081bb16f9272631e910c938f09d404f8b24938b00e424a80eb016527063e494d486270c4c1bd812922c926fe17a82f91f1526f699a906293770c6c4d749b9937226ec79f82091ee126ee1028201209126e67e68f9b041e3c7a4dbc5e90b7a15840d449b58c2659824d9c4d5142100960e68011004a028423e49af83ca078c3098011046126b6ada822b032606aa4d5c73b27b126a631e9400934f15842de49a3820203d471c498581ce026c02b80af018a208440a497594d207b4556495d888a110a4acd517143206ec52e49538fce0f24976453b8a1a51d2195d1f9065614ea4a5c6b907921efa014d2050ada48aa00fc02912ba252c00f85e3190a594200fc01f12a5252635987e10f7d007e00f89688bc317244a4401f803e187c0ff8025005203841e185e1130a030c4ac83e11d1a07b44d34959930a030c4a586250c3e25643a087f10d8e562a4acc01f0c3e009401480e1130a189436683e91d56268a4a4c3a124d500a601485e112ea273cb3848b78fb65a82014c029130a22dc4a4894b12b21acc6c4495992d247444cf89990fba1dac26b82ab0d4258344a8c90528e125360859632929700a44c849499322161c90a8980916f00a445b894913a24b644e44949805217849cd89bd2d2226ea45bc5e1116e4e6c4ba48b7805217844c286250c3e007c4e889bf2d9e0cbc4e986c323a207fc26b89b713aa26cc6b486a105560f0488390ef295a3f7486585f1050e4d141c190108053254401488b7273622dc4c286250c3e274c3618d69136618a431586170bd6189430f8c630bd2007c8ed89b903fe06ec4ac858f02c252944d481ed0ea63f8a45bc5e1137e51740dd894c8053178401489748a8715b48364029805225442a189850fc613542e184811292252c39d94bd0d6622dc4d7494b916e476c4d54949876e22dc26a85c3271249644a480bb0af217bc46b95930d6626ba45bc4d50b861ae4a17876b129e22dc97483b707aa4e2405d95932bf6235c4e094bb0b1615e4b6692591295253e26a85c30a8a152c2f7930924a5150e2f08985137627148ed89b5273626b44e486b907aa1cec3f189c70f7e24dc49c88b911be17bc2a185790972253c05d9610938b261427089c4938f17ac2df85930b8a5b4c4e3542f8b8612049ee960d0f72235c2a285eea7bf162c23c49c38b8612043b593de805306f40148940928f318c4cc4029805217844ba44538cee114a014c951130a1014290946127365b2c8ed85eb131210142909461002e00a4012801f133e270c4d1897112d20f1439d876b25d2055c4bc8579285e251a9cdc74127364812b65c7e30fd22752b04c401080a14342e784a49d571ae41ea8eaa939f009400f80db2c210a860f682a11f19271e4e789c72c1227524aac7e112a95a6e0dd8946ace35b544a356518362251aaf1d1d72bbd57868029035047a42e2896c3df2bc53d061ef8cc382da06b24e6c3df238205b4af049cb8ae244b24e1c4e1133108fe661823e931326244c849c1880227049f589c293131714b6f47bb8b761eaa2f0c7bb0bc247444cf45e19e8217844a34953802e00a4012801f12e117863dd895312ba26142f081b513024fdc4a045e18902172c4c4851b0bc22484914899893130e643c285e306b61894314965113121fc43c189cb0b9a59c24e5c5cb139a5a8c4e54989802e00a4012801f13125202b28c7d90fce272c4c4c5cd24cd1eee3dd899092a71eec7a0895313122662935c71323c5254e1df83b92d9e1d04a2e89532d96252a4c4cf41128e1eec4c4899099730ae41fe4989a8ba47444db85e9190a005c0148025003e26244b849b78fc21f9c4ea4989a3a2267c4c4927b1276225c49991df073248a44c093f712820af41fe4989a8ba268a4abc2b929f9) (q (ReplayFast.packedGroup 6 0xb60008c49071a0c6c5e4803d005a323a1cec00118920e3418d8bc9007a323c1ce802d8c921d74adb8ca32436370ca6b802d17de08d464c8c2901ee327c24b8dd509f7229440f80b8873b0004624838d06362f2401e8c8f193a084c5f780f7073a08d464f86310dca13ec64c844b2b0a125c45188fb11e217f433e44fb800231242d8851f0a4a1684985917b009a12a40a9850b18522764502813313dd0e7664e800118920e3418d8bc90aba154c9578c9908f2112c64c8bef007a323c2d885a1193e12ac12a8b54871b00f464783f719250bc6247930a83af11148bd403d800231240eb82630b6a16cc2918525007a0c2c17482e703b30cec1c6403d800231240eb8c9f04c6324c5f7803d179216cc2d8851f0b4232440ec8321064630a465187b30f1e358c64c930b22f603d4254850b13e907660008c4903ae098c6498c9103b2327c5f78dc31932125c2d085b11b8612ac55941d98002312417882f3185258e465141d7800231245238ca303ae00044e88c4883af000462485b50b66147c6149161193214a40eb8c9d0c92486c7a8830b192632441c78d6315b20e7454641d7985200046249161193214a401e85610aa6061c2ae8553007a19bc23c8bc91932112c28f8175148500f60008c49008a5694651803d1852075ca35916106360c2c64c8c9f192632443c78d6283af0004624803d18520114ad28ca30b6616c428f85a104c6324c64f87b30f1e2c2c2948c99261645ec23384a8807b011428f8525064205fc0a94001807a30a46508000807b32540e882690b6a158401e81a7000216c42908525058e59040548959293648e206cc65727ad00f60e88c9500024fe402c84fb193a036401e8205011e31cc1aa9444807b00f4ad1883f114603640eb8c9903a2325400093f900b213ec64e86370122111420681d917dd03660eb8c9917de03640ecc497193d03660e88c9500024fe400880d90b42075c2d884ab14e1036627d8c9d000216d42b0820518e60364a2283430351075e0e88c950002075c65193f9007a13ec64e8637046a148c28f8525008e4c6c3258467085a326c24781d903b60bb417a82fb2b2e324464983ab05d10766000804709f6327441f917303b2072c6398205170a250a0ecc1d92699075e0008c9503a2075c60893f9820e09a2608cc1103ae038c64a8235007a13ec64e86370602076c41f917317de026c057534d8002325411a85210a4a01640158bef013202ca5c2c001008e0164048846703b2326a417c30904c913ee0008c95046a147c9f48c990082190c27d8b8518521d7465185290602076c41f88a3105e3f74222809502e604f25c2c4fb0002147c9f48c990c86010464a82350a4a05fc0218153012a0bb4222847103b6326c41f88a3081a124c5f744fb8002147c9f48c990c86010464a823503a2038c5f78ca1185213ec649826505f6041c08681db1822326c41f809b0926597a27dc1d1192a00045c284fb19352e160008ca118522fbc28f93e9193216c42d084d1092612945c28af3063e558a650c51f0a4a05fc021814e970b000428f93e919321d74ad08ca289f7043413441d981fa2fba078c445012900065c28c9b17924d3460880f100a600cc0ec844500024694ad140018002154c2ae8b8503b211d432385b1269a13245e485b30a46157c101965118e651549fc87d10d921a620eccc95170a326c5e4934d182203c4029855d0b6213240008033046a16cc2af876103b2326422495bd040631cca2a87d10d92327c27d8ca083b300043ae8ca30c824d346088bc90066147c32395ed243e1a140258c730cb630a41018ca1060207629a6cb85193600045e48033236a31cc10180552b4620fc40881d701c601d403c8175088a11246148c99009655825c2d661191e561cb308c8f058e2f2460880010066325411a80e317de026c9a6820318e61984a29833d192250c4b5081db0c5e190c5c28c98ad430bdc3ae8ca2a863026ca1a534d979200cc64a8235286a568a0ebd661058e323a000cc9d000250c45e44001979200cc10895a31082234441f881122e618dcb308c8f03ae325411a96a119365aec650800100f2014c02a8c11281231ca000c44517de000424780b301363044085934c80032f242258c99088a147c2b0855316b630a40c3817500015aee5e480330c6e0844ad1884111a2195464f86cf0cf55a86226807900a601546088c731aba50243298ca10db219f2b30c29f2cc1075e0eb9660acd701e400280aeacc332540e8826883af075c16355a3992a08d488686410c6e328c3ae8c9ca86303d45f741d78b42154c9388bef01c62f24b30810b0a1e1434608809b2b4600cc64a82350a3e50c441f910d03ae18bc2128c98acc316842a985f4aca32f24ad1c2112b4559062d08553021a17d25abc529092e2d5ab07c51f0a4a0c74b054c9585823252afdc35b21952276225889c992b323c64a824d17dd32566478c9514c9568e3b08c9c992b083c100820d193a31cc5e48bad06860fcc64a558782160b1a000cbef266a304407a800113ae042c64d55638a52328a077c05301de01e2ab0c5b10a3e1684254842689f703c427d46bd81d61af2a9dc5d3095113ee24884faaa4712c4a0b82479092208c06442398472394a122c2452a4638841238e34aa4709741248fe8848b38f47f68245205d3cc6a91824d04aa) (ReplayFast.packedGroup 6 0x303c643809b01d20d9441f9173102202cc4e2848f092e320463f80ef002208ca077c51f2566109c641844508ce083c0778bc48c0b199cad486ca8717075c3c6800700020e2c302863318f118161768309063e18cc6458c77188a093432081db106e219c30246338cce56a4971438b83ae1e3400380010b62147c2d0838b0402081c1048c5518c22f0418f93e918d653bc3198c6487171a4c0e6838b0d76513c62a46bb8b62148c290851f0b420c7ca278c6b18c2196c31694ef18ca191c319c4ab16ae31721c5c2ed0cae0e2c184831f0c66514460646338c66195c9eb8845107221a49358c5118d61816865835b27610e2e62a8c15049a07548d193d683af001c0008693039a1814185832306360e2cb3c83f7197a33ac6188ce118f2071c08d80370412195c0eb8c15013609ec02b93d7108a26943fd41d7806e0734349860519c2148428f852501422fe4a0781dd06b600ac865805100b221b450288a3102203dcb5e807903ae3372300d17310d90e2e18d83230616001c00081cd0d26181417685b50b660e2ca07882f0d7618041f68c7a8c0309441f68c1719ee180410494f701b11aee65e8ceb1862338466c8c150d7631e2417c693039a148c29086670c5a077c9d846bb82360cc410480d922ce57aa302c5230a42196c324862c8c0330cc66d8c1684cb30f424b8c36800f001c11d821b0c020c2414f830b04c91806003830904360a7c3028007105e0b6435d860104762d6404e85230a4a0c2cb4f8c5518de569c1f6881518b245b419d89c105d630341ad8c6c905f001c11d809d05da00e45a4882f16a60c3cb4f8c410c8231f25a9c03904760274176830f2d3e569c40c883b1d92076c3208d2c905f0744003821b053e20ba5a4c0070612074411d821b053e09961328a9094870d4c17546bb800e0c2435d478d807200dc61246338c6e18cc63546bb8d7630e42d0823b04360a7c2d8826b0f1a30f24a1c6310d591aee2d085b10952086c14f826b04762a2435d8cdf092a338a35dc23b0b42086c14f826b0b6212a4544800705da1aec1858942938f124c8814943806e08ec04e851f128603fc24984952b4e31946858d1f10324fa441d8bdd041a07524a1c51f1a2a345c62f8f2b092e03dc68393e917ad1aee176823b0b42086c14f826b0b6212a454480070b660c2c18787b315261aec473cd170f1e346a35dc0370476027407f84952b4e319440c883b2a5118161858264800f001c11d821b053e30bc30286bb198e16c42d08ccb04d61e36254940a8d77001c61786010c0a32f41f68cc10476027410d829f01f6569c40a916d199609ac4e38b591826270466a4605806e08ec04e86bb0c05180630083f7000e08ec04e82ed006e1814185830f0612339c62a8ceb005a190460c4605847602746678cbd005a214441d860385da0c6c18f8c510a9e3342300c007047602741768c2f187e00b4185830f10a23094620883b0f19153e32081da85b30c2c61242d7868633ea003c3f70476027417682d706b60d9c003803905b230c4619831f188219040ed8837231645b40168c3f2cf2309c1008271172a18140f8832f07c61f241fd8c4285b3001c01c823b013a0714176811b0a9e00b44288855107621ac0ea81db041e080430086030c820b64401832f00a2250c18f88e6928731e461a8ce091cf349461a8c8a8a9f001c4a1803904760274176854f007208ec04e820f0402320c3ae88e71915250e003803905ae0d9c11d809d05da250c66c831f11ce34024a1c0072cf2250a2a7c6bb0a9d250e01c823b013a0bb4673831f1a6a239e32081db0d77250c41f46098cb207c2003c23b013a182435d8a430d1a00b44288855013a086c0e2829f05da0c6c1918c3119d600dc08d800719ba09ac8b040078e0221ac1ff863f1006239c329800694870b5c1b3831b19b259e4673488b8c16088a35dc60905ae0d9c1ad823b013a31641a183e30d7609dc13a8c692752303235dd45518c21edc1a186bb16be31a235dc68d005a1b6c32a885711161aea304c609188a309401b823b013a290c138823b013a2c9463249d984123182304c2d706ce0d6c18d8c3106a60c6c01b823b013a1824521802c8c13086c14f826b19ce336411d8b59232a33ba16bc23b013a182416b89d906360c8c6188c7919d609c48658b53043d27666228c55184a09c418f821f18d621442ffc86b21950b5e11d809d05da074401c85ff02360b5a304c6090476027417682d7006e046c2ff89d918aa214418f886b219631aa4eccc6d181a50240168c688bff17fc7af822485af08ec04e82ed1862309418f8039188219040ed883722da0b5c0168c3e8c13182418d8c308c1308ec04e803713b2046c01b823b013a0bb416d8609044a290e4a18854940b0c6c5e842d7a2da219c112821f18da182413882d705b60cbc08d8c0b2752309a4ecc86d128745cc427438d8b42101c2d884ab0a3e2f745ab8bbe807b45fc059402d84ee507a000c00118920e34016803d063656e201ec001189200b41c6803d191e16c4291851f0a4a168464e894319322fbc79f8ca32c1e0c6c6148529193e12ac24b8b491716082417c8c7319220cf417349438a3e0004624917b005a119c985839d8b621684254402d871a00f4647800118922f2418d839d02e600b464e821317de327c07b89431b8632624a1c4972191))))) (q (q (q (ReplayFast.packedGroup 6 0x71c1e28b448dd31d8430346bb8a4614941bf833b05d5181e30383fb07ee33ba303c2ed038e09943c682f10c06075442088d1100e03bc53283ad0d761c5430386dd0dd234aa303c0ef05e2180c17681c704ca1e340ea8841100e299446883ad0d761c542d9855f0f9e181a304c27d0c111ed628f848f092e34343c5c64727711c5628f8d371a6218f436a868903ae1ab4688848f092a191c9dc8d1c8d7716cc2af87cf0d76349c69b863722a11aee14f86070dd2529a303cb4f0fba2d42302c46725b5180e13280ef18d2319436a81c714f10e363ee8b1685e353bc132c0ef038e099418d838d07ee147c6718ce719c2595c34486550c6219ec47688d303ae1ab41788cdc871b094412a8ce285b330f469685291a15099632981c701de0b641328a79071a342c28f8a750a520c8c696438d892e1b5468642d98b4216c432984ab14e2071e16c81c7040e0804077829f0b62147c2d0838d184a18146348bc118ca4fa42558c5d0c76125c0eb88f922d23754635831f04de2a221c6c38d07260b640e38209038603bc18583230c06348c6648d250cb21c0430346038b4216c432984ab0b660e4c3d98603187a332c6968d0b1ac61e2c3b08d308c07180c69a8d0f04fa125c54f460383861e3c31c899d15f2125c6868cc50cb21b54344870112210e360e38209038603bc18d8c3119c6339c670830b06461a2432c8653197a33ac66e87010c7214a41ff88cd114623ca16cc25104aa53bc18d8ce2838f071c16c838d04a20c6c63c438d85b2071c2d8851f0b420e34985917b0ca612a4641846704262f121c6c1c7190e309c01b80ef191231fc31d849703ae23ec8b980fb01710b660e38c27006e03bc64482ed0a3e3114126820f041a320c5e293e918fe190c0ed8841100e321c0ebc6d50d12125c35641c781de001c00082ed0a3e075c01b81c705b20e348da94ef0c06083435d8bad27d20cbc3da88990e2a20fc60f8d0d22e6026c074849701651ed61768d0b06120c7c3218ccb16ee34b238ac51f27d20bb431e88990daa1a2441f884122e6201c356849719b6306a35dc2ed177a2f7404d80e91e55180ea7791b5006e0bb46348c0d0d7620fc4368309063e180c635811b219657ac1ad832f11fd1aee074809b006e45cc35d8c5d0e2a53bc0594715892e319235dc82322e60a0c074809b0a3e4fa43238bc100a60324a7784b10166317c24793b8871b071c1c6863386a6511216cc1c705b2198435d838d0c66511235dcc55041e3382319c63306860fb462c4633841e0d0c1f68cf6871b0e34107820d17b10e365e0821318c10b660e3944703f20b641f6834307190b6616c8c54871b31641068bd285b308345e841c785b2511c319800700020c8c0e38bd117ba2f84130825522c20e345ea41c78c660c8c0eb8213063600dc6718ceb19c20c2c8da8653197a305466e81c70236026c02983ff0a521fdc44d88f28c67001c00082d903ae03bc3198323072607342d985a10f6656a435d8bdf17ba2f843c78d5d15520a0c5de46bb8a42149402294148d571e3c692463384260c8c12880370c66349418591b50ca633446108d0f038e046c04d805323260ffc59d46338b4216cc1c987b30c6646d4329851f06161aac6658cc50f1e2eda355c0f700da00dc14f851f038e046c3558529021e27ba355c2511a16306c3c7809b00a6464c4ce8b3a8ca716c428f85a1261645ec23284a88c67348c68f86d50f1e2c5216cc0ef0ca6198416c82131a460c2c191831b1992349467081c70e020944303cce11a4a16cc2d087b31a3e1b54344878f0c721aac4ce87b485b3198407785b30b420b645ef8bd9140a0e4c128830b06462f3c5f081c70e022f743d9878f133a245216cc66101de001c00081cd053e1484292804500ba00ac05082d91a563074a53860685b3001c0008611008a079c2908525039a0174015822711fe028413082d9182a0d0c1f68c1685b3198407782d91a461b54303c283154d0b6600380010c2201140f385210a4a073402e802b044e23fc04c82350ca6075c1a88259088a18c437280e92b4e2064477867883af03bc0038001039a0bb42d985210a4a168461f81d703a2181c3308c3b04260b645df8323063630bc022805d188230c40e38701005609440508c3d0f66302c3c7828313622452303c2ed000e00040eb81d101de30fc0e685b30a4614842d09447177e084c16c8c3b06460c6c61791b50c9231046188c0b0c5a09441418c3d0f661e3c549822928aa2d941ae8c3283af147c3c68c25049a083c1068c3b177e46d49f48c0b186e026c074864303b620fc8b98265016503be0eb80ef184a181c100820d184e27545df460783ae1e340778c25049a181c60582ed03aa20fc8b991928c0f03bc003800117f2503c1d383f7186103be0eb800700020a7c0778bf9281e0e9c1374605840227621c5c759065903be1fb80ee81b3082406c40ef83ae1e3428f838b046a03bc0e18605181a31541848c51013603a402b811b18ca181c1038209178231849f48c5d07fe125c8ae46078136181c40a8cda8c0f015c0e1918b0fee181c9eb4605846a0bb410081d5106e20f441f88670ffe45cc8c98c15074e0c2418f8c1d1826308431e811b0e0257ac1978331182e0f8c3e48c230f121c52077c38b046a075c3c6800700020a7c13783a70d260c7c3028c451916) (ReplayFast.packedGroup 6 0x2f6a4cec5d3248926162e89476922b16042b740e18ba64a6a03fc07f0bca131407082c7020e034c3b0865b122a467c4c287cb133a1a143ae876505824d5c3d583ab0b420f841a2856e933b2694a5684a7036e2c824c2c07f098a0b1c08389150cb6484c36249118ade01848a940e181c21c56b198aa481c301fc16380d3020e196c3e4881d07d2184c07094e90d09038659183552a2d01fe33786b101760a7caf7963301c21c545be8b7300fe129c5b6471581c2196caf786c70c2658cc33786b101760a7c38a80dd020e2444342842f122b162c23a471581c21b242f395ef227619bc35880bb053e069425394ad16de2dac48a84e1085e10c468e856f0b162da2070d5ef2c662a9432d86c90d8e184c25386232bde25a42f58985133a0b044d280e107be0f7438a87eb139d1c560b98235236a1a14163959d088a4834071810705ca1d74a6b8715138a125c7e78dd113623dca4e2ce171a9a381c4d8c055040656f238ac2351eda372c7e2907b1cca015410182f71a05038632d86c70c46189c30986c901ba1c5408386850b1611d421d80e100224facace895902aa49a24d2c7e90fd62e0a4cec4ed09aa2dd24c2c7eb16dd24462538911130a24545b649859cda436248acb6f16d613844044911894e399c7368b21036e2db244cc7e5113123b61338f2f16b1234e9ca815086cf425c1b3906e9177003c979436786ce401244cc4ed11764dca290c5211b0521a600892e4908b0584aa392988ff7197434247158042006c99980e086631dc41988abd06621c5454b4779836a278a38ad6830ee21df41d8833105021de442288990e2a21a43bd85bb157223340b087fb0f8a069cadd8cfb2c611fee43483312d062ae43fd88cd836e293a44cc8690b4a1f6493387e90fce0cc45c6486986622884198968310c306ec55c484587760f045c447798b4a47642dd930306aa2562301d18919090cc630183a10ee21df41d887790b4a4764198884512b221841aa82e523e62b2c0db8a5090c325643be884f86aa0f82422c77d0ed3294c0db8ada866316948ec860307421dc43be83b10b7616cc2f3930306622b0456d87e90376289492e858f0f8a29b4a68929115350cc63be87790b764c0c17283310c060e843b883b10ed21fa40dd81bd0e2a21148f9925d144521162dd93030ef61df42d985e70f8a41bc1668a99144627942c7816123da534411996308ed31df43bc85bb26060b942d291d90c060e843b883b10ef62b2c8f982cd0f9641ac55286071f4e07dc67d835902c6069a290c5211f6d182691c8186866316ec2d283310ed24c0c304482f826628ba3dac66508851da61aa8331876e0cc41dd87710efa0ec430183a10ef20b948f98a9887eb1fc49d343318c060e8441788450ed21ed43be877905ca0edc3b883b10b7616940d481ab270615b40b093950eb2218419883f5109d21861fa906e8f6b1ed43be8a528ed31ed43be8a53105e0edc2dd81a902c21df456c83c10c061df43b483f52da228fa422c3b70b76156c0d48844909f1f549d48fbe908b1df458e482f8efa2b023fdc5bb24b91ed63be8b5c8f1b0124adb47158f961f0c84b46e9850e0a3c7dd460f9f2e0a548184609a3b22562303c29505123a74add8ff28c071df43b882f107621de42dd85a515be180c1728acf07720b3483287c520de1824530860f0c0d1aee43f888c8c1f0fec0dd85ed037a406c519906713ea042c59446098ee216940db8607a3b22c42301c5a52c0a47643b8951d14c114861088f1a87db29841c5c1b513e90bc61ca8ade85030e6455742658a4a58aa0ffc4ff253507c61e29285261907be35094652451071e3508a8881df271ca5d8d16801b3234637820317c5002e01b819f1309001e003800105da071c132878d05e2180c0ea8841100e20fc8b980ef039a0a7c2908525001a002c07d89f30226045c05080590056011c05c89c71a2e346468390d503ad002e00681f10502001c000837305da071c132878d05e2180c0ea883910c203bc07d82bf001634ac13e81ff190d002e178800d05da071c132878d0c06075441c8861000e000407780fb057e07c41408373107e45cc41b8867038218f41c5884f0132002c0048309063e07fc1198ccf1a6a322434387012bd607bc307438b81de0a0417881c705da09943c6860303aa20e4430800d000e000407d82bf107e45cc0f8837307160fb431e82f105da071c132878d0c06075441c8861000e000442080fb057e09f40f8828106e623440ff9413190507fe2da856106860f840d380a100c607fc11943ed892e123c28f87b50f1609f4a2a8c7e8717457c0598687013208ca006c60705da071c132878d05e2180c0ea883f22e603bc1c580fb001a595c36a87b5017100361c5829f0a3e30f4a53884f0eae02e400280091a5a123c006878b1a150e2e1c586d50dd634621c5cd2b0dbe345a140c2ed038e09943c682f10c06075442088d1100e03bc28f83f319f233f4140863d0d121b548af848f092a33d43c5915119ed0a0667c8cfd19e618f40eb41f18c0e0994003800103e21aec1c541f183e20fdc66c41f181de07c414083ed19cd07c6077855f0b661f5c0f881c70c120cbc2da856119f606bc58d460986a62cf20f8c1f107da31e20f8c6e905da071c132878d05e2180c0ea8837231603bc13c87150c1207c432b8d228e2b)) (q (ReplayFast.packedGroup 6 0x31ae31186c698d30b047f84c5f81a6557a62ac0d32299314633b86fa88a713742294c498ec615ba59bc44d17a92cd659b8b34988f1434b604b398d6e518a59bc7eb0fd22ce259acb370fce2cd2622d1d112b1310615584ed0df530fe27686f88deb1a8437a4c3ba662035c0154c398d6e30d605e965a986717442fa4b8f971e0ff2617c0cf00d52e961ee938896f71be448289071166477c8c284b696f31ad437c4b7196f62de45d286b516e130a628185fa975f141cb194b7b96f62eba5bcc6b90d662de2613c6210c4e1b1a612c0bb16591aee1dc8395059a1aec1fe4c23837628b235dc6bb06d92e4639d8b909843030c95e4c1f8fbe45025aec3ab16b930768e79140983745b48ab42af85460aba60cc4cf003d305e27095928faf1d043eb4c158d664fc2522c08d165d22b694287bc90033c7c1c04795a5e6024a195d17d06550f5e3b5873b02ba0f5c8f28933126a477c43c879526fe1e6a2cad2ff0b2a200224cc6b30ed6172c35084812c1a22b4490849888a715ec03984528987162452240a380ca15742de84c301450bc61d082f085030a0455e4c139b823d8410890b298232c4c3ee8b10981f474c3d64c0b82da0d62600c1bb12892fbe2d3838e923b160c0bf891c97c30c048114bdf984a314417c8c6a97b729b41668a6a97b333eca22810e97af39e417c8e4897ab015432b937c97a740041418e9297a31ddc1c74bcf8b46169c0544bc988061014263801e978b2a9452e80c315fd2d3616f91588ad3155c2b445c78b8e48d2126d2b10f61092e12693cf04960944707424d9cb23d8412690348bbb17745a64bbf977e08241038d4e977f350c1098e18848b351c709820b1c7508e61228bbf178a08ec11c4bc5977e3ffc1288e2c977f094c12a823d1c49060628f964682f30604ad98178977b006c0078154854359d41504bb78b062e3224dc4e90812126a44fcf31113d2eb611595b5172702940d34b918ede08741e994bf26912e362ea92af26ca5b0a2a0c5d50a812e2e76982551be12e267f78e2f04aa404a5c2cb85047609247714b859be608f46fc4237846e09347184b839e8e3fc41208e42913f227c5bbcb7704b637aa5bbce01048638825bac01127552dbe7078f4704763cd25b6c04302992dae2cf85ad0f552da614f93b3049e093473d4b678b9e543a5b2c0bd16592d763bb8b578bae1eca5aac5b90b4e54d25a9c7410fa12d4692e85a724cd2d3e9318c4696931d0419887d0968b16dc3e584ce85c30b843854b438ba616048fc4b3f8a16129a59ec0bd25a52cee2c385f4966350b45244b2f8b1a4a7a591d5c727c12c863b5836b23ae4dba58ec5b90b4e140406984a5008e044258dc7710fda1ec20abc3c502ad29160b08186947f1df41c842af85660abc5a1489f9e623d0c7f682411c7908b631d83f1113e1aba0ccc22f0d2e08b40cc85bc87130e24a644a39824257041d48154946f06f44ef4a05854a0ff23cbc6a10fce1e5a4d2c3dd267520e602c84c102120e72347c317296d144e3678b6687e318ec01d840c873b028406d41d58982144a03dc56f0b62147c2d0810b07e2269403d8be909524c2a03dc1d50d1e041c5dc810b00962f9c0ba839d180a20e48da807b04062fb241ccbb9180211ec60186e3089a291203dc0330a3e46d43238bed084a0154222807b101a20e44d48a390d4a28da405c07510165042347c107021616c42d084a90d1d07560838bb90066042c0b9818700965584222847b236a2fb402a820300f6203441c82c10a3e149411a81d505da05524d2c56f134a0e76085839c939f18dc108910c934b0fc42b785a1021617d4083868f0096061c4e789a493b328bc2768a30939f041c08589cf13b205d408585b512b206a40698a2f1462271c27687eb1a3257bc68e49d9987a125461c49cf97ae12545ee49c79462287c35b8a2a938b08d416049a58ade16841f8810b020e1a3c02581870bea210e57a8715837628a2347c51f290a5582346c68d0512088a329c5ed173d1166007842c87e3041c085856f08b22f5c68386530b62168425284750d1e2b8c2258d1515ee041c0858bd7236a3204683803b0b62168425284750bea038c38a8d191a2e1b443b083f08e2b038c32d929318be080c68b825b12625852347c10b0ade03bc32944598ade194c08585b10b42129408384750bea116434780ef020e2f542268d09021616c42d084a50e2a342c37387611a211a3e08581070b62168425284930892111c5ec868f0e2b2e7c0db8b9101a62cc2347c10717ba1b9c3b08be28ca7042c2d885a1094a041c23a85f518022ee45ff844908b32b8c5748b9109da034c0db8b2e87e303bc6888be31a3a34c401d92e9089222945c9881f102606ec03b800501610d162f385e50d91049638d870a812f175c254407f805e210a006d58700fe191c32d8969058e0b04342800d039201346e1865304be098c1f880970d8a1b24347869101a64c5c22c85bd032e0f9a04bc6530b16191c32d87cd08d2025c0d2834506ae1c5409281708e2b07241a2830b226e0f8222cc5a70b4a034c35f948e801b01fc323865b0d0a11642c582c1058e041c8da87150d9244ecaf786c70bce58cc3488b27034a0f7c234918f0b4212a49b08187154a00344d2959d06b100360068d311a3a302424a8b3e8e2b0b1c069944d0ec21c524d8c1cd2afe) (q (ReplayFast.packedGroup 6 0x26c8c7881522da48448029581236e089414390bd0d0e55d47df5211846a3704017918f103220ec6778cf104be42e47b0863d221a080c7df85872c31482e9638bb315c628a40398a70a40f42e41378497227547ee0738ea8a3af03f44f551cf892a125c85591bf88ce428286ad0d50ba21ddc3d851bd840a42ca8ddc7551ddd2ece5d990aaa30b12548c251a3a142125c07a89eaa33f42f441c8ea8a32b06d452f518f81360394057518581f227aa8c0c33d242144ee8be90a09767125485c4b5b898244f22adca1f043a28721c5c3552891062e0c5838b170251bc9ba93a716b6156cb038bb28ab72e049ba93a716b651bc5d98b8126ea4e9c2ad8b5b95ee2bac584840921423b2496d8b5b2d5e28c22adcb810ab640d44a6c2ab0572299a2add3750ab625348c081a68ab74e9c2ad922724e216949f7913b1f7e2a7c56281ed14e146062d391d8a2cf51cc57083c515810b2611a82c8a2bb06e451a5153a2a62a6c1dc8a98a2b345641dd83c915c1456654d83bf1555455eae490b2a2a70eec1e08ac09703454c4f98aa705522e028a9c2c7206a31f663e82bd13c131f61568c7ca29b06e44f54c298b0a30a2895ca1f0372278263ec2a713b92ece36490bd1757363435986b5154124be0b08c7c8717062c56d8b0f154a0eec84b8a7707160f7c589892f267d2e06163903496fb2df436490bd16e72e0435a8b7297032eac35b8b8096fb2ea45d986c9217a1ae45be4c4581fe39621c5cacb154a29dc0f68fbf16be33ec47f90bd1d520a3c802418b83160e2c622511d94ae29542048a5a9b1b2c5c55586b7160922164ea8fbe909f46ec119438b831636341c543bda37e16f21c5c38b15b629741de914c8717062c4279208831744ac88e818b204642e20c5c58922a60e2c93393750b9a062c57b8b0915d610243a0932b2141062e1c592670b9a4dd48a9818b22762be20c5c38b24ce17342df937522a644ec56a8af303160ef41ab8ab30e2622148a8c35515890e2e8a3838b21721a848a85153aa9e45328a8c1b513e5453684b835507c9451e0da89eaa2771d042c3932b217242843509530a23b44ac0d88a33146244745145137836a275a895ca5f14ae298488ec6a1217144562e59570a20743644ed81b9143143660da81b113ad435683d90b8a19327dc35a89e0a0f741ec5488af70d522c5283dc1c722aa1a9457c41c78d46071a833d4cd228d408e588950315e900b68bf802ca03714a47314ff393de3fbe3b588709fd3081c7944b738d662dca08ac50f02293f5e49a887912013f1626e85958af61cec2ca449989ae12622cac6b3086216527ccd1db07613db615395aa817b1ae426c80bd28f93d7eaeb8b2c9e87096c82f4f3ba04a0bd47a34f35803e034c7eb4917807e245a798d3db2a713cbe28f94cb292a15ba76fc42f089d305e3598c1692930f144a44ec9a5b62d6c2614c7d98fa499a74ec2ab245e1ad4a7c4e1389ae384a736c4d5285d381e2e58e069ccf1964b094e018ede3802140c2f10501144e31885129bff175c2554b7796ee09546ff4e658c6a4e6a712c10b26f137ae36c8dea8a8715842a14c7f841655ca4e7c77d18fd1dfe01989ce87e3125c1f842e18efe0b82092c73f0249388601a92e89c2f18dc93548fd821648ea1edc35b11f90f3e1e79236879b0f641ed4369879a0da232ec6110cb9384e3f395d29c0f1f74b514e0187a2520a6f5c28f22393746036963490e315d4a70432990e20ca48e34dcba51a1b1a18ec31d063e46ba03ec6b300fa2e9a61ac6b91869360e95d831a8c1312fc2b744d38902134a18dc16123da1822184d0271f320c7c18d8309063a07b481e8f3b203a3b7c86591bd2bd13066201840518312ed61e087dd176935c6a7287969a9b0efc6924d0d8fe64e9a3fdc4690ff5285639387ed2b35248e50a87e71425134e26992dc8b2f1bcc96789070b2e248a684cd091a19285e3f587e9142d107628f841d0ba634d689a960082df1d0c907913502dd34ae1e293009a3b1d142c0851f1a39349635c968127e9348e35c894f2c853476b0c834e9a1b1fb43b887410bd2147c2c085d50e4e48649f593b70f5e1d9c8c0831d08d205846864d1b847e2d6268cc4c9003d30fe3508c3e9a2b1ddcb294d0d866247041ac4d098e4e341e3f6877124c1340e0658487044e44aa680cc7d0be9333e18e84c289cf139c9374c3b82c217a49988c3b199e00aa67ec5a10b6212aa67cd0a31eae08147da4cf781a6584267ad1cf129530761e487e105563072679c2ab2d51339e8a0893b112e0aac1e483fc99b7175c9914cd58bae47ea667c5452c45307660e83fc9993134495f4cc78ade4624aff4cc1abee32e2651c3b9197132861559284993f14342534c9dad262cbe0468761165d326e9428952976b24bc1b54bb1976a2ec43f487dd176532660b081a70b4e1eaa64ac88f07f9324eb3a8fbe984313746104c83a5ea320c3a5913c83ff173c0ff4c91820e4e22647c22f0022079a645c3a72c6d322674a92071fd1320e1ee8d708c1f183c74a46998b461a62640d2f507ba15b49734c7f87ba06541c84b938d96503c5c94c6b8036057c9974b638c3a31aa437d20b261d151e1dc83c116c515162da81a6860b0b3488a830510de151c2a2968698fb169c0d34c7bab0e069a63cd50b0df131de1e0829a98e74754636d3990d09) (ReplayFast.packedGroup 6 0x88c80280752156129c375804d0bfa02ac13f90b30c62084ca11427f9cb209540178063091e03dc05c881f100e205440c880f22da088c802804d0c9e33bc678827f1f7e01541038079088a45ecadb82d7a9ae592a13fc1c90c9e1004349865b0c5a0134a2995a91b8605a43a48233198e1d6c17040aba15642e485e80ab0c72569485f422384aa1a2c11190b30dca250a03ac48f04aa0b5c85e80f719de33c403a90b30dca084cac185fd057e428425084a304fe3efc9eb82791d5251d484b427f870e3aa413f9679212d0e1e33386930982503c9d491c30d9901d641080f7005e196c5ad8ea900a6026c1c38fbf040e09ec03a81b101890e1e32d8649227244a434242d7aaba144c31d86392166428485f804d08ca52dc397931a84975724ac195552509031e6e0903500c6123c7b08033041a396412580f70172206441d8e17018e50020ebc1bb1455071e01994350efd062e0db8a5e818f42cc320875d217d018e06390b91cb2018c8558495031617ac0e38af7108613cc0468ae2838f42e472c8063215612548eb40c7a172396403190ab092a031c85986e315ed031e6e080c709f6111403190ab1cb242e424a81d70316071c8508dc306ae1c520e3c64901f200bc24a863b2536498c7108235000a22940f388130092484c03b40c7a172396403190ab092a062c57184f315ed018e0eb8e592172062c2f58063021a28348598631018e3d8402293fd2142125c4f582d7088a0fc494f88a3046a09244789421200a193425687ad1f7e2be432b81c70cf10b5e048805923f5031e0c585eb03ae018c50690b31cb242e412d80c7088a473c233929f2141031e2f590d480c7075c72c90b91b8200bc063806301c6042c754809b05ae42cc5c090a10c9e4c2c8b08dc329ae149c11a82ed1df2463c0ba8819105604f216bce5903ae018c0858ea90136038c85c82d7088a119485083678c764db216bc1d700c6042c75480c71cb242e40c585eb22fa144485084af092e2df2146c46522f9018e0638e591b8200bc0eb90b900c63aa4072893f13d6125c85091611b8608d412f83210616463c8028ef920de205408d95ce80c7031c6e081d7031617ac71290bd0a8642cc503820b1f7e0b5c256806303ee425c802833d051a0d9c1c38a9a942308d40f34a07831606f44ee45439b82396485c818b140e11948d140c79cb2370401781d72172062c2f58f6104b613ec503851101c6042c2578ea900a6026c8c78819102a20ec4109615018e304c101819f244d13ee72c90b9088a150c50890a083af396485c903503ae482c85541d7988a396485c903504aa13ec6e081091d5244ec9fe90a1007618ec5ca91931032207c423880703ae42f491a90b301b23efc12cc25906aa2d7a89dcc4509f637040848ea91cb242e481a82551ec209bc01c8a892326125c40c90a110764f4c70b90b289f7134462280e31cb242e481a818b230a44ec22284fb2142119485986e525c944ee72c90b9245e44ea8c2ce59005e038c85c903504aa3d841069615107e45cc40880af000a4b72622d0351cb242e48c290ab188a12544f55185a30a370481a8e592172062c2f5920704de4ff48508b950a31481e8c28dc11cb242e481a8255031617ac54491cf0a31461672c90b9206a095407b918513d6277c8558497240e428423290b30dca27ca972c21314f14b760dd8074a5a7203c03b52cfa7a24e8a1a4c3490add283623890d4936726cc50652858d9e50728bbc09d0d163be4356803722ed150e6e0802f088a3d8412d8543206a03dc10689a9107e45cc408966a8a873d8412d8dc1005e11140c585eb0a8642ac23290b318261dfc41f9173231e3aa471290bd0d9e4e322a1cf6104b618f46e0802f19de33c407c849522ea02e485e88191076443460982030cb63efc2a1875508d12e5622291cf0c760fc412a84fb11464a1420680e911f642ac04e8ea9172a401294fc3f1114623ec31d818b0bd61034289809b217a389475440eb813603aa94dc3f1114623ec31d840d0156027404d90bd200a3aa494cc25f17f14a1601d80ff092649be99c80b881d703ac5d9440d8076589c206523b81fa42aa5cac471107242cc28990bc844702745ca82231f7e09d491d44fb8076095424b84fb07e149ae07a80b8a4c703e4249940294233d846e0803b092e0fc412d8a11114a304c101881f1f7e463c91dd1b51d51091e04d80d900ae091a91bc109012148d632d9292a45f42ac01780f7031617ac12a863b092e02e440c8815103e45a441088072b06075c85990bd0a2212bc2608ea900a6026c064827b04fe489e7df9455212d2ece2238bb2a2eb02e48ba80aaa1ab043428c4bb3892618d4a014b818c62125cb124b7d8136370402980e3005e062c0588815104206dc0634a078bd6146485580f9092a28342798a068317062c81a90d51681062e91390d51702062c5d9850502163aa457f8aa516fa030c9828a5c9767435457a8bb31cb1489e91390d515d22bd45c08b0f09d242ac0868b412069489e86a8aa51b822ba46778cf114ee01cc51783550b1e580c565521382ea3be286acb8126ea4352905c4950dd62bda86ace59031643549059035240e2bdc54f82a714e1482e5c0920b021a58ca905cb8126ea482a908ca9f15e2030c52b520b8316435472c8b81046a37040c5835b005e482c283810b1d52)))) (q (q (ReplayFast.packedGroup 6 0x19f206fc10d058d02de85c804121663964318802f016e3efc06f90ab0dc603e459b40df808242cc05b8fbf0cae018c03a80f7217239640178099091e33bc67881191d52026c0728b810162428440c84a10946211c47080df0522401484b825f07024ec208cc07501ee018c85c8041216639640178099091e33bc67888fd29aa4a6480291631032211c8b488e12b060a1485090970942128c0d187cb0b7902de03a80f7217201048598e59013250245af84ad1d52401404f80e5170242841a98dc28133010485980f71ec20264609820511090266031807501ee42e472c803904b6123cb0a883f22e6096405b80b9200a026404d86cb1d5248ec47e8b5b29aa198c97a4041a17203dc031865b03ce3efc72c80412526088c03a80f70c92092c8028249013a1a2c32d9293088a018c2478cef19e200bc8b18819102a1d548b4916d07e223dc77b8b2521423aa41ad82851b8611a484b8353034a0f82020c11900c601d40f38fbf1cb242e42478f6104b6080c6e08041200a09b43458259102a45b447b8ea9020e0b0a020c1e71f7e04647b082031b82018c03a80f71cb200e485c825b0cb6123c89e80ff1d5244a402b809b0d0a02dc32388190082428208cc06300ea03dc0f38fbf1cb2196c85c81191ec21924949824b200a07cc111cdc1044611b425341f380c6123c02a802f03e620648b1424b84be1a4c64741f3888a45a440783f1117e428423290aa8233018c07b8e590cb642e4247825b0072585441f917304b202e405b9005013644f475484c101c242ac25380f927d23702020c0410231079e07b865b19de33c45af81fb00d2019c88994b10e9a1d9466341c1a5a62062097c25926e24ffa08cd169107607041ff864308221ff40ed8527023204bc176960b1df103de85e807500c642e407b81e703e608d485c8689091e092ca12946b284212b48b090b30c5e19347df90a10caa42fc0e183ff13a20c2c1278ef883cf03dc11a90bd21720a4c0f381f3a00a092472c41e79b8242e403a8063091e12b47df81e7216618c4105916103e5079e03a84ad1f7e01540e18063091e192490d8e5903ce458401780492142129c77c83ff057e3aa4072809b016220648b487fd1baa046c85f830f20dd0afe08582c2852703dc125d0b91ec2096c72c41f39b82092c85040f7a17a42e403a8063091e03dc859851311ea23e48b6916903e60a4c6e082bf1f7e0e74802868d013a39621ced6b904be193432790bf214237544e88ef8857f01146778cf1095a017480291b71d52041c6ae94c1012251140b2858d23110a4e0f990bd00c6123c28988fb22e623e48b488ef11ea462c03a8cef19e2560c85082bf1f7e082c63f88e1282e42acb1882931d521284251825f212e0e04ada42bf80ea018c24784ad200a396404e802f016d07ce0f990bc84b300e48cc41f380c6123c28988f910763d8447d917303e63efc10296151cb107ce7b0877f1b8201d4031848f288a396401c9529016e026c754833d2c36572a07bd0b9217a01d4031848f01ee192472c81f31b8256e4b5c9005013a510c7df868d10aa45cc05b80b5006e00ec0718ef9214258e49f4846d0ba6493404a41f380ea396485e8063091e00bc0f986490d1212b412f8fbf03ce486c8b081c30cb201248508ef907fe18ec191830b217e093e8378dd50e024d2a0f9d005013a02dc40a916d236e2c9475491b52c6103de7b0806300ea42f485c80f71b82396401c848f28863efc07f8ea901361af405b90ab10320434238883b012a1d740bf90bf06ca3be207fc107058d03de7b0863d1cb203fc07b8fbe81ff00cc031848f0406500441f917324d503de7b08cef19e246d43308ea903f6514c04d80e500d2019c79591130c8a4602016c09d005a02da03ac075206a018c24790b90a8642cc37280f72156396412a80ff03e642f44ea8fbf041229e20f9c6310a2645d447d800322e602d207bd0b90a8642cc31890350dca03dc03a8063091e396412a85fd03e642f412c8fbf0412195c27d900510723aa4074885e83e742e4031807501ee150c72c85fd206a095485986e5091e1a2432a851311ea23ec403918b22da233c8b98865049e3efc104827d01b2579473382bf03e63aa480284af01c601441ce424f808a018c247805d049e024475480e3013602d22fec075206a2e548df454381ee01d403186492b72150c11184a705ae4fa22a1c0f700ea56e4324804500c633bc67890bd0a86129c9f4846d0d0a19749f6964a8a8742e481a8e5900ea03dca128235008a018c2478471049e3aa404d80e9016a207c4038f3f2aba18e485f424f80b248da111c471246903de85c903500c6123c7b0824f01ee42ac11190b31cb203fc01c89311c2d13ee345827124fa579a13fc4450121088e85c903501ee42ac3758f61049e18f403a8063091e396413784a701fe00e49f480b922ea174c40f90bd0952201c24386ad0d164b8c80240f7a17240d47b0824f00c6123c72c826f007203dc7df822321661b941078e1722be20fc344868b22e642f480280b701324b8a07bc039206a093c31e807500c6123c10089c9106e20fc420916d22e6201c9a180f68447510c03a40f7a32655748cf9004818f05fc9e640aba9ce02c203ac0c71b8240d4031848f21723964017825501ee02e440c8815103e45cc477884722d2203c8b6880710c6) (q (ReplayFast.packedGroup 6 0x213c1638b0f0ca60174083810b0bd9017642782c70ca6005c0f38825095a0a5c12c805d288e043430886690132179c1ce8ecd2b220d346638011280d02665d887ad0e4e211c9a38098852f213c329801703ce2094256944503ee1b3414b80671dd51a3600b81e7039619848da94432882514c60c800f003201a4033959117621d143d6935726b61a34393875b243e167c2d0846f290909661a1829683cf005c12c940916be079c4988bb083cf005c0f382590cce07ec00786bc84b3005c0f3869903ce213c12c46998396198432491b5183221bc5d8935b25061a64607468d8bae4d6a2f6c5ed0d1924feb5f8dea92630d544e68958922b16f41c080a50d9523f60de8b0e91f7111428c48f98ee2495247ac65b16b523c601992b51351005e00b807491df016c48d48bb808a52da442c12b2471031e063817f1175005e00b80408d7b1af43d6484783e6495241bc6970d9247145fc88468e9307940f18613197d1c6e0818d4a892b16042c5917a83e716946ca40918b4a4be200bc017110a195400bc49503921eb47be864d2c721c6c394830f2cde370c0f4825f002e011416388ef021602449ec85110b161d7423c938724d2069c4ac40918e9202443648505100a07cc47888368123024438a48f18fd62bd2477c75d013120de5d087e3173d026641b809915ed23b632d913c892b1254467c655110b1f9c3f58b10892b0b1c24a865394ee1fac53c44958f5a12542eb87b10b6e025c0868884892b1eb4393875d0a42043424a88370ca633e23cec5a72639125604c84951afe4d1a24ac79d24ae233c1018f5b092a3812467cdbb092a352a45fc161035d228e1ab8958910b1d74290486586ae5122431c0672225217e3338b5f03f600648e186ca909f1b5c368d0ad0da242ba36bc6d70dc242d2348c65b0d921b14a58869125c220123cec79d1b6d211e33284c890730a1c7ff4837906e429437090a2906f1b9c37690ac870b18441c2479d9eae080c7da42978f3a42bc7518297211d18c641b909b089a36d20a9c1530c6120de22384491b711a368518f57042236da0a9c1531d160a14749415385220a2c7c7411f823e05ec0a946319d3e3ec41438ff8844742bc7fe828f1d4507ce34682230c623ee204cc099214a07cc72942238d1a088c10590ad092e39423eac58f06b11e763ce82111b7a356c14b8db28f3b3d7474282971ea91b3647f81f703f208a4ac58611277d19ee32b86370cf64e2c9ff45218d9a14823c4c7cf2b164ac2366c6cd040a082c6b646e9a3e22dfc3f18b868d9b3d646dc82031f6d1ab628f89148d1b426c6da820b1f650e7676685e7265a1f54144c55929a107ce249909c83cf09b468d4099a9da12542488e4c812302447dd8f8f051e3a2a048c0910dd20a247534091a0020a54749407580ea07cc2e887b1012216dc3d68099224612ac02693a72635024604881e700ea07cc2e887b10f5a026432680410d9a40bc3b88773073a40b434694f30d911a3602086e115ee2bac8be902908124e9c584439d8f3a26041ce8e3480eb07cca2b8099012240bc0f3804100ea40b43708b150f1240cc3ee8b171e7e0c8c6cc8b492cf23e5c1058a7880eb0264048902f008238d41ce807515f1103653d8837155107ce0488ca9205e32ac02081f3205a1b8420687ad0e521c9c5848aa710720d542c78acd2c324a2c53c440d8082024481781f3205a1b8432a41f38082079c3468041013219540f38091205e0104373902b03e6196c324868508ca40a431d84450d2644f46478b5b09fa38d411a8e95073a026c206468d8f5a1ca434686ac90771f8c58b4839957628c40a881331db920de0f68ace902706ec51940e5813603945c0474994ee1f8c53e4715954a1f8c55546cd83920734476468d8f5a1c6c9ab865b039a1a4c4a3868c8d7b1ca4a5b46ad91da09acb37468d839a1a4c60746898a0e31b233cd51f154d195658a87e9161d190e00c8011012518f68be80e122f518c624b8e148bfb3c7c400884e8a87542415482a513b9144e4fa87dd13ed13ee1139132898306c453044718c3a58fa208c5e92cb90f3e89981ae870b4a740fd42bf870a1c2417541e783ce515c0f38091205e40c402086d1057e2c3a0f3c091205e010481886d101320f3c58a8789206601043ae81e6879f0244817804120621b4457b80990f5a1c9c9859029092e38d21cec497092a40a4146902a861f370c161c5d725f21ec215fc7e90fc62c5458b80b98bae2c6a05ac04d0955000e05a800301710a4e0ae83ce84ef4a74a03427586624c3a12cc04103ce2c549888b170fc64744587424f800e2fda111cd4b1b76125c6da41f384d608e45ac41e78fba1fa458b8b0f261e465c1918330823333ac66e8529186103e63308765237503de5e9827704ea3a9a04cc099008102de22284288133095c1378b5881230fec02040758f121d748194063888a1a12020c07500c6123c85c8041216618c472c80990122370405b90ab094e1b8c32791612d72535c11a9177200902de03a809101be3702048c0910132018c03a80f7217201048598e59091e00bc1058fbf281212b4b3c8ea9200a425c124916322fe509a048c09900c601d407b90b9008242cc318848f016e37044ea80451f7e195c06f90ab094e1b8c32791612d7208d4802868b22de1ab475488f9020e01644778091088a) (ReplayFast.packedGroup 6 0x58426d5cdab14c536de2c485cf0bea13444849513036a27a44f189f713da10c43b583cb0d661ef4499893723be22e42598591239a1c3438989ef02fe46ba6accac519822b526a6c5cd2c8922a60da89de88a719dc45484529a7f1dbc6a640ed9a7e03b46ac4d3f820203cc07d8d3e9b6b3b940ba8da29aaf21f4acf4c1997f24e22591c2b3055629fa494c2111ecd232664489f286ef1a842788d16822b295c9b98a528147161c46492150fe20ddc4fb8d7f0fe20ddc4fb81150f0a24a41d888c90b9e161c2f181950372544c0518a3486ef045446485870fb20e4c3b58c1906ee2c8c6ca95131aae1acc3de893b112e36ac65c89dc9b570af40da8d9d83e229426cac3cb078a2942591c37706aa440a1bbcc19022a1e1449483b11192173c2c387d90bc60e4c0ca95131aaa028e0b084c324ba58443a98b2306ee028c3564d718f0a3e6260cc1150f0a24a41d8839313e646543ec8c1892531fc449489f71ae235fe0da8a629ae327dc667915c9abf0acc15e89de92531f6408a892906ae440a6abc9ed036a2962494c9290726333c6aacd55079244aa2cac5cf03722424a898b3b13ca27a44f684d10b2935562a18c9b225532260dc8a3091931fc408a87850fb20e4c4648c7f076212d46a38d55157e298c57d81b1146a0d54aa48d5715551e5e8ef8c890f2d355e35082ab07fa52bc446871311662c34a6f94e3160935566ab8d5f14520d546aa4d5f8362295a6abcb95124247ac4a9836b15322e5449091eb12a6355c1aa8a1e9aaf2e5449091eb12a6355a6a3d46f23b6328457d8b051b1a2b4455586a109ae0aac1e08b8e994332ac5628c1d153d12d658b8abb15ee1dac3e08a5f036228c41aa8acd0bc247940f88b09126e0a7ca71951111722c0425a8aea8f831daca3791db16022b3455385e10f822c24a888aea98ff31fc6508d4714c606c46adc3571469351e1c9876b1ab6295c1e581b114520d445628d4723c9356e1c98b95124247ac4a9836b06a62a626abc1b11499328663f946f19422bec3508c791aae0e9c54a8d8d0d920acc160905a9aaf0e4c5708ce7a2ce48a4496889719cd31e6a378b0509ae1a848ed8ae11556363491482ab18f132861c98c7f195632846aacac506d60f146a3c93b112e32e45384ca1a8de2bc41c991db15aa456454f8ca112a932aea378b951c0e24848f58953154131fe63f8357146131fe5098b170ed62bdc1c98b7f159a31161b583c51276225c33c83fc96ff51bc5808481162e161c2f191db0e8a05b48ac8aa70d724fd4692893715d622e48a2850f0b4234042b780bb2aed23263f881150fb223246228cab1a8e31fc5bf8a6298ff0e4c63f89d713d62e5449091eb06d60d444f24c7f87260d4c6a58b9518fd352e49091eb06d606d45284d478726333c51a8a29172a24848f5836b1a370d4c5114cab8fe2281c62288c90fe204543ec876b06a634641d381b913be27ac4f28cab26dd34660dc89e713d627949148caba3be24aa622c8c9125327cc6098a31199e4652464c7f1022a1e143ec839307623114464892918da34648ef8cab0f2d34660ca888f1266323c51a925d076e339e65c8a7c991f254c1b591db153131b657d89eb23b60af40f88ac492530e4c3ec81150fe21e141d88c4511924534636879723be24a2636c3930fb204543f8878507623114464914d195624a649591db125124ae499836b140d24a60dc89e4919331b46738cf90d421e5c49589291192242c6478a63149e276c52d8e07057a13c43898a590dfa171c33791e114a91e5e5ca8797157e1c4c5864cf995f628a45598af30bc24542673cc6d18fe32ac4998c8f14c628643b591e9197f0d545284c8f991e440a655d1df19122e5427889f6991f1a842e58355036a278c4fb83d713c9322635091df1ae22f4a63fd14714ad31b60b99102988b04543c283b10fe21f641c98b1713e606d452f8c19a3b62b342a181f0982706e44f94bd3915e477ca864ba18186384a5cac6a122292e063508b8112652e1e30d861d0f052e068ef9114822b1fcc08a4b7f836a27da5beca6123b62df208ac7f116322c5408a839306aa2df65678c1d155104563f98b370fb20e4c58a87f10362298408a87f116321f645add1db159e339c5544115962a2c640d88a6107262b7c3b783bf037227d4a3792d916062be4359895509ae1204b068937111a22e41fe8ba7096e0a7c57680bb02292cde3f98a32942f28c4509c1b114bd283621885518bbe1cec2a8836a9347268c6ce80fd1a8d281e0dc89f6939306e44fa49a98b96478a4a1c3cb149924c62b584cc9247357c6ab82051aa91dfe01982110d7b11348d2877e8c6318c435e4349868e0d22431c9b314250a4e39d876f0525217e0ca8958909f050c6d5471b806a3992366c6cd01fa1c6a423c1ad12b1209654b8133143d1e567fd8ed50a52400a27dc1cd08fa3bac27d83e28eb7049c17146cd9c9e03d46db46bda14636dc22590988d3301140f4468d8806101468c466180260b8a32ec0430f2917b623680470d0a55849f6865c873b13bc587434d82c250ea14bc7e10fd62c4a127c24f195109666fa8e4d0a52395a0f3ca1712450176324804180ba514a00bc017008103de33391c480eb03dc6444017802e01d202ec661288201a44314017802e079c02e80998cce217c8e2405d802e079c25682c10d1a))) (q (ReplayFast.packedGroup 6 0x75418f874123b216943e78543202216848ea85872c0e4c1464285e318520d5c237913d058e069405183ed08ab1f9c46443ed9fe23e9474d82872255028e05189f4871b07541bb809507260c7c3378af723b2169498786b120220edc8e88af92c66134454f87e7055650da19bc50f258d0c763ed8b9485a72ee40038bca83ab474404a81d506ee0e4c1698b19162e0cdc18e937512ad0c760ea82d316320cdc1bb8c7e85a702540ea837707260b4cb4993a726ea0c741aa8d95071a0fb419b8595141a22b455d852b16110fb657c8b15159e29845818aed0fc257521c6c35705a50c760ea8095258e0ddc1c9819d16a224bc0848355199e0f8c18e83371a8e12d218ecb7d16290b4e1c9809506ee075416983ed2c66141c18e8b5b14650c7626081b107190b4e04a81d507264dd49d3831d05a6476c1a983b085a751bc1698b0315da2c5456787e11a550b4ea37833716b632ac1698b08863b02540ea93a728de4dd41bb839315f228a45788ae315ee2bcc2fb876b1f8a1f0456291db063907568e88a07125617741c981d513ea275c4fb89f3172a24848f5836b142d075649585dd166e075451a8d7f16322c5c3508377012a4b1c93385030b9a2bbc5868ec9081243820eacb37125617741bb809503aa11545008393232a2e541aa8d4a940344dc50c44558b96161c1bb80950bc60e4c22a92c716a224bc0b09267076e12fc2d085cd0ade1ce43a292cb07c624cc8ef8b9523964454584871320f60e9c55d4455872628c45ca892123d6323c1b58d1b076107565198455162a4b1c49792670a0607542e695311d9228045544b378bba2cdc58c8deb162d2cde5c080950bba24ac59b8377072606d41c64b81833a02542ee892b166e0ddc1c98b5b24ce17341ab83b11b82476c55d8b7f961217845664b5b9456381c5184b37962a28cc581845516a224bc1db80bb28fe1cec590c355159d285e1aa89e48a57172c2954a0d95622b9c2f08ac2925724ac0dc8512940f0cdc58c87e1162924ae5038095072624ac0dc93a713c63fcc4fa49c9840a363a495c5dd06ee24ac0dc89f513e60d4c68c492d8ed61dbc56f492b874e0d4c0dc966d13ea2c844f245dda3a20ddc04a85dd274e2bca2eec3770bba17dc57c45dd86ee177457c852712560ddc67c492b87260ddc2ee8af90f832bec7f78ab28d4f06d452b45f78fba2bea2eec3770bba0d5c51445dd86ee4532295c4090ae61c4c669852a8b2b2bcc55985e115890fb6a8d8a56871b36dc52f431f863e465a1bbc5cf012a17da19bc7e707190b4e2ba851b16022bac58b8a0d159905de3b7836e814706e4519409586ee02543ec87f1162e1fcc58a876b07da028c46492d923b62bdc56687c106d62aec49983a723be4dbc54840a387da02543f88b170fe62c543b583771462264c4cb80a300da1f641c98add0b2a51bc96c8b0115ee172c5bf8acd02b20dac8f18933126a1c348ef88312bbe1a9c34e82d3161246bca88812d15d615ec0bb42d3877e1cec0ac836b126a21e419b82d305a220c4499876b0a3615d42ee855102ee063c219843502624ada2cac09506ee23221f6c095142e0dde04a83770fe62c521bbc0950fe22c5c3ec8393188a04561aa8acc812b1fcc3f88095125a0fb43ec839306ee04541d8859525b2351a2cac58714c6293c50c8fef14b648548a785071b6d0dde3ec8b1914c251bc96c8b0315f20ddc5ad8ade86ef135c35983bf0ede58344468cb914f5045605187d907260454a3792d906ee0e9c8ed907b16461b246508b0515f6363426b905b021a43ba1bbd2d9063a2bec5708c7919cd0c7696c8cab06a62b541df8d5914e1045649687d90726298c08a83a714960acc1a98d9c822b24b453185870fb20e4c90a8115124247ac4a98a4c812b02543f887f307261f641f6831d13923554503431d925a0fb43ec8393146628644eb8a35057a07c46b88a22812b1fcc3f8831d012a0e4c1bb83a706a6272450381b913de27944ef85c912561a8c9614377812a27243ec8095140e161c1a9876b0b2a346204ac31d07da28d45198393145a172404a83a706a6287451186a32bc60daa04ac3ed146a28cc0518a25012a0fb44eb892d1432161c1c98b3714461d140b689091452381c515850306ee4a3259bc36b1266477c4849229145124b63f881b1125a0fb43ec8393166e28d496c8a29172a24848f58953143d24b686c83ed8fe60fb23cbc909156111560da8a6087db0d5c1d880a300da0e4c1f6808d0fe24fdc3ec879716322be45be8a7b15da0f2c15c84e90cee0ff403e8891160649fca718b0b2a6215cc22a4797a7ee351c4ab892d149229543cb8a5692af2bec53e8aef0f2f1a8415c84e90cee1e5ca75492da7ee0f2c456850729c62cec2df892d172a24848f5836b12a60d5454c492d956629c457982b90e260ff492591cc915b1dac4568e07172a255c53948ad95e229c435982b911590fb61ab83b107260fb43f887d9125a2df463689f713b627ac5c08c8e96fb2df458c4c6d857a31b45318afb239236ac1db8c9498db31b415e81f1197d37066e08afb1bd72c147468aaa9b8336dc636cc6d191e36ac4994db794ae381c52c492d8fb206d44fa89f713d60f2c5ca892d112e31f41fe4dab89e21e5a1f6c7f106ae0ec405187d907260d546e083ed1b6e36ac4ed4dc18b122424a8980a31d86) (q (ReplayFast.packedGroup 6 0x5504a5c47238e461d1a490c255205514b60518b4c8817102c29649178c3e18943628bc8843b08748a04145814652ca09fc08d241a16340b091ed028a04fc1a8888711d50f4e1e9831a92071d8447448eb8056466c61748cfa44613cc33b9542919306b4b5690d0915b034cb4b48a78d9e4132443c5e919f61514a6843d382c217a40c892bb034e0b94069861d0e0e0f4a440d4cd0b7921de3a192a69077147c4ce48318bae31542ae924490570f549b147fb8c8e1fea3efc3dd00523064b1b467b89ae5aaa123c2050cf503a60748246805b08ec01645738ae653d225cc7e109711f4617c89168d1b1a3496a47c18d1a240a3c4c7df2d4d1e0607194488ee700bc8c7473d8146490237bd225176d1a9e05192468c07028cb0b45f7814648b228ec0a30a390cb6051832c876b028c1da43af81460eba1d8c0a3076104963b981248bbb028cb0e416f8abe05ba2bdc69313610c161ca830487d70fac30143db85da0f6a2adc0a3110d01f626b807c89730efc66044998fd631021e9c52518d50eb61058bd482f3010c0bc43a98f02447a0f7c7e703dd0d961248a4085830e845da42a18fb61262122cbbf048901fe105807e845b125c1164299872a47ca005c291001508ae3f28c3e843b49447b641778fb2005a051c357012a08ac5178cb1012a08ac05183ad151e05dc3b883a915b61fb498891c127622a9410e8acb154a2a3c53b82c1054105de1ab809512b20d5c051809504560eb454783a915b62a9410e82a316260efc1c98a2f14ee0d4c56583e32d1207b443b887b1102493c0bb836505310f360f68a768767120c2809385248a064c0c88b1d005505de1e98176874f15b499e87d0871b15c42bc8a2c86ef1fac41d429b8536217425c422b86ae02544ac81bb06a6028c1d68a1d143e0a8c1d48a250ab60e4c51887eb06ee1fb41158c6886ef288c5128a1f077628d41f1873b17223a741b2c1892c9908ae3b885e922b60ddc5d6822b014a1ea44d34339836e2982194c1b714950abe0db8a52846f06ec51241f196d24ecc7a18e4282d72e0c11b8b6e814702540b58b11014602540b58b1306ae07c418f42158b4e490a0f8c16b014602541c98bb1161e085456d8329056607c48ed8aca842b02540b580a31762025458783bf012a0e4c6798aa482d70d5c4098353014602545d8821502d60ce4566876b23d224ec44b83c507262b741d38a91055e0ff219cc5c507260ce456083a715061a8caef892123d6254c54c43398ed617141c981bb23d224cc8ef95df0d460d5c1c6416b814605aa184c1bb1469085610a821986ae075210ac0a3012a2ec40b581bb042a0d5c5114215877e0e4c0dd8cc106ae286a0b5c1bb1ab5028e051816b012a2c420b5c21902e60c7c0518215065208d404a8393131a2c3c56d83cd05661df41ee819515962a940b583c105820c22194c09515b60e9c5474215842a0866051809506ae28ba10ac1730eda0d6c051809507260ecc58788cf046a512453b82b906a62b2c1dc815919462234447889110ea230c8ef884d106248a457a8329160e17248fa879b0e1e1c4434d8aa50aea05644c7898b03da0ce439e88eb10820864574850b094e101c296817506ca085210cc67700e60862194c0952c960ca40968ae90af6530a051c35701460c7a0eac1bb1461028e1ab809503aa0ecc467881328921d0490286b107ba0d6c1c985c503764e241c68a31147602ec06986a3014628aa2cac9d91451075604a9449046a165440983530376287c1c98a2314620eec3f485c5143607b465c888d111e225443a91df11be47f491485ef244628a427081d5144d16560dd838c8a573b8c822852920b9130628f8581198d12d639784558b021d9a228c4e10d6e35a21c6ca1d074e289209dc82b02750dde9d88bad0ada1e2219bc09528750c7e04a895883ab488451540a389c22dea04ad1d1063e028c0ea833106ee02541c983b12386161c3a08b49261e0edc1b886b1071a114422a86b10b0e12d42609267258e5a4c19b85cd09a24cac29587e70d424384b5a82ab171d14ae5848b0115d61c4c98c94dd0b8d130626093a702a2549c3f386a105563c4484282f9295d13060d88a1e896b2bdc54f87e705560ff444688b3036228a4b49833715e23084571445595662aec54b87e70d4259fc4ba8fe088a32be458a81b11466499cb4983370b9a12d4576867714f50e3605183b1012a07541c9837716920dc41db9305076a295c5308a4f14be29343f386a1055652bc842905f05ee098c7c3431fa3a20ddc04a838d13d627d44f98543063d0e3604a837703aa028c1d893050d4e06d45308a5f057a0c7e35087e7058e417a051d1d1071a02549d3845126ea075418f866f2c66141c8ec85a5261e1ac425a87410b0e0ddc99580a309820d5c5e695070d42102422a44c186ae549a25acb0b162a2bb4581857308624c6445394f488a3028c1ab90d887db2bac2288b008147474405180952c66141c9ba81d5063e1d048ec85a518e61f3a051c09506ee0754b19831f0e8247642d287cf0d624e9c3c585bf071a028c5308a5f13b61a841f6911d08ab1f9c87043ed8d4258cc268866f18522964524848105761bdc4828907116622bcaed40a3812a0754b19831f09a219bc1c693050a860fb4b0f80a308aa12d451281ef146112d660981ef0372279a1f6c0952c66) (ReplayFast.packedGroup 6 0x181c4b2499f92f226244b5835b0c4217ac0e787f5133e0ec41cd499f92f206ec4a28027002a008c00e835512e118864c88621039a073c4cf8995134225cc0ca877717a20e441c983d912de30744b2499f92d618844c4899f180225e24cfc9a1072a0d6c1aa896f133338040c4969c8c4318844bc85eb039a073c4b989cf293518864b293110c42189c3639209076e25ac4ca8395055628544c48979004e0054011801d290215c40de83fd127a2254aa688df274625f24c8d49912f126264bc87eb132926063a681cb039e0f7c0b6834e92f326344bac095039a072411f496d937e4ed47654969ab961d647604963874226a224fc1cd0392127c4b1426784ce258e9b482a892bf2d7415440bd8e7602f24a3c611273125060dd8a20922f007c0e6934e920710fc068948c8c5325d454b46178eee4ac218cc31929a61c243d94405a3a22ae2201c177212d10060dd8b0e87a32ab45578ab10ede0f444a3422ba59e08aa136c49715e5007e13684012c1209b400f840108063154a4e440184da007c2008629128226444b18785080a26644c086172db213b448187ed12d20aac8239051081214144bc4903920609b2202c96312822644136801f0f0a25044c484010c5226644c086172db213b462588dd121610143a087ed255a25a43588499295a14144af867712f1101648b8999053e09b400f8405080614140858979099e1ac4467895e92c725044c8898904da007c20089630fea2ec44b689991302267c14f86a125424384282810d12f255b46f2496d9282258c5d887f5133226044cf86a120be0ae44af49639282258ca2e949c92c72504b4d8990928309b400f85071aee1fc4b1949039e6a527226fc577274109b6b388941293e240c26f899f0742007c2c780952a26260413689990d422586163902e92070d5c4b644dfa3a2528211cc23904d709ac15444c19e6e3d1417c8ebe87b70fe40bb426d92820af44cc423f84da08fc15443298ee21fb4af942c5920619a2154c4c115160b1454791550f0a02541548b590652143c2868a87152241ec54483db152a1fc43a090b907320e845428a812b16469c35884de87b7455415086b309bd0ca61628a8f0b0e0aa490a82c5151e161c2608a8b065245543c282a916b2258454883db0d661fc454a4961858a2a3c2c384c1065245543c282a916b20f6c83d87f12d31137e4868a8c89830ca41628a8f22aa1e141548b590a0e2a442c383db0fe22a542608a1d27ee29fc591907b28f2254a260c2c5151e0aa4a378ce887b7311c83d90f286532a441948a8b058a2a3c2c389fb2a2613a45444329858a2a3c4fd84dd15210b161628a9106520aa427084ed09e62a2c5449221150d0b160dd83db15260b1454a84df150228740db8a4b24b62a141d78395098122a6afe8a04898329fc0b08b590b1e5b5c3f68a8314ca221c94843db858a2a5426f8a81143a179c154896312c22d643c283b5036e292c0b0925b14fe2a1481f8a8d18c60f7c5418741098229940f683da858b0b140dd84df86ae2872162ca7f058a5a9454142c595021edc15481b7149653c41608a64855328dc8aa80951152292c1548a95058a0e643ef8a84858b0aa454a82c51522357c04a8b590fe240d2154ca7f15220aa454291550b0e137c4ef8b59055a544c54442a99152292c15491db15050aa64ef8a7f0552137c2c391550f0a2d641b58937121627eca898a9109ee41ec5bc44df94fe137cb368a1c89bf2a2c26f89df036a292a26fc9df09be28de51b8a8e89bf2d648aa89fb088a137c218961f152a0f243b58b3c976f0a7c5db86de98d72c541d08aba98d32c3c3528af498a32f245344c4598822bd426b8afe988313842768af0987f2b4c1ca8ab08e6317543984c29839a4d5260ccddf04063f6a609c6d90da63dec7ea82031bb1304655d839515b92f562438096979b31c4694821117c92f261ca8a6c977f229c82490530da64152453c8a70dc61b6482d48a7914e412a36fd2c50dbe1bac87c4bb78db61bc487747f99ba2373c6c387f8976b097482f4bad81421a5c89285bc966f1e3c87349aba46a2cdcadb48998aee22624a3caad13562aea312c50b25da044c13580cb0c4a09ba379c2a718a118ae26b867b0d662414379462583d2184c119461fab62487417246178c2e187c3158625128d2e5694187b0969f2a5c99f8aae87ab160c6e1939d296e59a2156d33f0d6a0ab45a740bd87aa02f25c8d06704652e3e371902c970734ec688852918852e0654b92fb143d1f9656f8adb0fca2b7243bc58b10ed2df635c8b00843b0f5435a821c965b30445ad485d965a2174b17439b859a0e6c8374b51854e07b45a848718eda0e6c43846618cc24e3a5adcb5b14ed2dee55581ed15a12d467d288ff16be33ec5a88ff096df2c4456d839b15712d6e5898b1115962a9443e8a2e96a341841478e9a969b29440f68a4c923b175448e4b378112043c08b850517e526c619095568cd326c433495cd1fd1290655286b5161d28ee5de8186940307e4a2994d10c221d0cacb8766936319a46bd82011b1d19a66d395cd1e8d07f60fc81f703fa19a49e280672285269e57d8b170d422c624cec61505cd1c1e38394c692af07e40fb861d00360b9a48dd6671236023a497c3d51f8521f6b4483d510fa4c32495c15d1fae48ca415cb1315962a944158b0e8e8f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x325664481e2991f2e2482e82491c8125967f38965049238ca645c96b0a5532262eb80a30e524c4a5dfca65034d2ede8bd952f0fea1c9cab4864f29ad1b7e5df8bb70dca1b7a525c61b090a292a63fc1932ac931e61848b1298e706ec5134c6d943e06ec55244a58bd24dec0e4802b009a1292631c02b18770c8418592ba975b0e8c1cb8ade973705dc67743ad8c6a112c1d64b7d9c9637ec17c8e7e962f3ba481282f920c5291e0db8a569297295c04a892f836e2bd221ac93510f22e6a219c39324a908661aa91f6822b2c5c08a826f086a0864219443587922a9a219c11504de2c5c3f189f3037606dc5188a5f0b1e17840b0835514f22b345538679110e252c0f6892f126e0f8c775924f19ee02ec5be829c822b06f458781150b9a10ca08acb0f086a045211ac235148d26de11a89b68e9308d43a4499f846a267a30bc2350c2d1f7e11a87de8c4b08d45d642a98c4a0aa2549ca93055105160a282a88e8f1d1c1544837846a20da27dc4fb055130a611a954a8def08d437b4c0f846a41ea600cd0305512fe664582a8849b08d412649af846a26ba0ccc23503312e3611a8b8c871308d41c449ad846a26b25e8d4ab0551274611a89d0864b08d41924bc7846a5a2a5d4c235255d2e7eb2a82a896ff08d490d4b79846a4eea4cbd5f50551264e11a934492c708d49fd4697846a1a5a472c2352849209e11a93b08e9f08d49714711846a2fe2387c23528d51a7611a91aa8bbf08d48b0457591ca0aa22a8c23522b5146e11a9124897708d488841dd83ba0aa2131c26305510eae1d582a884c30984154425f84be0aa2114c2290551079611a81e483c708d40f14231846a08c2117c235045d09a613482a883c3078415441df83be0aa21dac23507690ebe11a83ae844f089c1544433837210cc51844359912173c219c1b50a8e499a08acb0f04de045458a81b5173e322208acb0904de2c5c57b81b914620d5c55d871312c60452205c16d0e9d09be5878131162e47443ee8b1484af095c0c7c26f055104c65878b7f162e27cc51891d1162a04c40d88a5f23b62b34553887d14f104c62c38131242a2bda098ca3115ba2de48a283bf23a22c543b589971326161c2f185a10b4e173458481b114be51bc580848102622b343a2816d0ade069c553842f01761ae425d4131890215d428d85cb07321dac2ef836b23c6154449987110e1e10cc21a88c323be209c88a818d031e1a7495b813108152de657591d1162a0efc3b581b114be51bc5bc8b0096ff2c3c8e88b15162e0d5c55d85e1274e0d545bf4b9f94be151c9394b9d96c625c25cdc3c5270122a63ec93051761178655d85470fb222a43f987f1162a2c5c5cd8355159a178458481b529c627ca5cdcb17162a2aec58081150ed60f2c2f08b09036a453c4f9850f0a1a2bac57b8b799a4a2a9a454cb0f036e151e5bc8b1714be1f643f68b1506aa496c5668aa70a8e2b741cc835715760b344548a78972b4bdc1ef816123b64e0c0d680d316c60ba4aca4b798f6e1f6452f816116f227cc5ca87f50b1e0d5c1aa8a7915762b341e28aa70cf2221c0f68759129624d449d8879112e0ccc50282cb05de0e4c60882f3073e06547d18f270552097c5e8494b8e7649ec4a58add19ee2c025cacaa70fe62e5458a4b7996f22c545538b9594f20d5c55d82c102292e2eb10802a96f31fcc47e427984f250325aecadb059a2b2a417c82f15712cf659e8b5d04a2094c7318e790a5237e25aec52b04ba50fa5acc9e5059a279a4dbd161136d2cf6a43825904aa3bd484e8529216d2c8e0bb90b88e931d2411c4a958d2618b200fc01f17292a4e00f8c289523007c6c14845803e211206ac01f01a923ae00f88ea827f007c09f43d3803e0f4a3a3c01f0e8d0ece00f83b289f7007c27d47d3803e1f4a208c01f08210f3e00f83ce90df007c4374a8f803e3cc2546c01f1a690c6e00f831a9517007c61d416f803e05ba20ec01f08392a2600f8c0e950f007c907457b803e15ea542c01f19b52a0e00f8bc69503007c98b4a7f803e5742532c01f22651c7e00f871e8e57007c3954169803e05a2525c01f25dd28de00f9182943b007c947447d803e11f2507c01f2665282e00f92828e5b007c3964a09803e48e24fdc01f23a5277e00f9230937f007c89a462d803e18b2015c01f005526de048948a9367414c816825d1c7526a63e494b0910b007c0bf8884934305340a8804b2d85267e971823e80c3007c2b3856100c2460c8a4802a932329dc4c4c1bb143526060db8a5a92f3025459844d59602135457b4971a706476c17389ce92df32b46eb8c2a83434e244db81a122310ef613283bc92d725ac5c4885b0a522e2a4b5c23d049250fa03fc44b00fd25968108e4904763fd2431c0a3169113e67998f8504923832272cc4d29de2fa2271c4e512ca13e426c84e3173d13e643184e5941e13e427084e5141513e65078a0909f22e6a4b2cba9136613bc5ce487b9f1a0954708485b9fd638a2303c01f10ee474a1cdc7410e8a0f8a106c2cd03da05fc78c83331b02083442d887a803b25ac4bc839b003a181a310c2ab0792326a303c3a1039a073c4ca897312ca06dc4ad89cf134230748ed896e873718844cd401d8c42266c4c8835b0c4226243138027002a008c0e581cf003a0e644b5899f13020ec44b8839b05320b343e4906b1f4e) (ReplayFast.packedGroup 6 0x23e49308309064e22ec6e1800f016a2cfc3da85b1021e17a40d2875f0add0c3e154920900590aa601682a918021d3c253850116c61f0c130830f19051f0e2808b6307ba2fe44b8474f87ba1df40ca81c9009a370c1e7852d17f2033c48b42a9839202ac1d8826b0d2608cc0c980110042211440981c901560ec413586930466064c0088021108a26240ea80ab0b8a07241d8826b0d2608cc0c980110042211439a86b10572233c1548c728e6b0ec42f581770fca1fac1cc8b1485530ec40e4850b055254f497681130106068e0658c62815700b405580a303460ed41d88261032a0f7451f83a901a62e7231dd0391f3e0a147f643cda0ba413c371905687534924973911b0ad60b9c62a8b62834700b405580a306620ea492f83af04c649841e683a9005a02ac051833124be498432681d716c647041729209019606940d183590392163c4428607a9ae061a1e6c8bb021d0ea63f6802c844b00b43e481d716c6175c05183310bd20ebc0ca82252236492497382e70ac2273c0ccc3a9033108963888970815700b405587ed04490936a078484844b00b447c80ab849a17e4055802d044a0f341ee80170a772c441cc8ada844b00b412685f9161e32044e68b5f04490f3601680cb090a320c365424d805a1f2412680cb079a1d3c242c1c9143a013411c810b094d0f3601687c903920f34024801303ba0c6c6058b5503510f363e48a1c861f00b43e487c3039228740ee91e6849b00b43e481c9049a003c23e424d805a1f2429d8aa5223602ac5b181c9049a00ac18781dd28560f344d2924905cd0f363658b6f02a50c3e3a79637175a50ac0a9424d805a1f240c980252ac902ae016850101a6120c62a93850ad6075c12687c30f9206bc2d380aa849b51bc58780d319022734a6d8225844a1f9c588422595962a945888adb07320f347df41d7890614049c2802d0bae1dc441880ab83261292016c115005a1ac462f8baa805b089408a81d70bf200b45d8824d15562c4c15585c50156120c9018aef119e29f2055c11515560aac071848f0d922c1483084e121ea142c085810d15de39f475d8de7119e02fc01781bb01564cd2126c2250ed604540eb85f9005a2ec407181c9091e0934187856b02c205b462a86c91cfa12142e28607217a0e8c1cc8003102a45b431d82ab20c2097c80b8f49220d18ee50f8aa1153215e427081568c0f0e4c1da83b104c2000c1ad9107202e188446a8814890b04545d88aa5105618841c989ae849b18ec2fc8bb1032a0ec42428adb0732093485e44858ed617e45d8819522b21ef449c88df076216e408a85c5244606ec24287352a66289a242c01707320a0409f8ad2861f04542fc8bb1106617144db88c111ae488c2429547034e47b405d80d30d920c3c3038bd515ce43d40848a8e8c0f142c96f860721e9121608a89b711ae06ec2e29223144e142c45686c9090a28aa4dbc76b23d61ef44a983b7035e02ec0698c17154120ce08a85f917622a941558953079224dc9278833136e2ae41d0862090672a9408a80e3033a05cc419463b822a17e45d880e3033a169c2e9863b154a2c1c1558953079224dc9278b2502e60584419c1a70176034c14e86c915fe41840df8107021620cc73e8de721ea203c017805509ba01da592c5f90ed62ec451796d1157226dc0b68b5a936f028c2fc8aa507922ec446489af26b21b224d7d0bd07322b6c1ec8b2c8c77174c2df85a3022a18ec39ac38d18461cd40dd922327c6289c270894da40628aa39ac8d711b247ac461836b12a62a641a98b808c77174c2df85a70ed604540b0925d034e0edc05d80d30f7a1b2449989391186237c911830f15ce2bf4285848589c243d2187c78915ca483409f812d2d622ad2112c11503ae17e40168b11163208942d385d3161606ec5198161034e02ec0698789160508960eb85f9005a2ec458c811515521ad41268e7d044a0ed485e825d220d089658c8aa907921ad48688e7d05564184071848f04be098c0019107202e42f440a868b013a45b4112835b07c60d4c140424daa561b22016c1d70bf2045412685d70f0a075c1bb84852a9a0c2418782631b8617a424784ab0b6216e431d802d1fe2405437286d5201e499480b402d81c6000c40a916d013a00b482390e105562c9231dc5b90b62390c73d86e50daa39d49328e7c805b038c001803b103e201c31d905f005a1b24883463b8c764682242c5d703ae26dc0eb83098146495418487ac86ef0ddc08a87e116250c262db85d70e6a12ac9a0917a849b175c0eb824d04c22e7c3d69255299a02449a0859b243245ea126c5d703ae185c12687b10d2e0dcc0d0424d849a028c4d741d7890a013464f8bb71892121402693eb19aa012400985d70fb2072418d84a70956134423f8115129a075c5b98a2e83af326c0eb830918e5326e6258c228613235c45994630d660c2218dc58f06353256558867714d12dce6448aff15d229dc5b9845299132f5457f84dd15d12f5627984e115c92ede242804d167d181e2708afc890b31245db84850bbe3252242c50b0bae07242f48b3f2a9a12a45ea864f03e604542d8848514ca2a1c303887708d22d5c36182630dbd312696c87f4976f2edc2eb8c9b2a9a322425580910b6216e42438c490eb21eca624c3ab039229942f481e90c222efc0678443143a0e6c6244c9b976e)) (q (ReplayFast.packedGroup 6 0x91c17a83b124122cac47582a704c625e431d8dc51eca080c7e0463ba9121b844948dc6854f2cac051809512f23724474871504c20a9c31d86e1206d23ae1d8920902290bd605181f702c628ea123c35507620f849048b2b288a05fc05188bb0eba0ec43d383552b6203dc90494fb05ea3ea483a8f4b20e61b841238e4485eb03dc5ed82f51ece3d94370811485eb0bd477d82051d9d235602a88f091270d543ea4209841259f23eac7d50ecd024e222809291231d8cb0c488f82f6060c8c4434f82da0f641a7488191d205fc1ac4863837a29da426c84d01ba03b2277c2f71a91136657989ef09de13645d1484d818627e2260c4c10e6b1cd476d82f71dcd1cd617a8be08e171cd43854705a86a4432189d2ab0e0a0c4c83681a890670cf44ab4831866247023e6c0f701461f34ad6482b9e8e418c17b9024904f028c1ac47e9822a1b245d58f89210e0bdc88547e59c8603d46d347cd98de0bdc69d47cb822a025414b4293812a0a4a25ec7eb15ed0dee2f284bc85c7335c63882f71a7904a6051837b02520b8a3e1cf3b1dd11ed60bf8958881725b47a9840b21111d3e59583e521a63dac17b90788e6b1cd47b482f91e951cd618082f520ed1c2e7768ec505ee3bf237ac9b9021223a2242d0d31ed60c0477f441d9ef243dc1808f0688170c0477843c3a18a3d8c17b90708753030c52c42a9812a2ec2149c0c316690a16051809525462562112c2852819030e0db809501862b2c0d88355145d085e04a8aa4818706dc061822501ee02541c98b1305262b6c1d58bb1162229dc4958aa48283050401540c3844a0674051801d012a0cc40db951728721d0415483b1042e0ea458780c315fe2914597868316a6283c1b8875d0e15030e0db8095078608940ce82a9075229dc3588b1107261f9c65c888d10b22a940618f6c8753085c04a81b7033a0894a8b943905522c440518331078603dc9878b0f0fb22a9415595f9111a21645978aff018629dc1bac1ed2c5d085e04a81b7033a0894a8b82a916220ec4051833101ee0f0c1c98ae907521f642f0840b04560dd455282ab2bf22234447889110ea22cc461884d18422bfc53b867703da085c19982f505ee5a14a578b071076408a205c0a30bc21f6404a86b114ee025457480f707260ae465c8677111e224c461890b0dea1bec57a84d11912120c25480e1094e16fc58384070e2652f21d4c09515d20aa458883b101460cc45a9930f06e22a941d4875d2cf229dc0f68b0f0fce19dc7ed43a981460cc49878b530b1e1d0407b80950ece59e491a8b0f14ee1f9c0f6830f9fca3ca417b8fae85530cbc1d582a387c24822112c1b7044908ae3a09326844b08941da80f7065e0674051809504560f841f48373154a0a8c3f68a15160e2714b3a8a7703a607b478b8dc3046a0c94645422b812a48245894225812a0e4c5528c1d161d03de04a80a301ee2ae20ebc5c9239503de05180f7033a0aa41d88abd0b8a1fa40eb8abb04562ac41128abf061e2acc4e181bb037a288455a8cf713c50c3e2c0851f032a17a4051801d0726471c386871d23c610742058aac844b03dc15482248457028c55d80f7033a0aa455e87e903ae17141d881950bd215dc91188d711660c3c55f833107ba1d0499386b107522acc115840385562a5a1d4c51f0ba620ec2de952d15690c3e0518abb05522af42e287e92446235c8f58953152d0c264aa86b3126e22e4a3142a981ee17a40ce80a3003a0aa40ca925f07561ddc55f87e303ae160490c93eb171a06040258309028221141648697113d0c2605189408553028c1548abf155e2aec4a080a307260d5455684b914d10aa607b819d014628540eb87eb15750a76abd8ab6844b0aa41d840f7836e03da0ebc0f703ae028c1128355128108960518225157e0ec498886b101462a5c3f683af155a2abc1dc8393157629a4b3a862919722d44446826310b23ca470f8fe126a23db2112c0a3155a2abc1dc8ab70b8215c400e83930f6e1dbc0dd927b02ae06f4510893b09a2278cb4e8161112e47b40c88a092bb2045a0ebc0f70146075c11283ab155a2af41548abf03760f141b58a21126e05840de924f28be278c05d80d3152e2ad453486290d720a9414e42a981460f7492c8940849b06f44f1422581460e4c1da8aad24be2afc39d81bb078a28840de89e319ee29a454b8ab519ea53fa0ebd1db01ef028c527409981ee1f2404c41a587ba1f1444041a3944206e44f140ab805a068c05587c903ae09340d280ab034608941da424d8e22209c34b92e7075215844d294610769075e01681a30146075c413830b1349075e05181a58346271411c40ab805a069443181a3005a075c47c80aa83af258cb1b40ab834a068c05585eb005a09345d689cd22a6100a0d2c1a3015600b43e583dd075e209c92a8bad0e6a2714af041a3805a0aa40ee81d70f920694131825f005a068c1ef84851399068e0d282630392097c15481dd061e00b4b1b830903460932184c1a50392097c15481dd061e00b450e87cd06110c3e08681070f3a31fc5df41a3805a1f3415481dd03920c2406781a28613072415481dd034a097c63f8a6516be4dac01588eb185e48d42ab96b6855300b40d2825f04c658dc05585eb1b862d54253810b03561f2447c8281002d075e0e48a1c834b00b415485d70ee2075c18787cd0f92) (q (ReplayFast.packedGroup 6 0x25c628f8c2b195225bc65b82ff156d1de6292852305d21de24b6c0f70a4614941d882e90f0a24e44a489630d1608b24b1cbe7180e0be45fa4949987a34b417c8cca9273343c61b82f91989240e6048d111a6202741b347bd8a3e149451e87bd11991de605e82810ef123362da85530aba11d42b0949118f62186881850f12b11ef62ae85532b72037c2394779986233ac17c8cbc8edf51ec19095c4894b16d42d985b10ac21684484944912b2142c8f681a7019e129235cc0492b6502b657a80ad13e118a60bb90be8bb71d942b7833f0eb516763b28c5b06b1146e26484cb087a1b120d0c697135a009428d81a08af311342248e608a93112cac180352cc512de80d8df8880b44640128a6480d715842ae852500d5100eaa8802a87b3078c0f2801313390f4600b8bb51c850c2629280d4853b05a493c802a83471f8c69140bd957602f43ec81a3066203dc3f587e715722af42e887b0817b02f4527877915760a74184840515790c26184829d1572068c2f385870fe2311c55986a11a6253443148fe086c71fc498741a3817a23340d18aad061302f452781b1136d068e0d18405157a2ae41848abb157e02f4527836b126624dc8ef890b06c62acc350831d036a06c41fb89e3144251c49ba8b2f15690d8e1ec81a3817a293c3bc8abb157e068c35a8a9683472ac455f8405157a1dac55c8309157602f452783cb0f7a24cc49b91df1216068c51093f715661a84274831d07ee1be2184c9af157d0a7605e88cc834702f40d88a4e817b2aec05e8a2103462182126c73b1291068e05e824d034651bc55a84d709ba1dba126c24d156a51bc14e424d849a2acc96c829d817a068a126c24d0fce15e2126c29d0806093214ec6b7152d0936240824d155a474455e86a10df2241448388b323d6477c25b836b245202ec55f8ba5155d02f60b08a97055602f44f1829d15721014a3793f7157a2ad455987e71c261a8435b84d70b9602ec37c9611034e241455781890eda167214ec0bd13c60a7427684f309c22acc558922115690a7614e8abf06621fac0b080bd13c647b454b82ab003a0d8c55a83d101a622b446c88dd034e4dac55888c31216169c2da85b914120c241d986b11566133c934843f025a2a3c94a8ab686c702f44f1829d157e496c55787eb0bb605848f68a970556093455683c1003a1adc35c858d011a483409689031566170c4a7836318962adc28f93db2552466c3a0841086c7120446b88e310ea22cc44b925307fa15342a483629207023400e850b25be2adc3cbc5710b82312c22888d90cde230ca8246b98d6e2ac41848905121e22cc46f8b390b22488a184cc950df50a763f580bd13c62a5c0b0824d155a007460f8937127222e446f83d1156a438c18484e11566517c62580bb156e240c96f8ab0817b0a7454b82ab049a2ab41e08589017a2afc92d8bfd155e2af414087e70d722ad4a898ab329fa4dca35cce8d2d222aca05eca9705561f848a089371172242c35c8ab5017a30e43b7c79715651ae654b86b52a262accaee8579a3a22af21e8c16128de22b455c896d15610c263598aaf155a1f8493d893911be1dbc00e84e11cda312c5598ab725be0f44558859106110f664848ab8853b06f455c424d849a0d540d1424d957609340b6829d157e1f848ed8aaf077e1dbc8f781a9035a2a5c2dc80bb01a60aac35a8ab50d923d7c81d8ab3021612a214ec331172a288441881bb0fe22ae2126c16d076e0f7c1ec86b9156225c455c8963157e2abc3b78a97022a2d3c35a893911be26141268ab50d9239b427090f51566312c14e87f4849b05b41db83df07b21ae455889711572258c55f8b4f1272237c21b8579156631541264579a74615e44dbc355144126164c28ab50a0a09324c2ce6d1566142c1264971957e2abc3b78a97135e25c455a93f5126e22e408a89850a1e14244f18b6515652616557876f27ea24dc45c8585121234046128ab292e32afc4d78115155e2d3c49991df12122614559922915791ae61ef8abf07b22abc54b83b70d7226bc4b88ab528de278c54b8abf022a161c8e89513157a0ab455949af8fc204524b8cabf0ede34fc9fa8ab3126e22e461a92d913c51ae61ef8abf07b22abc3b78a97076e05b455c896312e22ad435c93f5126e24e445c88df28c616449f34971957e25b446b91eb169e04524b6d331003a06f426f89e31566034c2808483034e4dac9c28b1d0055258e3ec87e310622afa4abcb0724322c42273c57709cd25563098a4a825f090409746218fba18824a1c3dd12e10ab63ed82ac92834f5413343ad806a0eb2481c4dd257903a613d80e88bdb07342f6489f8102240a194c5d506511c1e44f826886830d04383492b86ae0072331c095031d114e26e845282df15940b744718cc611c2494cbab022923e68e889f491e316945f748c58ed60e84462414f829e0cb2470c2051b0901ae035802a90f70e8453d46ab8b6616c443d86ab19c1227602c89169097212c4a18aaa90970f1c1e48a62902339ac1298e388cfb28dc1c7407991c2212c46888491022195c02a86350896227433e94cf00f123ae5dc8bbb0b7921ee6908d1f0b79216e718823d1cf51c5692d8bf284f308f443d885b1c4e38ac13c8d448c7706541d745ed8cb62a5217ac39f072e2aba153c6470bd9091e1aa858f07621c9c3d3875d07c2) (ReplayFast.packedGroup 6 0x2ea407b8e2d171237c417c8e2306e21c3c5bf83d9067a09e20fac0f7047609540fa43ed87da0da232bc2430482404c1808ed683eb404c0fa83251dad07d61768ba920120be47fa870f1b2e2dfc1ec900b065e0cf4b5e8f931136195c105918b03e9090e3f883011bf2090c6f847f19c5e090c73c4401880228c23f1c13313ad1ef6abe932e8f3f00ac3bdc0a522950c1607b809514ee29ac5368a750b820c120ccc37306f20df40cc4779839e0054013814e8e5701a4033968d29a11c6e38d8f6905e63d2a38dc2fd05de41da2eec5dd1ada35e41798d6a8bbb17746d882fd1b51177617782f71b7d0c6689083188a47223c2ee43f58a460fd2301d43b0c065122354c79f0f051a761a980bc8d2739d470782051c3d1a261ab80bc8c070584300c58f06ae274438781868bbb1104a46457b873e02f2291c5231f82080c6e2452384222382289c211040a362a262cd8b040a37621fac3f51ec9129643189dc87eb3c741058d6e87e33e04794820b1af50e261de838887db2df41249109072f421417c8f1086d33fdc76c82f920310d8e5eb8df885a70074543889283d707ac4fb426ba63e1f52133c1bb13ad09967918f7b041635d2072c267058e099404a80e50646095a072d1d90b4a0d8c3f88b530b9a173c2d082d304ce09943a08587012a179c23883690c9a4c2c79f8b7904d644f41cb94e901da20142a180bd13ea0e840724397898a028448840e59b32039471a4369812a095a072d02f205a3a54072902885a702541b4426787ea47441698265012a0e5cb24946f23b216941b18b63128e1cdc191826712810e5e1cb87f1175d0e5e1f887f123a209943a0839706aa0f84ac58b63128e0d5c39b4397a3a21fc42c38c4707da47649ba85a506c61ac40d8839687e31fc41698265012a2d4cb278b490ef60c8c4a043ed946228a450c8a33143e2e84515439794b2295c52a8a5f14c2243452d42d3812a0b4c1b4c5d116350b4e3f882d32c650d9653c87e714f50b4e28391d90b4a0d8c3f893a70a1e0434268829f04ca2d8c4a3873706460d5c3ae86b10fe2161c623870d05a628c458483ed15ed0b4e1698a2914e22be4571836915e10b4e1b282d3161628b457e8a7506d31f9c229436595da29bc3f386a113a50b4e20485c71182231c8ee88b31162249c98c8b030fce4bf2132c7f10b0e465c13291d90b4a0d8c8ea85fb26ea1a22133c69304cd09961638265232e0254b418363246a095a132c2c70e82465c341868112ea1cac3f88a8310de099404a823884cb44f42bd80a1224d093e1cc89e683af1c4c0eb41eb83d6093c0db89db23b627941c987b713c2307408a424f93ce093c07b839303b227945ac927b06d22782127c095071507ae04a89f083b307643f189f083b31edc8e88512835f308c583413daa8a2952077c3ff007e1c6cae7889a80df147c003917b0b6a16c429185610b4203bc255806f01ee098cb628f510bba30a45bf8613027a07641128249000207ac1b9869d127206bc24b894a844b03dc2da85b30b62148c292855d0abe15842d0855317fe258c4758c030c060dc4173833d00022fec1128bec83b3147c003917b0a461494685894917ba0b6468f82e7067a112c643820b168d04f661480f70a46149417489bb1292258c124800080df03bc28f8525027a28f4037413d8b66168432695970eb21ec2037c5b10b42147c003917b01de12ac2da85b30a46149403786a904ca0b9c12f81d881df028c190830b064601be2d085b50a3e001c8bd85b30b6212ac3d986a904be00041c7806f01de0fc41b28ceb19a20d8456a40ef8a3e338c66582d906c22b62037c51f000e45ec585953115be04641b08cc4801318048654007800e370c1ab851f000e129498540078ef20c843bc83230ef2028c67e844501de1ef446682d31206219c481824f05da147c003802f185632b47ee88a1114a2184416881f15b24cdc09e83970012569c0378a749207301c0038cb6919b03bc46648678a3e16842d987b3180a0d9458547bd8ef203bc3de88cd12dd1ef614f87bd000e301a430c35b196e30ac6568fdd1136219c865830b1949093e051824e8f7b25bc00387bc86cb147c1f8878f02322bca077c77919fa028c2d985a10f66147c1b28af316160fc4602800701de037c65943f187e2125c687878f19b90fc65fb878f180d0d9667e877901461aa422282d906ca1ef42d985a10ef2028c3d98cfd02320b6422286a906ca1e3c57c800701de037c4b743659a1e301c01d83f1092e001c1b2896f04be0002354c5b30b421ecc354811905b2218412e8c068d53147c5798b0b0d520e8c671486182320b6412e87bd97ce14a45ff477992061c3c0e48903008a15742a995b908e61de413087bd19fa0254a2485250abe154ca1d8a8b0a291ef62da85b10a4a020c08480a900551de64818f3f0f7a1ae42d08903008a07242d9852504721ecc43080850056089c3bc4861920656e42da855d0aa611cc022856110c2069c08494c0920726b435c94910aa6157423a84450a4625c404a8261000226744b688610f020eac4a188a90fea240a4cec5530aba1d7423c49718aa6157423c8649039216844ce86b92922154c2ae847508f21ef42da85b30a3e16844b883590ec21ebc9389525170621849818bb0935b154c2ae8b7f08f12676acb87570d02007a4c2c2b90cf1)))) (q (q (ReplayFast.packedGroup 6 0xd544cc8aca826700041d580950fb209a40e881330fda0684589817906aa025456d80f707262d741128aca82f302540618a5d014651240168aa515ea05e408a815126160aac0cc41a18fda000413481a10fb200041d580952892028c0bc809503c631e41c68115018602540dd8a19145a00b42e085950bde235c8f58241a67e287a0d0c1bd034207aa11ec0c30726294c5318a51097225e20d0c3550002028c2f083ab003a0f8c1178a1d0cc201240d0422f81860e4c5318a4d183a2942112d27b060624ca0cccdf31dc6125c77041799b864faa099c00104d205e400083ab01ee028c04a87d901860894293882f0266286451287ed022a28d40de89d7005a165462588d723d64cfc0cc4225825a089490c8a2c844b04b43c280950376255a0f1c095035f08dc56d417986aa03dc3f680010756459c05185e10f4e04b40bc82690ec219840d781a107c906be09694970dca40f417c901c8343028c6e185e10b1e1fb43d4801d0ec202542f4816125762a440c38753008a07a454586110c261b0c36f94a508be001c2b74179825a000413483ab0f4e028c00e80f702f214f43f683550b1e370c33081a100f22f5c2a8852922ce420c86680fb16b22a441f241a1825a03dc05186612a4a01e20bcc00104d204b490c80a30f4e02546e181790a5606ba0ccc825154505e607b87ed022a549415c8133143505567198e4105f237ca03dc09507262a945658c1d162500fe3678e3e80030ebc1c481a103c61ea43d3876101ee028c04a803f0aa615842af855d0b5216d40aa806f00f62fa463081a7181a09244ac800106f20dcc5ef8c592b6605e40cf804b178211e462e844b14a905562d8851f014613945d484ab0d721c3c112825512de09b4656403f82aa1d843d387a90f420e244e2848d03c608f401f8325012a25640bf810f0a820cd40cc41558f4e1e840f189c5091a08f401f837903421ea407b8155098209541204155891a02544ac838901461c3c3d487a70f42078c4e2848d047a00fc1be810f0aaa189201fc0a3012a2ddc4ac8ba90dee055401f8c8b045d05560518049067e28e4a808154847b27140f187a706e60dc45bb8325047912364e2838903c61e843d487a7014600742f4863b23b616f40cc8b770b260dc41ee802d047a012425d833f14ca12340698eea847b03dc01f8c8f12ca0be411e4593814627140f187a90f4217a41c4819916ee2ea48ed863b0f4e007492c8a1d27124e0c1c8804500924e7c06982e7007e322c30e8a2d0fda4ae45b88db48a8323a44bc43b38146007404a89592b3221a45df43898592078c1d980a30f4e1ea43d081e3034230a41c443b384b62dda1c4c0f701460ecc12a854109ca2ddc62784c104860e222a0c0a31752150412d85928487025412145939752092412a896b13de03d43878d90876703dc04a824104b60ebc01f85931c8237cc1b882f91c65096e04a83af04870dcc2c9424181ee028c7068beb09ca2ddc6f782f90766380a0d0c3af0f4e078c12d80f703a606841bc837110e6090a0d0c1d10f4e03dc0e987f1075e1ea41b981a112f1078e3d087a90f4e03dc0f18601075e09041bc8ccd10de0662120c3af01ee18040e981e30f4e090432b82f71e5a0dc4439c12310e6223e92c897890e7028c0a889a10a664faa437cd2d05ee332a3f8cf2d05ee0902300c1e30c02180e4e287068c030ebc0f18c6518ce1e843d481988b2750ec1ecd25928910d8e0618a54867f21a437b8b74845f030c52d41f581c6180a0f1c3af0146078c1ec91db067e0254300895883c71e9c07b80a3064a0d8c0f2861303c6004411781f5138a01e22a8d0df1e020be483e44f989f21b8c36c8f8289f33dcc3678f7487670de41c4c55107110ca6099885a83af2b0453681b714a606f44f381bb144a05848f6832f12e62a6c8a9858f06ae221c198832903ae034c456889f16522b4c1e985a70b6a04b40a083b315b24b4456a43298fd62b720ebcad703da06ec512858f036e294c15283570e8205842f481d707fa0e4c1408add06521fb405c84e10d6e2b646468ad5189615bc24088d7085e46ca0ebcad7037a279c0dd8a2506ae2abc0eb888d112a21d446f91fd0bde138456e41d783ae2b642e080e515b5075e0eb8ad50b96164a0ebc1d709f22b6c2e28593942a2b7a27cc50d1231075e27c87d90b260cbc176916715c247a449989351276477c93f88970fe22b6c3f98add05022b7c0eb831d07fa2b6456a82bd2a5e279a3f8c5c50b86170456f8ad515b255ec28f858127d62b74569840709e615dc0dd81b7144a294c0b085e90ea629b42b786771dbd13e63f680e515be171456d44bf8376288a0a0c1470281090627c87f10482096c809430781ee0e4c183887326b9110e323918c80cb019423784bf0885041608289a282cf059c0b088d290cf29742768a5690c7000c8bf8f4890c34e0c4ac485b83762c1a416c0c30a8d18ae4bc831181862d32129caa905562c5211dcb6904a60954128823b2172405407b8bc7221218ac0248311072d18ae12a82512172028c0f1425390b639ec1298e59178e03dc05181e3064a0c445be42798ed61a84315423d970a3b4a03cd05d1dc60be4810403f81462ea45e380f703ea09e45c2823d17ae398c1b8803f1cba09cc3878d51103e386c103807916fe39ba40fc33d07b109e65e381f50146) (q (ReplayFast.packedGroup 6 0x86201ec00d0762000404a807906e24bc45d88079007a038c00683b106e2496419b403d801a0ec4000807906e24bc40518355076a09846e1835b24b2030c72f90cf218200f48034079801a0ed413082630146370c1d8835b00020d5404a80790f1a1f540bf87430e8204545d8812503d6043c98a815502d6068403f8e7b0dca39d20d0d0150dca403a0b5d0e10dca436a03fc03d1fc2379487e827100fd055682f8e43208e00f47f8412580020af43f24079801a0ed4131800101ee049403c80e3001a0ec404a88a92875049600683b504c2098c0518dc307620d6c000858f012a04945d888a903ce1d04ac589ab0ecd049600080f706d22df409281551e9200f44288f030bfe41fa0aac001072e03da01ec03b013a3d2424b803c824b0274000910921ca306c7a4407996fa03ec58b400d81460034000835503421984092816b1b861e142c7801d01ee02541d7826316d60ddc3a0931124121dc43b392610f56196c324878d246a16843168a0f03a611141d383e10d0e01e40aa846f152208b42719040834305ac006800106aa028c04a83ab16fe1f543a0837682d7028c006800106aa05ac1d5870f16fe30a4135416b82d6482408a800106aa0de492e823c82d7028c006800106aa06840b5878d07361f520b5c001001a06844dd80a306aa19840b5837904c603dc58b81d32d3a0f920e9c00d00020d542c7874126221d9c151923482d7000407b80a302d5068600080f701460eac1b8837302d730a41f6400d800200341d581a103a60dcc4e2816a83a703dc00683ab041a074c0d0800106aa028c5a48f6b04334964061c0c31b2a298a106c1a1001a0eac447800101ee0dc40e889c51055068604a8653001a0eac0008355012a068414b92f106e6180a0d0c0f70756074c0008115159a4bc49889679138a4eb4553400d80020d542c780a301ee02540d08219058a1d0498892090ee21d9c35883b72cf20e9c1f08c99017603fc00695c3030e0b4c53c8b0f159a08340eb42d381ee025416987eb15b6083456542d38fd629da162c7cb034108660d0809506ee068404a821916821fac33c42a387c248342a1421980021dc43d585a12622163c3a087670cb60d5407b80a30546086439a82e50eb618543118dcb100908661d780010ee21eac2d093110b1e1d043b3835501460de45b5817b043215bc09282c50d0617b413442c5a4120b4c98842a380021dc43d585a124c24c44904858f0e821d9c1aa8a1506f22dac0d082a302f615bc162868305a7461cb3242c58cb6110c79e8095100a11bc89f84bd15e90a8e7a2865b01ee028c2608ebf05ca1d6c30a8443100a3cf42378529227e2bca0d0c00106aa1f342c780f7014602545b582a303420584205838905ca1c2430a86230e7e49841698685251a11bc90684e30839068616282a300020de45b583550f9a163c051817b04320e2492e81a707660e6c3de87670d060682151c35505460df21d9c17b034e034c16341a180022dac051801d01ee02545058a850f5617549b08685251a11bc84094ad03422bd21d4c00101ee0fc46f482f71b590e262c780010146184430d935f05a50b16000837916d60d543e6858f01ee0e24205882b02f605fc0e882c5231200041aa87cd0b1e4c5477781a70e820df20e8c1d114f10e260008b6b06aa1f342c780f70146025417287090432185430e86230e7e498416985db1dde1a1421b846108ba19a420e8a77188229e21bec00106aa0f9459580f701461d3c10c848486f3169c3dd436386c62ec20ccc1991ec90d8e90480e50caa1fac3ec92f124120ec407292090fb24bc429d8176867f0b7c015403f8d9e40c412e803e866b0cd43758b8e866b428c372902a864b40bc85686db21690c6e80485291dad0c56196801c860705448e3865c85f30c54aa9426da61624248bd42258dc61bc481741a98bca18220cccfc1040240da0bcc2031fb1040e0cc80fd020613bc6a0400180020ec40bc8284833303f40818d5282f302540bc943b0ec200041aa80c314ba29842e287d914be25e415c80c314a2025452e8393149a0c441e083fd111a225443a88df23fa488c2f7836309c229141d44185832a0584051801d2a8e47b492c8a8f06e222120bcc0010762025492d87f480031fb4000413395b60eec5524001800206640d44001830a06a40b080010266098c1d587a701ee20b40bc87ed22b20d541f1969d035a04a408580d307861e74620417983521fb40bc41a982660a7c00083ab012a0e4c3ec81a915b62c3c55283bb07fa22348f5933f03c71fb458941a98fb2000409983ab07260a7c0dd8a251462287c3f683bb2d5228d20d0cc4115ed061604a89590fda0612099c7ed026602544ac8133030b00041d58355047a0452099c7ed022a06843f68161035200041d5818522ce04cc13080a3003a1d840bc81bd03d62f649c18b93063658a444081d18556299a0d4c00107561fb40c283e2833306640f541a1904e06160d08343026605b40d0800107562e4c3f682610f4e1d8407b8095035223a419d8185022a261436f84c12892010c08483b2830b028c00e80f702fe06142608a910a8506a61aa8095132106860b681a90b7204cc01287ed0bd2000413083ab0f421ea43d380f70146456411983bd0e160d5468e8150833306f40bcc0c300020eac07b809507261f6456d8b1314ba) (ReplayFast.packedGroup 6 0x453c120895925522a0462284d5161d090606780cb14ca2a3c2ca423d800208ee0ba94d71de908be000810b045a394c7ff809d047e041c6dd802f01c6123c209890901622064407823b12b208bc200423b800236ec0b9876f00ee01546e18fb906a207da117c00112122c8c02681c90216338c672802d0156032c5328a1d1e721f1c234422d800208fc852822d213a18f48be917b2a5e3224575422d8002394c85284070926129c571421980022464591421787e64242109c0010fbd08361e089e083d747444fa80e513ee17ac0ec813103ce276c0f589eb06ae172c35081d9017a0f5c50b41f18cf625420f5d1d113ea0f2c2c481d92a2627b4359956b1276225c1ab80bd18fa57e20f3c9f703b217ac09890c913c207c449b88b903ce27ac0f580bb06aa56320f3d1d113ee07642f5813113c207c449991df13ea079c914819513cd07c64a988f883cf2ca405d925d076e27dc4fa89f30fc243242a1956b126e22e448581eb13d61a8437c84d11676079c4ee41eb8b12173ca8989092a1e27b466489e883cf27dc3f085a70b9e2ca44f580bb21922784ab5821d126627948ef91db2452279a0f2c0e513ed0496000812482f300041ed41678fc627ba061c043018503de6ee81791efd02a6278839c81474c6403dd30909bd00f6532945e801b24fc8db4001801a0c7c00080a3007a20c403d4095807623cc8b580ae80ff00e4382407b814600341ac40799f8e125c7ea403d8146003403f858100f60ec490c8727134200f49c185d502ce17a41cd807880f700f48ed800100fe34540068115012a0e4c03d881318f206ec3108a1e80ff02541bb800d012a03dc0518151000201fc0dd8827154a29dc05482a51dd103de07b807f814600341ac8393007a003450d809523b6456450f8a05111a47ac03f811481ef03dc04a832883af1f9c3f08b1883a73c4478986cf1e19068630e861514162d5a0c2c0330d7905ae283850313d105569b881da825329c45398a7b1c0e29f2092c2c904ad040e17582e7044e077401540f984760f42061c58104ed02a60068285001a02544ac829f001a00040518095072620c408a837722b20ff444691eb00ff31e403f81bb0482289203fcadb267e2a9203cc00d0002028c0a8851f0b024fac393876700961fea01ec31f001b0d5400680a3007a56c4000837125e203e401e8313001900f6006803d00f2163c05188bb2c7202541a68186807b01e416380a900f200343a8800104d201fc061824302061e8c01e8161024a2e4c3e74125800203dc04a8377022a0ae43e1410380f202a413482430761030e03c8095094901fe054826900f200343ae83550e1a04b40bf807f018623a408183b10e4e0c12081c373111d030e2c78001014628041d588fe815301e4164825b0e0d01fe2f485e50366213203cc12506b6163c051801d01862a4403c80e3001a1d741aa80a90206370c32681e52d8a0c9c130800f03ee04a44bc83e9048a05ac0aa8311000202540c286e900fe3f2a0c2cd9304e6084c7e04155800202545d8815482d70c440b54129801a0c9cb628751000204a20b5cd7d1f22084c7c64129ab16043c91f87148207163c051801d01862a4403c8355000203dc08183e90552212ca7d410380f2028c00080c3003a0d542c7967f001a02a4548875d020502a6092858f014600740618a9100f200343a88355000222ec043808102fa28dc44283b5044e1c1c08380a9179e16c42d585b709160e4489787cf07d1049603c83b0818701e40bf800d2c721d743a883550b1e00041d880c32cfe4bd4081c9790526000431583f11b1e08447ed40c3876a0ec40bd817f001a58e43ae83550b1e030c1aa80f9845e0452061c0e302e6000404a8cf7110e0ddc36489291f123f8c6f39107196a235203cc00d0146030c07c83ab16f201e207cc00d0b1e028c00e81032c7203e2081c00d06aa030c1f187270eba1c340008095020604b40bf8377060a459ca4441038b1e028c00e80f9952200f2061c00d0e4e1d741aa870d0b1e028c00e80f707264c449049679076e030c1f08a91025a58e40bf830511d20a7c07c81d702060b345648acd26ba1fac4654103800236b47a983071e9e3d343708b0881f303dc04a8acb042e2d740f68dad1e31030e051837307562de43014079800202541bb8065938a07c201ec00d075e091a006c06512f200340328355062100360618079007a0d54006800101ee1f3417180f9061d0036032800d0525019603c803d001a0ec400080f7012a4c140328bb108150196000800d07624c1403c803d01ee019467b81250fd10196000800d07624c140f581610bd2030c03c803d06aa163c07b80a328be04a43e6935f0eaa05fc2ce806502064202094c00d024b00041d893050551030e006800106aa028c04a87d50e822ec42c7800106aa003401e807901461f543a187410186159407b8095081605fc50083a90949030e1d8800101ee0254154840b025a05fc0618a7712f229ec92c81850b8a0edc53a88c514f9030e0fc83a880f300f400683b100020d54051809506e24bc403c87d5068249645d8800101ee030c2424079801a0ec4000837125e2028c1aa956f025202541b18079221e185430e873f0d0a05ec92e812501863412092c001088611bc25394ad129501e607b803d012a00341d8837106c6000424292f106aa))) (q (ReplayFast.packedGroup 6 0x33c2141c0011df109f6000906484f7000466c4277800233ba139c0011b6509c600090a284df00046dc426b800240b2134c0012161098e0008dbe84c300047cb425b800240aa12bc0011f69092e0008e4e848f00047ab424580023bca121c0011f4d09060008e34847f00046cc423b80023a8a118c001071d08be0008e92844b00047fe421f800242aa10cc001216508060008fbe8387000481a418584a20954005413b800204ec4908e4e827709744084139a096094473541378d46002a098c0011416495200bc001002d03ee000823e81df073c18a40df8ef2007206cccb518261fe2033c4410ade019c33640c984161522063c0010eba1d843d640c38c6e081433f40b3a7d2592c9e940af9bca43f41058fe080e700048de8f6080bb00049e1902d04023d6202bc3dd079d002e005805d00ad002e000800b00ba27cc15c896080bb0004039805d205d01ce00080af00e636ea057c00101ea394a039c0df0002394c07e90a480bb03ec72940578016277201bd10303d650ea006c4450b35002e000800d1b7601747528219215a394c0058f5b0136038c0e389c501b1003600080d9021a429401b800b047e01747528e530136038c02b8fb9001a42d403991c5015e04c2039c00101b2002c11f80e300ba3a94729809b006e043485280571f72003485a8219215a3d6c03986c9015e42e43768a78815f000401b805d1d4a1f24848829114cd01ce30e86110c6e073404d80e3141e20dc03f40578002036408690a5006e086402e8ea513aa511c85a8f390cd612c42668b4a806f000410c90ad00163d6c06c805d1d4a08441028dbb1f7204344ea9447288a429479c90b50cd60d0c1a384b1099a42440d6819f1665003602b82952a45002e00080d9001a12b47ff800b00020174752818514cd00360008fb90002002c06c805d1d4a2714533825f1071002e000805d1d4a394c04d80d901c601cc6dd810d214a03bc7ff80b3001a3bd401b80af102a45b441091b7216a27547dc8057050e002c06480c5154e087c84884af09c2067426b835b07ce1f2455285f924210036006864929ad003600080d9016603bc7ff80731b760434852805d1d4a42b400690b529ae0c840bf864f128e030c49280c68167000406c80731b7604348528e5300ba02cc75240ef800203640398dbb021a4294729805d1d4a097c059c8e50bbe42b4075909c80e7000402e8ea51ca6026c06c8053005e03bc856864900e63ffc12f84ad0496177c5bf8a111f7242d484e80110092070c32c83ff1dea08d418590b720d218fc08d8701256e200c343886d2bf608c2039c00101de42b43248e53005e017475280530136038c09b8fb9050e535c77a80730a4e1d7485b8529213a370c985830b091e41a408d85df038a02ca039c00101de42b4039875d000204dc7dc864929ae3bd409c8dc3213a017475282871ca600bc04d80e3216e18fc057881922d21d946ea840f0a7e5aca09cc00100ba3a94729802f05da0c2c834811b0272182c47b813b10a104e608d81c5005e014c04d87f7102a1dca039c00101de42b432494d71dea0714729802f00ba3a94029809b0bbe2dfc11a909d05da0c2c85b83ff20d2046c3fb8829113604e40398fdc826f00043248ce319ca0102077c0011ca600bc02e8ea5013603641058fb9095a3ffc0c28225045e41a40778dc3152e42741ff8635089604dc207889b22da573c167821e826f00046e1909d07fe036402e8ea5095a3ffc6728ce32c3208bc83481c51ca600bc029809b01c6149c09b8ef503060e14a6b4137823627fa077c00101b2017475284ad1ffe08941179069030a0714729802f00a6026c071832106463bd485b811b01de427409b85272616123c059c0b3103220543fe916d111504de00090691dea046c02e8ea51ffe06140e28e53005e014c04d817512ce04da077c52901dd08be1858832844b00042ef823513a2427485b8ef50a5203bc08d90690616207a0c2c001051e0a1c14590b51f7259e484840d980020174752902f01b242d41418185064a2a9a0c2c00100ba3a9481780d9216a0a0c0c28aa6843300043b0875d164642e43d6821781ca281a0c2c0010dba1d8485c40d9800203647dc82390cce44e4a23923e81d3000412b40d9843200048568001205e017475280d91092208c13d805701c6394c04d80e9018a12bc0cf90910d921f24098c0e5164501760008185205e0894117805d1382085a02ec001044a04246dd8e53005e061412b902f01c6338c67290b502620c94324805d1f7208ec103805504fa202a117c001044a061411c8257021236ec81780e3164642e49d385eb04da427411790b50dba08f6072826e845f000485c88f5070e42b47dc86ef075908663b08218844b00040c28219214a04c41128761215904c60c282190fb2038c098822d961e06dc0dd8547146104c62f580e502610866000902f07f642e20c2c00102160614b198b22830b000410c8f5b021642940838dbb01c61d8485689c50422061402a8fb928123ce453c42198432271412f4219800208fc08590a5020e36ec11684450892113484e90ad22f61d8410c422d8002394c7ff809d047e041c6dd802f021642940718ce319ca08b4117909d08ee124c02e86491f7208f402a8077101a205c4e280b2845f00040838dbb047e193c11e804d02160724852822f2616) (q (ReplayFast.packedGroup 6 0x3fc1d7851681ff087c147825b0f920fac1888257052a0c4c07f8460875f039450181610b1e1d0428c83d3075e06a4219c2c705250f4e3a080e50f9213541bd43af890603945528a03296a536c163855e848705842c7874101ca09ec145851706f606a43eb85bb117d07c612180e5162205e4072925f15b65b5c5658aa503e2342458387ed0ee204f41e9872906e204a4b3a85d703da2bd41d784091f950f4e58380bd02a220bc1ca828283e35b5c3f680e50b1e05841ab8179017a04a4443839503e1090e0dd81bd0866266c51989f524b6163c0b0835706aa2b7c1e9840d110e02f41408243159d10ce2f5817903764c443588d09027a10cc50f8a2d0b8228c41558593919e04a2219d3110d6234243f6925f0ee217ac09e83570252261400b8c11086656fc46744498d6e136c37988cf120a16444598b3887ef2614094416b8d42002a09ec16b13d204f457781bd01ca2ba20b5c13d15de0394574816b036e0fdc52a416b82d62bb45698399027a2bbc0728ae912ee06ec0db8a2714aa0d5c0b083550b1e04a444380bd153a2b0c1e981ed04870b348fb824282d704f457780e502f22ba43f6816b14aa497cb6b8a9d158606ec5138357187e04a40f6844882d704f457780e52a8904f60b5813d23a22ba209ec1bb15d604f45698a2706ae30fc1aa8ac3086b12e4094413d82d6474409e843515d605e48ed819516522b0c54e82c18176060610e812882d705ac574818102d60b042cd416b95d62bb42e5859d0bc22b0c1e2836b126624ec8ef889702d6289c2c98357063a02f457195f927ee0af44f4416b95da16740b58aea8bc316745758aed06aa05ac513459d8bc2167451345e195da166c0d88a5523b62b0c54e836b0bbb24d42edc8792d1204a22cec59d15d9172e3ee87e1173116761aa83571419166e5768ad315d6166c513859d0732307454e459d86aa2b0a0b5d14f037227a40b5952f15ca0a84571459b873206ec57481b9036227a452a92d928de2b8c7038ae48303060405e45939a1a35342c980bc88ff086c07d443598e62ba2160caed15d22a740db8a5523b62b0c160812887ef06ec92d8a2686cb0dac0ac843483e307b41004189873248a415594fc83030d5c639412982522cc4533818914fa04a453b85e9037a06ec4ee8a1b06aa0d5c5358a6914f2307c60e893710f62f2445c81950eee584467b80bb14e630543c4847f030229d20c4ca6702522cc40948a770312496c4c4418986ca29ac1e08a79055604a40bc8a7714da07c450d83f714f61db40de89dd06ae29a4afc86bb111a06242cc88b3165202ec06993f314e50fde0f88a1b02521fb41ab8c51002d0d960948a7706aa26220f8c129037629da0e8c5d12a1d04a68e880e5025203942cd81d114fa29bc2c381f1242a29c20f8ca7909d229ec35087dd0b3a1be435a8a668253166c09481f1193a286a0f8c59b025251bc0d88a488253166c96c8a7903e20fdc09441f194e629ec53e876b06ca29e42e58a710d4207c22e5d2d90b3516a62e78b3a8b37166c4ee83550372286a2ceca7b120a47ac4a98a668b3729f453583c514f627740dc8a1b06d624ec44b8a7918fa0d9453d95f90d11165644483a48a93369411f4391808a03a2107c05d04c2083c1c8430185060c042a442a3854604ea2c9c3a115d90a8e17e82fb1e2904ee7c582a305fe3b2a09cc13b0272002a2b2c4ed09e62b8a0e7cc8915d62c0426d8b0e81930154064414f846a03a200ac771039e005401381c9003a0d5c39485f7029d095624b825d04aa0cda2a8c5510015154e2ef89d1046a12f22a8c2190d9e0b4a1e6c5510aa506861e690eb0dca43c2000c0010341157e000860e8aab0004318433580020cd207cc00101f100fe000803e8aa70004368455180021b5a2a4c0010c51150e0008d2e8a43000429045418002177229fc0012a7d0c6600083188587000416144ef80021aaa05cc0010171139600088f089c7000433e44d78002495226ac001173513060009156897b000459e44bb80021d22258c0010f2912be000963a895b00045ab44ab8002267a252c0011365127e0008968891b000424f448580021cc2237c0010c3d007e000801e831f00040c7446980021d1a0bbc00102ed054e0008152844700041114075800201d2230c0010d990966000825888bf0004a4341198002046222ec001250111260008c9288870004544429980020a62220c00117a108e60008238883b00044d2440f80023df2205c001194d0fee00090ba87e70004b1b43ed80023b021f0c0011e710f6e00095ca87a300044c943c380024a1a1dec00122410ed6000955887670004aa043b180022fc21d7c00129b10eb60008d888757000469943a980024e4a1d3c00126ad0e760008c52872f000491e439380023b1a1c8c0011e350e3e0008e5087130004670438780023eda1c2c0011eb10df60008fbc86f300048544377800233b21b9c00119d50dc600087ae86d300048474363800242521a6c001213d0d06000908a866f000481443278002426a192c0010f650c7e00087ac862b00043d8431380023a82188c001214d0c3e0009030860f00046de4305800242ba171c0011ca90b4e00090bc859f000475342c58002424a154c00120d50a8e0008f60852f00047aa4293800232a2148c001204d0a3e0008cde8517000484642858002) (ReplayFast.packedGroup 6 0x79c11e8e750dce062a11ed5ef0f92034c1f384e5167625620f3c11d0dce39d4af787c906a2034c1f441e59c8e0e3c17681e51ce60bfc6fb833d29ae18547d541e585da1a3c19e937683b35624a138e71281237b20b3c3610616391a058c85311120e3c17680b1074902ae345838f008a215c40380ab117607a4739862f22e102ae1c780ab01631e3c1918e7281570bb4429888910ae201c345838f0d5e0e9431c83611ce60c5c723404f886e04f201bc18b0162279c0f289f704860b3c01b824303ca27dc0ec80b113ce02ac02781e713de275c1a980bd02a221c40b3823c848702c44f3839913ea474405540b193c207944fb80b10156062c31088f8847b0a0c3f989f483cb039405540b1815607944f080ab006e476c4f283f903161edc8a081e7126a176c4eb40ab831650eca2480b1032a02ac4fb81d923b62ca44f282c113c102c64f38865031602f4a1989d701560e544fb8355059d02aea1d80b10156279a058d449047a1fb41ab80b1002d08f6a24818b18fa04a40b0835b13ea093c00b80750b161d040bc85e7086621dcb1e89ed047a0f7c3e48c8513ca27841639274847b062c63e89e1058e0eec35b8243207507ae1d080bc809f013c4f38d0d13ea093c11e81eb13ad013e68682c513d606540c585cd127a147c4fa86a100160e8405e82a90efa01d41ee83ad0786013c29680d5079d0aa616289eb031617344fb82a9054251dc4f641bf8d4606fa162c0e5025e079c4eb89e113ee062c8648d0d13ea254c49b88b9058a13442d442c59a1a27d43b581d9031607fc4f68fc5257e27f44f242a99a1a062c4f5857d0b9a27d4350800b07460e8405e832b058e198a11ec2a9017a0b144fb81bb13e208f41a982cf886a2792162c0e528d90aa6a368395047a343407289f513ee18844f0429b8b0a04f2147c4d109d203fa0eac1ed04c1062e4f9811d822a0aa4904811d161e04540ea83dd0315075608e8b0f03aa30440dd8a31036e047414d41d5823a2c3c4ca8115051e297c03a813f03a90a3e147811d822a0aa43f785d124ce28c408e8a12855304540728b0f03aa0aa452f811500ea265409f8c6b05350aa608a80e5051d0a6e2a38016851f06dc587423d8bd608f2082c10502710a2e474812884f70cf45af4275876a43da133c5370e6d095e2c591b88497072ca688169198d001e28f800722f508b60bb84c083e30d543c041cf811a04f20dfc3a30015063623b813c8313168c2db831482b74a5458f85c682a7136c9a941338f920aa2097c909027904768a280748207120c07fd325027902fe25f8aca81630e5405e40ab87ba0f6203ac075020603fc07281f1027a05e40e780b1161e2b74580857727c60e643b688d710fe22cc55380ab080206741ab854704e902ae1dd84310d62518c983859915ee0dbc055847e8163039403a81cf02f2040c0f8813d01622a8421883f715360e640728aa50b8a1db42bb93e311b2477c3cd87990e1a236c93f827b051e1b3c227840716862a8c81f868918d902c60728075039e05e408181f1027a0aac05880bf07322b5c060c449025102fe07281790aee4f8c471889705560a3c35b8ad70776099a058c10301ca07c43c2853b02d6040c07281f10f0a14ec0bc82ab026603fc03a8adb0eda2bfc35b80b1048604f421881cf15ea02ac05f80bb0216202414d8247049619dc339812e817f01d44a3810301ca07c43c2853b15fe03fc7a0898d02f204f405f8a2f0b1e05848f68129110e20149b58a090a4102fe229812881632bfc4c7898b039e038c0ce830f058a0c441ef851102160434565848f059e0b8c18380bf018200bc058881910361ff441a818d02b60b440df836d02ea04744414075820603fc07281f1027a034c0bc807504ae08b40a98c5f225a454c13d828b03122b6a145c29f0b8a488c471889705162b541cc8266851717143509467025109ee54d8aa5153e0e6444c415381ca0a7c12b822d02f21ac40a9828f1549054e06982570f92039435883130d7e1d0414f822d02f2179c1d7827b051e263456d83b305161f04274801115ea08cc62a81530aae15ac66343b38a0206260c48af4875f034c661915284af039412b86b1002e0c4e14f81790f0a0e6429d8add051f17142c9425781a64b3498785bb2b1e2d1203ac0ff01a61d0408180e503e20a3c896848d04ae0ebc1898c6d08020aac8a9807505210ebe0698a7f021d01d66368075299a100426782ab0aae15ac2ae83eb0abd0e2e0bc829587ee4142147c10303e203fc14a915301ca05e424682390d9600440108193108a0a3c189c785073208dc29d429581a63d02147c3f70485095e069811284870a443e481c282070f749c491db07ba1d0499383b3083a0fcc3be80ff01ca07c41e880d3019e4ea4a34913d039e196c12183a1017a14b409481030dea561c64887f884870f743a0932707e6034c89e865b083a51a49d480cf07a20ecc9c181030252148408386f481ff03fc072838a81ff0394a2481f101fe08361d0868881ff039409e80ff13e2279412b89f309e60a3c4f383dd041a090a147c0e502ee07c44f885c5027a27cc91188e3112e0ee4133ccb90251095e072826713e103fe072813d037a2b2c07f83dd161e13dc55283c10372090c51740ff81ca06f456581770e8204f456d81b9077228bc2c78161161e280c27b8aa50486))))) (q (q (q (ReplayFast.packedGroup 6 0x1dd42db884f0a72116c23380ad27a6011c07d81cd113a282c26486c906a62a1c47f866c815b011c32793af2616059c34c403f938a08e4056803f0c2e0472099cb270d6e2962092c7611fa5047611a8324820b0fbc1fa40f98cee04a2060c1c9039a03ea01fc9c50bae00fc07c85a30ba208e426881130182047207cc5d50bae03e401f84d10ba200dc164812511ca0412092c037024a04f4268930b059251242c68473086e154c26c412589ea13ac57a40f9807e17442eb85a3024a134408e8c4501f24c9462b84aa81f304f42b284e915e90306622871101a60a3c0f3403f807e02b64e280e8807f27142ea85d70182061409985d102f2169c3c280f9027e1e941c888e5015a0474084823926160724252813904aa00fc0f38af303d22ca49e384bc82734c2c09c800a827f03042e8817901f21e942ea85d726161e14058825104ba04e682e813905f240841798321017904e6128825d20ba411477182ff1ac602f41859020815b00dc0de80ac8267271409c40c18ba205e42ea85d7018200dc15881330482390c1cf87a5017a03a471e94491c824c2c0b98e3706160c8471987d11be504ce16480c1823a0acc06085d10bae31a44e28e3c818304742ea813301822602099c11d0ba205e42ea85d70b7e169c0998b290176034c0c08af312fa2a7c57886b70f12054c57d813d042604fc046815c8303047415986a503022a8c7558afc830304743528c4b11b22374457890b09361274a51813d090224a40468983042604fc0aec2f5016104ce2e881790baa175c2df85a3071a17bc46c88af0376210c51686a50936127409e8481129903062e889590ba205e462588dd1216236445782b30bae16fc0db81e70d4a126c24e86fd027a12043378a4514b101d61aa83e8805b2aa40168b1100ea28cc0dc8037036229840998b19135e2c542c3815d159e476c0b680c082bb17748a04075805a2c4403a80e5163101d61ab807515520a0458a8c1d164101d65548075006e06d4530925b23b6584458c8acf017626bc0c08b1480eb2aa403a8a6102662c6458a89af06aa0f2c567840d02ba355c8a04075805a2c442c4816100ea04cc0608aa8826700b40728b1081832b7c1dd802d162251bc581921515f22c6449689af1a4a2c5409e8f5f0a1e02ec6804075805a2c44a378b030b12485457c925b23b64724b088b19159e0edc05d89af0e7651fc58a402d837606dc0de8a3314c200dc0168af9155201d492d8cf71632068c581407595522c540de8037036e29840dd8a330bd6266c56f83bb018201d41aa813f04da02342c68acf017a0a04ae18b03059a005c14c86b70265030658a81610bd605e458c87f50d6a49dc464402d836e29840dd8a3302c206f401b80c1160609b462f8cf7005a2e4c07d40c184a62aa458a85eb02f20a1c060813c850f2c542708253155206f401b81b714c206ec51985eb02f2266c046920d25be142c0968797161509f6072817884db01d445681611025093e281813c848b1c6c1b1829705ee09f2121ce3b20a6125c821413b82f204ec1518300847f038ca1d423d8b1a04f2118c4c504c9082618582308333066410493bc845f0fb405e42218cbe196c266420fa6d625620f4ca65007a2e4a0f3c92f14ad07960db8afe83bb228c05e41d98af602c20e2d3df0279067e1e6855082ef026c04e822e829f1fcc18f41018fea005a058c9c5016103d623c813c816307140bb80f90162002c07a811d0d460404048814f095a1fd4588800b0d46067c03a83388203002c07a811d0d4a0714080819f0a2231a407680d3148d071605880f5193e002c8e88c0e833f03d408b80f5023a03a425d800b0d4a03d4285819f15e6154c074419f80161a9435180f50a1602c42bf872f2d862be2058c00b047203d40cf810108ca0474058871101d9067e07480f522fa45eca9780e922fa45ec2e98ba901ea053c926895900ea00b2080c11701eb00dc0cf810101ea00da0cfc2b1047d04560728114816302c418786e5060903d607a824082cf0c8c4d8410f8fae1fd2076c10f01da00da08dc161013d031612283270a5209a202ec05d041e0e1a058c6d50d9e09aa055c4770aaa04f204fd36b1715012617e854e806b453c1364031938a097c7158e6f0d1600c46e18e61016237b416380351a9e011408681e91cd2184424894471c3202ac47b403584be38ac0588ded013e00c46e18e6107fe0714737838f00a600d40248e4706c23bdc42888530ffa222408d8df72c7239cc3c782f3074901260588ded00a60b1c071825f1c56027c0188e6f0d160e3c165816703ca012470c94b703d20a1c47b8e730c2a215417f88231f56031419d819f1cb5059e01880bc809301246fb8013071e0bfc7398b9722ca0cec1d4840b0eb2265a058c0311b860b1c08581071cd211dc6a78579027900c673780b11c320b1c07180311bda042ca048e691ce21b4c0c5403181623864176825f1c560714737838f013e059c72383611dee2144429886b11120e943c78e732c7237dc08d82d505b60cbc306944503ee353c02880310ff9059e0588e1903ba0bb4737838f04be38ac3478e730f1e059c72d835f0b5e07620b3c38f23620d2c30e866703ee39c400d91b705d6214c1ad85948163097c715838f02ce0b1c071825f1c5639bc34580b111ee08849e48ded1ce2396c0858e690616) (ReplayFast.packedGroup 6 0x614200864b05f2004c3f9831122c910063f982c281171fcc9334085811602121ffc3b10e3d0fe62fa85a301a613242b58d0087e3496c0794085810a00aa1f5d1db01e50c962d185b706490f96308845887bf37843718dda87b319944ae43d784a604f21eac65b00c50f4e55281ed15950f4604b85b709ad0a9e031865f0cb64b02059c2a701650f3e47780928777048c0bf830d16d90ee61cc80f2875f1b7c08a43a9809e0b04171436f852e0dba18ec2f5011a04f2150c2c700550a763a685e70539051e241827e81e7051c56d81bb01e5051e0a38587022a039457091d1005a0c7456c85cd054217d218ec12923a200b418e80e5022a075c1d780e515c203cc43e8a9a863b04540728ae101e62abc01681d705023fba11bc213229d051e0dc80f387722b6c07980e515c103ce08a80f312660f44016836b07762b02079ca2507722b6c1e8802d0b1203cc56b951315aa477c11b831c81e72894079873b075103ce3598a25028e0f3c27b83d1005a1f6c3b595f10f7224dc079890b01f21bea1e7ca2507722b6c1e8802d028e0f3c56b88b715aa06145b343cf944a0ee456d83d1005a1f6c2c48147049e544c027950f15aa16842d183cf0d42131c35883d32be224dc48586f9057604a21e9ca2507722b6c2c485e30e721cec2b7816515810f461dc91d115b50f3e5128147079b13c408a43bb86aa28921dcca25037a051a1dac2cd27d50ece02782c109990a861a5836115ae0a8456a43af86a62b02120c4d10de6084a0a3c241028d0e9622580f4848304a412082132a1e174401692c70fb216fc2d383ad15aa03941aa8ae115825a7408a8a530d420f5c1d24241875a2b5415780e506aa0904a8792c70b4e0454b4e84e916560f943b090c2875b0d845b342418696045456b80e523a209045704147828e0ea61aa8ac0873f034c04f43878196027a157c6770229091632582f883ab10bc952804e828f2b6c0de839f144a051c0ea823786ae0a020eacadb046e0abc0ea8ad9028e2b6c0bc81b714a605841228ad506664b444e582ff07490cce11e81cf030d091656d81b714a60cbc05c82452d3a1d6420742af95b6075456c832f02f204b40dd8a25055e06dc52982450e1a4d7446188d91896134405c879d2d3909166838244855f075456c8ad5028e0e1c1ab812d02f22b6c2b88aaf022a04a49d188d711b221d4461935d05e60ccc0f68a9a83ab0cbc56d81d5037606dc5128a53054b2854393824588ba5a720eacadb028e0a040dd8357144906be1978129110e0a940ea4147835e1da456d82af037a0e1c08a89730b0605842f4851f02f204a465c888d112a47ac46f8245005a17141b5922315c2073c3a081870ade051c12a811b01960502122c357155e0cbc2ea8a1524321c9c1ea91f707c609121cfc1bb15b50abe56d82af15b20cbc56d8179073e06ec51281610b1e2a6c443812903da08043f683570eb200b4557871306f90e961ab8aae873f2b8408a8c1d15350e1e197915286df094c17a418b809e133208ac18b022a23f21b6c251009e04f213fc04f0991038e071827e86c7038c47d430781c60c1a047c0e3011d0b26071851481b7038c06d40f181c603c206ec0e301b9045e07182c8806f045c01b4111822200da089c113006d0b16162803685830b0401b4089811200da041c083006d073e0e7803686c3143401b435f8a0200da1a5c507006d042e08580368213042401b410d821a00da067c0cf006d0346068803681a7034c01b40cb819600da040c081006d021e0438036819b033401b4107820e00da19ec17f0a45015e0ca8056867709244314339849258b219ac5a109dd0cae0bc849e8263030409843218e061aa218bc1cd08090c563138954862700fc4af4311807e2e7a077c1c901dd0c1e22285168603111421242f9888a10aa17bc445084d04f623d813c85eb11cc09e42e388ea04f216dc41b02790b5627e813c85a3119409e42cf88ce04f2166c41302790b1e20b813c858b142c09e42c18a0a04f2044c08902790ac622d813c8553115c09e42a3883204f214cc41502790a5e340813c851f1a0c09e428788da04f213cc463027909b6235813c8107020c09e4085810a04f2045c08b027909762bf813c84ab10ec09e4253887204f2128c58b027906962f381a481630e8c058424183ae09e4016423587e2306410889c8845f04f48a28036842704f42878036841f1cac0fd41e9a3a200b20c2c50902790606026864f26164ebc0b38dc282bb282c192413f866a002a056c5e70e9615ba046c047015a0234327930b275e48941ea411d8a3e159c0af879f01f50236056803f023a063c04682c6823b02b448e92da815b011c01f80ad023a04fc21684270c0a1854325846b02ba054407d8575045d05760ae9289003a020c01580e9020e083a0aecc33289104fe05680fb0baa04743938325077a16b43ba8233027e162c321415385f6325a09fc5d50a3e11748ff8869172104760568047023a10a496d84850eee011c21486130c8604e611980fa823b02b4023846b08b604742d085d5275e14fc399803f06a61fb43a980e9026a15bc477891b01f6041c27d9367027205c208ec45b08d604d40568047007e0474216853f0c261ccc19283bd0b661dc41a987530ade23bc48d80fb01d208cc083802109f605c209cc1270659047635387770ee2)) (q (ReplayFast.packedGroup 6 0xe8417b85cd0a3e192c3178619256604242f1834b02162004094803d0cee04dc3c786a1218e295a09bce6f1ef6325c7584109800e03a2056c02d09a2001c20387e700e20d841a580ad016e011c02580e9053e04a433b80af0d422f4ca7540af8cee2bc454f95370d6e295c22984c3145102b6323800b0d422bc40948947153e19dc35b830480e3001c8ce818e800f370c1ab80710f0201c40038958806b13940794007806a0604016864f009a4c2c05b8071108604543508129057205e412e8135000e02b414693fd06a602bc0848035030200b4185841d01e60e6400540af82f2072408594d1001602bc23e83990fea047e1ee80f2815b00b442181150d4204a415c817904ba04d4056825f00160e64079835307e653443fa8fe125420f4a056c02d022a1a840bc80ad0f6e04263fa905e815b00b408a86a1015a13b40dd825b146a0c2c1cc80cb883a03ca056c13503922c4c3a0904b188a013c069868d0d5901c601a930b0b9a059a030c1ed07a606ec50f4035809a193c01a811d00e100d61ab8959006a097c056804d03920184532819301965592030c0ad00c2072402680ed026a013432780070392535c61d82572c9600ac2b782f904a9018602681c90ada03b403080cf18c501860e4804d0ada03b42ac864f177e1e7403082c481db00641c3403586ae25640568035026a013432780070392095c08480ed0196299408f40ed822603b41e782c4823f001c09a804d0c9e095c08f81c9070e318a08fc8ef019e03b2084c9590ada1d043a2823907364b2443080cf122d02b61ab8780810b414c135878f20ad01c6030812e806b02b401a949300e2089c11c40718c9e013408f81c90056058c30380610109017e2519518806b02b402f8035029e04dc08a81290576013432782f900e23684353872f0a9200b2056d19d0069018605682f880bf00d40788136806b017c0a78135009a193c0038035058a128c250836105f216f40ca806112b102b6ad294d724010186191924c806b00d4088405f806a053c02f8061006e097c3ce820880c3524c327804d023e072416284a305f201840a4818680bf053c09a800700be128c250836110be16f202fc79d006a053c104825f006d00d60a78135009a05a4084805f020e00d411c889d05be524c20e895880bf053c09a81090f3a017c0a78135009a193c00381c9039e524c04082f908d200ac05685d3014e0e0202fc135029e05a4084879d009a193c0e4805f015a5ae408940ad89c6559419f405f826a001c026864f03920064041805b00be015c17c85d30e462a34056811d12b1042602680070392128c250810906c249b40b74169829e04d40268007039207c42e9926d02d21284084836102df16f401e8a37010225620b4c79d026a02cc0e48007009a053c0f885d303fe05bc0b441ff86be4914241891f146d07c60a7804d0c9e072417c93e9058a020c0e78a3702de05a40a380d303fe25620b7c1c9020e097c2ad9565007905a636483ae829f053c097804d0c9e05bc24a816882df193c0e489bf029e0a5a0b4c7770efa1fd42dd85a5039205bcb5b414f8c9e013416b82f8829b0924a13917f0ee504de09787808263007400f412384e6112c1a0411d853615f417c40b5822a187400e84a7016a370c07d8137017a04a43a1814f024604741f683930aea19dc12982c704a204f409888330cd904c61f6957f233a020c0e7812f10c200aa08ec123029e1d0c0948001005a02f42538dc301f607cc3ce81150c3a186c308801d2b2e1cdc29885d3083e0b3441d84a90cee16ac243824b03e223bc07183cf00560eb408e812b046605e4897875905ca24a48804123894e1874308800104ce129c02595b30c22095c098814f0e8604a405e8dc3022a05a409c82e9029a048c1ce856f2312199406c42e9827204a4000802d017a18741aa910f073a46240f8c3a10a4105a600e8168829f129c308801d052e053c098804b04ae0be4ad985d3095216ac9af816982d246420a7c0bd094e370c3ae87610eca5b0409d4137822a0004016857b026d04e60bf83028263129c01084872a7646a205ac4a71b8603a2000c00107a2000404b87590649000605a814f0272000405a87270e4a05443ac84d7026216cc2d6874303e259dc12991d1060d07c621e96768273000405a82c5001a04e2000c0b50002474405e81790eb20f6a08fc23d0b060be205ac0b51b8612ba05ac0e903e20c7c1da8251017a12b405a8001007e097c25783ed058e0aa43a9811e83e304a425685ad0b660c7c68380b5000200fc157811503e20d7c2578dc301d204343b187612c321b244948cb483e304a405e8071057607c412f83ed0a8205fc07841f18ec20626135905705e6407a0a7cdc302731d64161411f823e5b2205ac0b5064a03ec6e18dfe816b1d6407d85d7063e062405a94b68003000409c831122ca049c26b87750bae11bc0f8801d029e1d1422182532d91053e0f882c5029e08f43c042e58b7216ac2d8837f225e4c9a0f8c00103e21ddc3ba877106420b0c0f8877700024594009864b0e4e0be20f8c4d702731d64000c31f0ec60074000831305ca053c09c81f1058904e62eb831923fe0074000831305d2004c09c82f9095d04e601081390c9e12ba09cc4ad0eea0c4c09c440181f204520a7c401029d0e4e1c982691e160bec7bf44019a1a) (q (ReplayFast.packedGroup 6 0x64145810b00c203dc019839300921904035406198c20182035c2031246325c6a740499e423a3c70c8641192d00ce00682cf0252001c00c82d101ee0094145810b0a4205e411a82c1058a4d843178947196a24a43f6802d0f1e099417e8136804b006400682cf05a2001c094828b021614840bc8235022a0aa413c85270a3e0b6c01280610eb203dc32082fd017a01c41868dad0e0201ac3c287190ffe20f402480330072353a035c52105fa19040354071800e003416882cf02520064290827905520a2c085851f022a0b6c012806102f208d43ac80f705fa190415191ff275e01ae016878f026d01865e18e871c123c846b98053005e1dcc40c880f00ee05cc4ac805f0e8a4a5a012c52702522f0c2908179046a19d43ac87530d5a00944ac816d06b20bb401e805f1ace3c9c6fe8e83005e1dcc0298819101e244c03b871702ea1bfc3808ebd298e3c6202fc061017d00f610882051246325c6a140258a3e52349548357125659dc01580bd23fe14f41788227179d006600680190a3e0b041548279004217a42f383451252212ca0c8cfe80330034162801926c218440fd81f9177a0d449e24019804a003416282d1059e09e4003803d02520fdc00c80bd0e7a017a01ec00d058a042c01e805f83ee0f940fc4025801a0b14003864b22620094216800f01d2042c0fb803d868e0d0c1998846804b003416882a9059e09e4003851f025205e43ac8bcd00430d24a68401b8a26099200cc1b305da20ccb0c854103120844626400d801a004e00380fa801b004c00680ad000e006402380210036128c250818f0842107c08a8129233a19dc1af88a3017a009409d8761072500960008179004a1c0cacb875d2af22d8c06d83db0702043a00dc021022a00340568007025219dc00d878b0602192c1c981dc803702b41b18007001a0064074810b287a008408a8013039a05e490c8423005a006c01e884b0fea04048678eff1ed6397c756869f02a500f62c0851f0bca08ac50786c10e3a018c0a7401b86fe006a010c00700e20084085818e8043004c8ed81950bd20034056800728be06ac594856106fe0e0c00d805f0602192c196835880370cac05e872f0659006600981cd003200340568007003600ac010803d019e035c1834021839a006400380ad001a004c00d802b12b2058c2c78187047e020200dc197004201ac09389590b1e061c00d80e880d704ac4ac4021862e0dfc95d40138032003405680070042004c29282330d96184c34a80b705f2128c0c7964b24320a0400d8017020201ac08781910349006e009801b01c60432035d2a912b1008e0ae812880430084023800f003200340568179000e008a012c0010e6d008e08a8129046619dc309861b0c46018c0fd823500461d6405e8a430659008601294cd0041009600380ad001a00640e6802b033629945c98401004a033c23e82330736184c30d80b705f2018c035964b004602f2035c40f002e12d4140402586c60c1c06b94b4804300340568007004a02f4010840100d500860bc813b22ca0f6a00cc00d015a05e400380110042045400c80e901f6042c0538227014a04a433b806b002e028432392b305f21d74ab440a19cea3ad478690fd1f020bec9a8406b804a02f4011864725661d5cab482f8804b04d4057832d06a6556c15f82eb0b7a185425180b680471d641c94019815a001c07d80a10046004400c80250f010036003818f233a0032012c11b047d003606a806b000e009407d822701e6063c056835f021a0034063802d0ec20e6400b400d82520a7c02580fb0032035400681490c220be40b380011a0e1b244948cb506a623fa0b3c51f02520284011817901b61d0c3bd8455170e1f14198847d249a25620a4c115025219dc0bc913d03f632d407b85211252341c0a4802c804b035403580230032012c00680ad000e0bdc05b92b30a3e14cc30886130c2a0d8ca1e85e50916033407480fb021a089c3bd812903f600943b894b122b2133c1fa856b073e0f9a012c0e9021a05e4094801903f608d407d82270f06053c3e2802482bb07ec11a40d58096128c29a82f680d702b40358363009601ac05b86190c220bdc29992b3001a03541de80ad000e147ca1e85e501d2042c01e814f822a00b40bc829f021a04a433b820f01ee14843c7879112b2519c7ea812186aa0f4a035c00d009603541de802d015a001c250818f01f60734114812106be04340858115025200f433b814f28361fd43be806b146e100a035c04b077a1fd43a0802d0ec21d8c035824b0b6a0cd2035c1cd007a01ac4ac8381067a1b1c115414f822a04a433b800d009605e400b83ab298a191c17c8063150e147c32f967712b1048607d81cd060e179411f8317007a0c241c040d5800e012c056814f06c603ec0e682330d96184c34a82f90a3e0c1c92281212b8200ac06a94b4829f012c00680ad02f2001c07480fb053e04340e6823302520454309861b0cee0be4031815d0a3e14cc01680db041e148407b81498a761e3c3c8946681b7506c5e640ada3a2045408480ad233a0d82057c72f0489016602c80da815b053c084829f015a00b42688007080e0524023804b00e20d2c08581290cee02bc35086fd120e22bc8ef92fd0e1a46bc1d083010f1618bc09b414f81ca075a0a4c109233a001c05b80fb015a00b41cc80f3044e) (ReplayFast.packedGroup 6 0xb4094864d0c92003410a801300b6061408a86770576021202dc781165208fa029d4c504310136094801300a61e04047802d0046003402c804d05aa08f48ce83f700b60d5411f878102c248ac079888700d60e64130406b837a0f4a02dc7f500d5013600980530f0208fc0b085e9011e008c0068059022a46741fb867700b61fd465d90590b1e013202dc0910026014c3c0823f02c2008c006922b022a19dc009919d02c24cc410a8239165208cc06b861b00b6018c6cf40918026014c183408f80a6008c00682c300920004011800d095e1c840608215026a33f418a862d012259ec2eb932900a6004c4ef830704a646743c08145047a104411f404980921fd2035c9292781016e8ce839101c501663ec82c3007d014e009818500a6173c2c392710ec204540948677233a367a029c11509fe06142e78023001a004c99481290cee0aec0298761233a016471d80e71d2d014eb4a818501e2004a026d35f00c5010609a82ed0ea61d8c029403f842e05e2011c013022e03a401181f50025008e00984ff01ca045415a803f005a24a436483a3061d004e0098023007e0132011c023002604541b0817906be0b1402086c912521fd407c9100808301042f38023002604541b08179058a0fdc094867700b60e241358219021a2244290405b802600b41d0839901e6016c0858ba5017a004c1b088a280b703a4020c02d0046004c08a836106be0b14268848f07ee04a433b804100d602f402d839901e6023c1f7903707ba228a047c77d0026003412f82150411016e006826b071e0c9c085810d04be00ec11d826f0016089419c814d00b6088a035c00d02f20e841358219071e0c9c085825f0eb205dc00582690e26025202dc22d0f92048c1b440238026008c006866f06be0b141b084d10122016c14f81290ec2135c00b802d00d6251c1ea406b822a05e49878929220e1bec3c98905119e47ac55289531625016e0098023001a02441b0817906be08e447683f70ec24c3c4949060809b0034024c4af0e520002020c03f02f200b415986a30dfa241448788b311be4f945528aff074610c435b84b30b22165a011c02311ca02b2011c0e9002604340564013821e004c0248023008204540948677138a02dc247802d009a13cc26e85a915fd01368738e6904e23dc434f8003074200e40aa4041894e191c0098063016a04d402d803d0092004c4e280b707aa0104011c0230026129c32382a68047129c2418071022a004c0118047009604a4049867701c209140bf83930d11012e2ef80068047044406680d30b52120c038801301c2008c17c804b009a01ac960926912b101ae07d879d03e616a40bc8483012e00b403884ab025250ac2908235024e1b0406a4023822205e408a86110c9e04a40118d5d0a42049c06c87c9020901260508013009201ac0534049894e03a402492eb0c9e174c17c406b807e0282024c239011e0282009c0b3014202cc09480b700d6041c0e78089025e051c02489d5184e1b2400980d101720f4401689590732320407940b9984e02240e78107017103460bc8073017357bc23e895880e701cc1004049894e01ac0978179020e051c05980b7050e0a6415880b91252049c7c48e7d05a63aec1e891010c6e012464b40b9816e02e40168741022a07cc3ce80fb07c203543368633016901ae097806a816f001c253406b816e040c059812902f2036c0c68007053201ac1e88017179a08d401680d112523e246f38211220103460e58ecd0fa603441a1828880d702cc09380db031a0a6400380b7025204540f9879d01b203ec1f0806b005a09441eb80d480d70004035851d19f60442093c7f5021f025c00087290649036e05980b70206129c003829900831d8402040d587320e8407980bd04520ffa020c17902520f4400b80410059031e11480f2808303544948d391a6e010406340d58e820346ac583b8818f3e247f182031bcd02de09780b3025205e405b8013031a001c0889409046a14841f795ef07e9004e4a38b630bda004c25340b7828e120c02780d101a6033404b802d016e1d841b640b7802e0e641d08959293603cc05e80a529260a82059c9c5094e02c62ef80e8815f045401f81bf005902b601f80a7816200b2052c23d039e0b8a050c109094d023e34b84a880ef089c0794071887e0344264406b807e025c00394cd01f501867bc8fd3040a43b202dc64701660a1c9e980b500c5014e4778689011d01261d0802c804f05f402d8359280a05c401381270e5a0cb201ec5870ec25b02019d2ab1f39006e1cc816a803300a4079400d801a006408a82130bc60b4415482cf04f2001c09482bb233a006c4744019803204a2017c3b722a64964012d52114a20f045264019801a0b441678007004a23a48ce8018804b00648ce8007001a09e415482cf05a206cc00c81150576006e0108caf189a08445e54019801a0b4415482cf04f2001c16282c1022a04a400c828b02160094019802f26c2251c65a86cf003500be0bc8129046a04543a98675005e0124199402f82522f0c4ac802f02da15142b7402f82520d6402f82ed007a359c6fe8e831d7a00bc3b9805302ea0702024c179046a1d6408a835506ae057c0b080bd164e0fb41738b63196a04cc35b81e48067006400682cf05a2001c0948179046a1d64003800d04f20b3c15482d10252)))) (q (q (ReplayFast.packedGroup 6 0xbbc04c89d5056209b46438fdf00663eb204cc51304f636ba01cc005011e00ec12f80eb028e05ac7c3809900721d647c24099808e02340948099055e039c4d4823702b9026600583ef1ecd00e601d808f04be03ac0a3800b0cde35d42268773103221ac40795af04ca09ec04c8b5f1e9e3d9c197835d28510016047803b04be03ac0a3866f000a3a24083940904ca04a2002c08f0076097c07581470016001417d82fd0072041ca048513025100e674081711d71001601c8637011e00ec12f80eb028e076ca25883f108200148b988d10efe000c0a680f11ac227540618e9081e3051c3378107281208c409440eb828a051c268866f21ba39dc11680fd0c6e03ac64b944b1d6e0014083877f048903ae00582fb05fa3c3c0b89104811f271404740b3889a0632058c27f0465023e01d8149028e02c4822403b8292051c268803b011e08543888e9901d638f2047c9c5007719bc20384d1088e063431a8145028e00ec047825f1cee382c050c9d51c360814094408f8c6a111c01d8149028e38f201dc0fd092600ec937406b813a03f45d94041954605a4586402995a205a454c401981e208e4094801900d60394020824d042e048c01483eb016608ec05d81fe8053028400c919d008200b4078823900d6039412683c9024600a41488399011d048e07881b5044d03c68ce806b00320284020802d01ca03c403a884b041a0a42078c06b0082085c016812900320284078819502460fac05980bb02622b1c0ff8aa0826301ac00c80f1024602cc0b08041042e00b41e6919d0b1202841ab80bd0742096c0e182930ea606a2091c0a1008200b40ca83cd233a04a403582070732068c0918aa081e301ac0728041042e00b41e6919d025200640508aab03222c1407883990346048e12d82af049d03c60b080e5025216241f58b7b110e0d5c0f58260816b007c05a80f4803300640168041a3a201aa00cc019080201ac0d78019037204540918a3502a6058c05081951456161c337824f009e04f407880471a2e002c87983a1008202f2091c0e500d5045613e8123146902d62b482530e521c940984019835e045403580a1037206d40a98a1907d6288c8e8802d042e058c08b890510b247ac1b58a35016a00640718a1f04361ac405d8c76835f0f340dc8152822b01ac05081b902a6068c0f440a99b2a2b42035c1bd00d5001e094818d027a001c2ae82551ba20d549c8406b847e467409485e90f02058408a858f154a082405480a10d120d543a98acb110e01ac0d78f9b18ea0e5412b81a9012d04563c0858f02f20284094919d19760d54a68806b1f49006e00d811480030004a1e40d981b20452120c2410229095e00082c8849b000457d424b800225fa124c00112f509161ef81148487000418e418180020602046c001011908ee0008ac4826704cc08a423980022a7a0f3c00103cd08ce08a80011889067e0cf81148343068408a422d89f20452115c1150002219a114c24d0229089e0008a56844b0dd408a42238002408a10ec621022908663798114842b229c08a420980022bd2103c2ad022907fe10e811483f7217408a41f5800256fa0f9c8cf022907c600089a683df519c08a41e588a204520eec00112f9075e00085fc83a715cc08a41cb80023cba03ec07d0229070625c8114837f126408a41b3abaa04520d2c0011085068e0f781148337254c08a419787f604520cad3970229064e9d18114815b000405641919d1a04520c7d47102290626a2c8114830f450408a4185974e04520bec00126c105de99f811482eb488c08a4171800244c20b7c671022905ae376811482d31ad408a41678d6604520b1c6a10229057e34d811482bb0004216415580022bca0a9c0011451053e3698114829b13a408a41498de204520a3c6e30229051636c8114827f13b408a413980022bc2097c0010bb104ae2798114824f0aac08a41238fc2045208bc6fd0229035e0df8114803f0e9c14b801e80af17a406b8056821f0004b4741058aba2f8c68883a51a4d028615b8128813f02844ac40718d1a027c0d385b900e1027e346809e81f300044be884303ce020408d40a1839e00da03dc1cf12b101e603d84d2807b287c0d18a348027090c10380788003004c8ce803d00020282014c3550051039e3e487f4807b004c08b8115007a039c000802d074604fa01ec0f900261e04000803c8207418c0e1878f20bd03e60008b6701ce00b43b0868901e70e8400b40f185360bd2073c001021d038e5d280f281c30d6c15240dd86b65a7206dc71f01e5015e02b80f281af0d6c5c840d5869e03ca068c35b0735033654980f281830d6c14040b985c203ca05bd25f01e502d61f980f28167584407940ad878603ca053c3b101e5025ea2f80f2812b49240794091872e03ca047d25901e5016e90280f280b30e0c079404d832a03ca024c2dd01e500a61ad83e28047179ca2d400180460134009811500520af48ce80e90c92077c3268129000219dc042802c8053013416a894700b6013400980290c2656ec8ce82388053008c0068059030a012416a805b002600a406e405980460034161802d022a0134309861100b2004c094808f0c92077c32680bd00a619dc16a856904a21d9c07a874102721b0c0e9819f05fe366a047d19d01d1016e02d80e9233a004a02dc013233a008c02681df0002) (q (ReplayFast.packedGroup 6 0xb40b18147029e08e4010821d01ca07c2010c033005a000c0258021007e014c00c812900121e3c1d090ff017a1d4c01280f716be50ac1a3873d06a201a48a193c4804b041c75993511ce500861c2878f1efd006e001804b0012178c01680330036009401082470f1e3dda012c2710f1e43aa010c02d006600242f180030096006c0b1823902520abc102825101ca00940f882b1043a239c3c780211fa1006e094800b1ee643c48738d17040a0bf41578fcf017a09441a994d080130064001804b006600b401f80030012014c032800d04ea001600280fa801300cc016803f0006506c3fa80e9138a1d4c0948009001a006c119802b009e0db40238107010609fc0c580fb0b4616c42dc848b09121b040e680570ade0a74013402b829a04ac104401b801a006c1578271166e43aa00dc00d004a011c08381cf12b203e400d80e2804b0f5c3fc813d0aba083a004c2510ec60abc0294003825200240018019005a00cc0158025017a00c41d083930e26002c15781470075009601580e50b0e178c0948009000600b401f803306ae0d4c012832d059600a401c804902c60b64a684029930a006411d8a2300522b4454c8163033624dc0d8890b14a209040c783f9158d012601c816300862dec7ef8ed10a523f22021c36506d60f1450f893503da59ca01cc15306ca0932012c003005603941a980390012149c019835701be0c349e28024807300b4005816303e2087411c4025825200b400c839903fa009407480fb0732013406b80e50b0e178c32880c7150e036c3b3803907de0fd402c8043042617c41a582af066a075a021c3f90d92036201cc10d0086024c1b7402581ca04a400c81fd07d200940cc809107ea043459d402b8012149c001802d007e00cc015812d00620c341ab8353278a00e41cc80491146088c094803f01961fd40fb83d31fc101261cc85c90a4e0e34039813f03262364461852f0f0e06ec51181b702ae28640658a34807300b401c800a806304a429380bd279605441d087130a42060c1b983772c3100ae0948985001200cc0018651005a006401f803128361d4c3b187f500b60abc024802b017a0e8408c961900b900ae016803306ae00ac00d81a480b7002401980030ca200b41c980c5017a1a241cc802b817200aa024c033005a00fc00c8009130a00c43b1818d05ea073c0278233007252a2018c0530ad226f415781c504a2043417a402b8a4e04bc01687410056058c0398222805703bc16c8959015a283c02d40098066000c016800922f205540b1801b00160e8405e832d059601245648357145a0d9403040098066000c328802d01ae00fc094800907420e6405e830d00560d5c1a9807f145900ae09a851f1e4a050c0a5858123f216942d3803501224c8405380cd00ee1d0c015845501ce019a004c003005a00cc005816302aa147c792858123f2167c0d2817f02f646b42904003805a035c00c803f0066072400481e103be02f41d0800b02c6000c0aa808f1e4a160411191f90376167c0a9817f02f602ac0808741039605041c381e6800700b406b800903be02f41d0800b02c600cc29380030e264f2c0a88bbd032e0d34131826902e650ac064837c80130264a6b80038a4e006401f802d006604a44c28003010a14ac4b789bd08be0abc0a383a107321e3c34481a104260b040978959015a1fd2001c0190252035c12f806f0006002c1d08399017a04d4185835300620c6c25b809d001214a47888f090ec6534403540099e0241f400495a680d714a40358ed11e0a082c0868d64806339e487d90df2212404c0358763295253440868fdf0416378a001c06f01ae097c00c812902c6057c125824900620abc0b78251013609642588003013a45cc1b395670699026e0b18239025200641d083990f1e02f409a8353047653440f68e1d06763e52018c16301ae097c062803107321e3c19d900c813300b401f803329ae023e8bc815502c6002c1d080bd0d120d4c516812900ff2b24551887d00c101ce0dd815280c32c34072885a80bb0174086852080ab08640944051858203fa01dc21306f100e60b181a4806700fc019832306a61d643ae81350ebe00e401d812929a208d201dc03900660c8c1a987590eba1d7c094872f021e0d5c09a80e9003204342fd94d1034a017c349806109263f2a01cc03306460d4c3ac875d18de00e40948d2718de0814a228c8c8073349c5f18211025100ce05e802d0eba1d643af8033136a00e41d0819e807302f401684710d8a03940794033807600e43ac80bd03b200b4019800d123203ca019c033005900ee3ac803f007200ec79f875d0ebe04a405e802d07420a14b0c807280773cfc637827718860bec05e4039807e1d743ac875f02e200ec01c85250a3e582c082403b8bd2178c3da8d291a26158c1d28be480731d7c3ac87512c7200fc3ae81292c3200e49e58234807304a411a807302fe0eec060835901aa4e9c4ac4033985a03ca002c08f000a052401d814702124112002d19d0076023c12f80eb028e00147318f6f0c6e00cc08389d51d5e3f2404d820500fd00ce0a384d10cde02cc6e64005811e00ec12f80eb028e001470580331aa21dfc02880552856386a019c08f04be051c0028e0b007602840754005811e00ec12f80eb068a051c0058005013600e431b81c700fe325c157820505fa) (ReplayFast.packedGroup 6 0x2964010800714c6059c9ee80310f7e08a41aa80a8800f000c0578019003a29649888a150d62296c5268c4b024e235c0f288b3005a19bc217800a800305e400c8161012e0fc41f580d312521b241198001015e058400c81cf0bd204a467d83f7000e00340858da320c23e8471f876104160022003c0af0032073c11e90f51ba61d84003400184661b244948179000243d43b08129055e43a2007c00f002a005c011800115fe000c00d817906ae04a405e8985055e0e5401b81e3043d008e001801902c200140698b29035a16d42c780d106aa0dec98892c8802f02bc0018023000a005c00693eb0252261c1ab8035017a0d54586839503822b22011c00302f2007c011829f025207cc35893111251008e001801b000205e401f88d723d60a5401180bb008a2a840bb87ed1609008e00c8112802b003c0bc8a5d002a2964099802e802b02bc001800f14ba00140068015002f02bc0018005001a05e401f88db24fe007c00c802300561c340948985055e07cc02086b1085e0c94267810b066e0e54344400f86ae000c00c80bd072a005c00e87ed0072003c52e403980061fb41aa875908ba0372007ca63001e296200ec2c10009004e0098b61003a004ca8a8129078e06740db8bc515fe048401d401d815e000c00c8013000a0b04268800d008600749f58b61078e05e40db8b13160e2904014c129055e0864482890f23d622ac3df854b00710076001835726221fb400e80288087004ca8b403580064c443f680298d7e1b042214013803200d42c48013005100d600180190ba2011c1a5808b0053000c01480e5146a045451583cb006a009451188b5117a0d4c68688c3112e02f45168129130a010a023cc33000500a600180190051004e1a580048013004c004403d807a0022022c0790011010e0ad80088083139c004403f89be002201dc1fb001100e60e98008806f01f4004403583660022019c9d9001100c64a78008805f028c004402da60e0022015c9cb0011009e9d28008804b0614004402388120022010c4810011007e2e180088037053400440058032001200ad3eb14b5001600280150225001600a801f01a6006c04f8005003e0054069802b0037293400d8005001219bc01692d702f2297401384df0fda2374531890b02d206fa00dc025025100560028009005a007c14f81290042034c526801102f229742e1801503e61ac40b4931114c5005601080d30022007c115895902f202bc526895b020e04a42f2804f014a08f400591b50c8e005400d805109122a1c2b7816514a207b409240158c8e196c00a4021801204a414f8111004200440bc802f0b8625640dd894500e2011404481f30d6224c4011402f801200840888129003e05e452e898d00e20114044814d055e008c2b5816d099a1324a22805f0b7212247e68fd3103a06aa011c5e5035a069c2d385b50b7216ec265891501f500860028111005a007c043808103a205e40108a5d131a046a010c0050012073c0a6802d011a01b4094829f0b8607cc26f85770d62236c9f59311099a49fc0ea8040803f00240ce8129003e05341578021000a00b496b817921da1fb44ac884b00ea430a010c005003e00b401080230c2619141d383250fda146a010c009000a00b400f92d702f20534094819d236a06dc4ac835507a6049200fc005036a0084016819d009e00bc1288243051e0a5c00f81070752005402885a30b6e1d843ae8370802b00140168181015e110450a87ed002a1afc0be895913f604ec344401f800a00b4027825104860ecc13f86910b461fb400a801e805f00140da802b805a00a62e8822e804f00240a6838a804306d40ce802702f20fdc010800902520534012876120a1009e00292d700590086002802d004200da012c009029a2614157904880470884031402180f60a6c619401b8aba435a007c0090b8612040c4400b827a003407a40098032003c002802d03ba006c0a9800b0042033c00481412431002600780210472034c09c80110466006c0a98009005e02ec11d820902f2055462588d710b208940944021801e002411d801b02a6058400881dd015e001401681791652025c2d385b50b7216ec012802111ae47ac93d824d004e046c0438111001a163c3a087ed261e008c1bd83d90169009e040858f06ae28ea012c00f0012006c0a98161012e0014070802c8013006c0044021841205e40aa81f5189605d426880b0803700440dd8208801f003c1048011800a07a2007c5eb03cd002e008816101d900163c28003800a02f4001803f005a00cc1d0800b02c608e410e81f106621d842f38163074204a413b91d50eca03941078209003606ec004c35502a500160018005025202bc01f802d006600241a994530036002c1cc800e8037058c00d82010f1e3f92007c35328a60d5c0948fe10036003c072805e803708e40f6823a801f0d4ca298fe102522dec00591090f221e1c3aa80b906ae1d9414f866f001e0a5c14780cd00be006410980290be6010c1658034801f2dec0f7814d07a6045c0149217120900263b08002800b00cc016803f00061d841fb8102800702bc0018005009603a2002c003001a012c00d80050006003400c80210016012c094800900663dec87d8d1f0c820bf405e80251bb2080c7ea83530bc607dca6881f9001e184408e4025820e04da010c01b0012))) (q (ReplayFast.packedGroup 3 0x28ac01e96d70002288c0018001022a00445178019000a007451589c70062287c093803d0066004c50c8251016e1fb450a8741071a28b401381e511ae19bc43a88b30ece00b4394854d222e02f2002c001143e00040098a19003204540088a2f007e235c4598005146a009451580d323d605dc0c38095144500160018001022a0044517803f11ba242c0199311143e1ac402a4001802600440018179001e000452e800712b6001401a931114b21ac40174005800602bc0bc800f00022974003803f11ae22cc1158a63004a2964002800d27d6296c526884b02d200a2003c00f0002297400f822b02f2006411e81cf003a) (q (ReplayFast.packedGroup 2 0x2a943df893510f224040944007800206ec00483eb000605e45898129077e261452096591276225c1fe83950d39000e00187ed0a86001a004c00512b1001e0018005000228540a880bd0fda05e400383290505001e0018005017a48241ca811f12b100160b98001800600040098019143200445178005003a) (ReplayFast.packedGroup 0 0x22001400081bb000e000c0bc8c79017e29040ac873b078a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36880 : (runProg 6 (evenMask 217) (s36880,get4 s36880 0) p36880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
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
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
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
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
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
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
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
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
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
  intro h14 h16 h32 h70 h78 h84 h87 h92 h96 h118 h120 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36880 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3323,Z7602,(R u1 Z3 1)⟩,⟨Z990,Z4812,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6078 u70 70),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2492 49),(R Z6934 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z172,Z3591,Z7722,Z172⟩,⟨Z1157,(R (R Z5089 u14 14) u78 78),Z1157,Z1157⟩,⟨(R u45 Z1892 45),Z6378,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),(R Z7049 u118 118),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u16 Z370 16),Z3823,Z7847,(R u16 Z370 16)⟩,⟨Z1327,(R (R (R Z5174 u14 14) u78 78) u120 120),Z1327,Z1327⟩,⟨Z2079,Z6622,Z2079,Z2079⟩,⟨(R u49 Z2902 49),(R Z7274 u118 118),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z606,(R (R Z4160 u14 14) u78 78),Z606,Z606⟩,⟨Z1506,(R Z5580 u87 87),Z1506,Z1506⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6795,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u109 Z3151 109),Z7482,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3382,(R Z7639 u118 118),(R u65 Z28 65)⟩,⟨Z1064,(R (R Z4908 u14 14) u78 78),Z1064,Z1064⟩,⟨Z1776,Z6162,Z1776,Z1776⟩,⟨(R u113 Z2514 113),(R Z6959 u70 70),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3637,Z7781,(R u65 Z232 65)⟩,⟨Z1202,(R (R (R Z5108 u14 14) u78 78) u87 87),Z1202,Z1202⟩,⟨Z1970,Z6438,Z1970,Z1970⟩,⟨Z2748,Z7139,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z437 65),Z3873,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1347 92),(R Z5227 u87 87),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6676 u118 118),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2979,Z7406,Z2979,Z2979⟩⟩,⟨⟨Z761,(R (R Z4186 u14 14) u78 78),Z761,Z761⟩,⟨(R u32 Z1532 32),(R Z5834 u120 120),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u109 Z2314 109),(R Z6825 u118 118),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3188,Z7509,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,Z7667,(R u1 Z45 1)⟩,⟨Z1101,(R (R Z4975 u87 87) u120 120),Z1101,Z1101⟩,⟨(R u107 Z1830 107),Z6226,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2531 49),(R Z6980 u70 70),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z319,Z3707,Z7802,Z319⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R Z5127 u14 14) u78 78),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2032,Z6502,Z2032,Z2032⟩,⟨Z2830,Z7191,Z2830,Z2830⟩⟩,⟨⟨Z489,(R (R Z3980 u14 14) u78 78),Z489,Z489⟩,⟨(R u92 Z1390 92),(R (R Z5335 u84 84) u87 87),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2206,(R Z6716 u70 70),Z2206,Z2206⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7429,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4600,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u32 Z1577 32),Z5970,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u45 Z2330 45),Z6855,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3237,Z7541,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3546,Z7686,(R u65 Z125 65)⟩,⟨Z1126,(R (R Z5071 u14 14) u78 78),Z1126,Z1126⟩,⟨Z1873,Z6330,Z1873,Z1873⟩,⟨(R u113 Z2605 113),(R Z7017 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z352 u87 87),Z3763,(R Z7829 u118 118),(R Z352 u87 87)⟩,⟨Z1287,(R (R Z5147 u14 14) u78 78),Z1287,Z1287⟩,⟨Z2057,Z6582,Z2057,Z2057⟩,⟨Z2851,Z7231,Z2851,Z2851⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4130 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1471,(R Z5531 u87 87),Z1471,Z1471⟩,⟨(R u107 Z2234 107),(R Z6744 u118 118),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7460,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z928,(R (R (R Z4754 u14 14) u78 78) u87 87),Z928,Z928⟩,⟨(R (R Z1619 u87 87) u96 96),Z6022,(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6878 u118 118),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u32 Z3273 32),(R Z7563 u118 118),(R u32 Z3273 32),(R u32 Z3273 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3337,(R Z7614 u118 118),(R u1 Z12 1)⟩,⟨Z996,Z4876,Z996,Z996⟩,⟨Z1742,(R Z6098 u70 70),Z1742,Z1742⟩,⟨(R u49 Z2499 49),(R Z6941 u70 70),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z180,Z3602,Z7732,Z180⟩,⟨Z1161,(R (R Z5094 u14 14) u78 78),Z1161,Z1161⟩,⟨(R u109 Z1930 109),Z6390,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R Z7078 u118 118),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z386,Z3828,(R Z7851 u118 118),Z386⟩,⟨(R u92 Z1334 92),(R (R (R Z5179 u14 14) u78 78) u120 120),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2086,Z6634,Z2086,Z2086⟩,⟨(R u113 Z2937 113),(R Z7283 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z618,(R (R Z4168 u14 14) u78 78),Z618,Z618⟩,⟨Z1514,Z5587,Z1514,Z1514⟩,⟨(R u107 Z2275 107),Z6801,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3169,Z7487,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3412,Z7653,(R u65 Z32 65)⟩,⟨Z1077,(R (R Z4913 u14 14) u78 78),Z1077,Z1077⟩,⟨Z1780,Z6182,Z1780,Z1780⟩,⟨(R u113 Z2518 113),(R Z6964 u70 70),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3654,Z7785,(R Z244 u70 70)⟩,⟨(R u32 Z1209 32),(R (R (R Z5113 u14 14) u78 78) u87 87),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z1993 u70 70) u118 118),Z6458,(R (R Z1993 u70 70) u118 118),(R (R Z1993 u70 70) u118 118)⟩,⟨Z2754,Z7144,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z449 65),Z3877,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1352,Z5247,Z1352,Z1352⟩,⟨Z2175,Z6688,Z2175,Z2175⟩,⟨(R u124 Z2985 124),Z7410,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4312 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1552,(R Z5843 u120 120),Z1552,Z1552⟩,⟨(R u109 Z2318 109),Z6830,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3200,Z7514,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7673,(R u65 Z69 65)⟩,⟨Z1105,(R (R (R Z5057 u14 14) u78 78) u84 84),Z1105,Z1105⟩,⟨Z1850,Z6298,Z1850,Z1850⟩,⟨(R u113 Z2552 113),(R (R Z6988 u70 70) u118 118),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z323,Z3713,Z7811,Z323⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z5132 u14 14) u78 78),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2044,Z6514,Z2044,Z2044⟩,⟨(R (R Z2837 u87 87) u120 120),Z7200,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z501,(R Z4068 u87 87),Z501,Z501⟩,⟨(R u92 Z1395 92),(R Z5391 u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2216 43),(R Z6720 u70 70),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),Z7435,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4648,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1581 32),Z5978,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u45 Z2335 45),Z6862,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3246,(R Z7548 u118 118),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3555,(R Z7701 u118 118),(R u65 Z130 65)⟩,⟨(R (R Z1144 u70 70) u118 118),(R (R (R Z5075 u14 14) u78 78) u84 84),(R (R Z1144 u70 70) u118 118),(R (R Z1144 u70 70) u118 118)⟩,⟨Z1877,Z6338,Z1877,Z1877⟩,⟨(R u113 Z2616 113),(R Z7022 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z356,Z3773,Z7834,Z356⟩,⟨Z1305,(R (R Z5160 u14 14) u78 78),Z1305,Z1305⟩,⟨Z2061,Z6592,Z2061,Z2061⟩,⟨Z2855,Z7237,Z2855,Z2855⟩⟩,⟨⟨(R u107 Z554 107),(R (R (R Z4136 u14 14) u78 78) u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1487,(R Z5551 u87 87),Z1487,Z1487⟩,⟨(R u107 Z2238 107),Z6781,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,Z7466,Z3105,Z3105⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4759 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z6042 u70 70),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6883,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u32 Z3280 32),Z7569,(R u32 Z3280 32),(R u32 Z3280 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3357,(R Z7627 u118 118),(R u65 Z20 65)⟩,⟨Z1005,(R Z4885 u120 120),Z1005,Z1005⟩,⟨Z1756,Z6118,Z1756,Z1756⟩,⟨(R u113 Z2506 113),(R Z6946 u70 70),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3616,(R Z7772 u118 118),(R Z190 u84 84)⟩,⟨Z1165,(R (R (R Z5098 u14 14) u78 78) u120 120),Z1165,Z1165⟩,⟨Z1955,Z6406,Z1955,Z1955⟩,⟨(R u113 Z2719 113),(R Z7091 u118 118),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3842,(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨Z1338,(R (R Z5185 u14 14) u78 78),Z1338,Z1338⟩,⟨(R Z2096 u120 120),Z6650,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨Z2963,(R Z7289 u118 118),Z2963,Z2963⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4172 u14 14) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1518,Z5789,Z1518,Z1518⟩,⟨(R u45 Z2299 45),Z6806,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3177,Z7496,Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,Z7657,(R u1 Z37 1)⟩,⟨Z1093,(R (R (R Z4917 u14 14) u78 78) u120 120),Z1093,Z1093⟩,⟨(R u43 Z1789 43),Z6198,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2523 49),(R Z6970 u70 70),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z269 u14 14),Z3675,Z7789,(R Z269 u14 14)⟩,⟨(R u32 Z1215 32),(R (R Z5118 u14 14) u78 78),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2006,Z6476,Z2006,Z2006⟩,⟨Z2787,(R Z7163 u118 118),Z2787,Z2787⟩⟩,⟨⟨Z474,Z3881,Z474,Z474⟩,⟨Z1371,(R Z5288 u120 120),Z1371,Z1371⟩,⟨Z2195,(R Z6698 u118 118),Z2195,Z2195⟩,⟨Z2989,(R Z7419 u118 118),Z2989,Z2989⟩⟩,⟨⟨(R u32 (R u16 Z783 16) 32),(R Z4415 u87 87),(R u32 (R u16 Z783 16) 32),(R u32 (R u16 Z783 16) 32)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z5864 u120 120),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2322 109),Z6837,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3208 u118 118),Z7531,(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩⟩,⟨⟨⟨Z88,Z3521,Z7677,Z88⟩,⟨Z1109,(R (R Z5061 u14 14) u78 78),Z1109,Z1109⟩,⟨Z1859,Z6306,Z1859,Z1859⟩,⟨(R Z2574 u118 118),(R Z7004 u70 70),(R Z2574 u118 118),(R Z2574 u118 118)⟩⟩,⟨⟨Z333,Z3733,Z7816,Z333⟩,⟨Z1266,(R (R Z5137 u14 14) u78 78),Z1266,Z1266⟩,⟨Z2049,Z6526,Z2049,Z2049⟩,⟨Z2842,(R Z7211 u118 118),Z2842,Z2842⟩⟩,⟨⟨(R Z508 u78 78),Z4100,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1442 92),(R (R Z5414 u84 84) u120 120),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2225 43),(R (R Z6727 u70 70) u118 118),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7442,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z883,Z4708,Z883,Z883⟩,⟨Z1585,Z5994,Z1585,Z1585⟩,⟨(R u109 Z2358 109),(R Z6870 u118 118),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3260,Z7555,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z160,Z3564,Z7706,Z160⟩,⟨Z1149,(R (R (R Z5080 u14 14) u78 78) u84 84),Z1149,Z1149⟩,⟨Z1882,Z6348,Z1882,Z1882⟩,⟨Z2635,(R Z7028 u70 70),Z2635,Z2635⟩⟩,⟨⟨Z360,Z3799,(R Z7838 u118 118),Z360⟩,⟨Z1313,(R (R Z5165 u14 14) u78 78),Z1313,Z1313⟩,⟨Z2065,Z6600,Z2065,Z2065⟩,⟨Z2859,Z7247,Z2859,Z2859⟩⟩,⟨⟨Z559,(R (R Z4144 u14 14) u78 78),Z559,Z559⟩,⟨Z1493,(R Z5566 u87 87),Z1493,Z1493⟩,⟨(R u43 Z2243 43),Z6787,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3134 109),Z7474,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z958,(R (R Z4763 u14 14) u78 78),Z958,Z958⟩,⟨(R u32 Z1629 32),(R Z6052 u70 70),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2475,(R Z6904 u70 70),Z2475,Z2475⟩,⟨(R u124 Z3296 124),Z7577,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7632,(R u65 Z24 65)⟩,⟨(R Z1014 u28 28),(R (R Z4904 u14 14) u78 78),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1771,Z6140,Z1771,Z1771⟩,⟨(R u113 Z2510 113),(R Z6954 u70 70),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z194,Z3620,Z7776,Z194⟩,⟨Z1169,(R (R (R Z5103 u14 14) u78 78) u87 87),Z1169,Z1169⟩,⟨Z1964,Z6422,Z1964,Z1964⟩,⟨(R Z2731 u118 118),(R Z7114 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1343,(R (R Z5192 u14 14) u78 78),Z1343,Z1343⟩,⟨(R Z2101 u120 120),Z6662,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨Z2971,Z7400,Z2971,Z2971⟩⟩,⟨⟨(R u109 Z664 109),(R (R (R Z4176 u14 14) u78 78) u120 120),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u32 Z1523 32),(R Z5812 u120 120),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u45 Z2310 45),Z6820,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3181,Z7504,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3489,(R Z7663 u118 118),(R u1 Z41 1)⟩,⟨Z1097,(R (R Z4948 u84 84) u120 120),Z1097,Z1097⟩,⟨(R u107 Z1818 107),Z6210,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2527 49),(R Z6976 u70 70),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z273 u14 14),Z3684,(R Z7793 u118 118),(R Z273 u14 14)⟩,⟨(R u32 Z1219 32),(R (R Z5122 u14 14) u78 78),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2021,Z6488,Z2021,Z2021⟩,⟨Z2807,(R Z7168 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z483,Z3885,Z483,Z483⟩,⟨(R Z1385 u28 28),(R Z5308 u120 120),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2202,Z6708,Z2202,Z2202⟩,⟨Z2999,Z7425,Z2999,Z2999⟩⟩,⟨⟨(R u32 (R u16 Z794 16) 32),Z4512,(R u32 (R u16 Z794 16) 32),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u32 Z1573 32),(R Z5954 u70 70),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u109 Z2326 109),Z6851,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3232,(R Z7535 u118 118),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,Z7681,(R u65 Z115 65)⟩,⟨Z1113,(R (R Z5066 u14 14) u78 78),Z1113,Z1113⟩,⟨Z1866,Z6318,Z1866,Z1866⟩,⟨(R u49 Z2588 49),(R Z7008 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z347 u87 87),Z3759,Z7822,(R Z347 u87 87)⟩,⟨Z1278,(R (R Z5142 u14 14) u78 78),Z1278,Z1278⟩,⟨Z2053,Z6570,Z2053,Z2053⟩,⟨Z2846,Z7226,Z2846,Z2846⟩⟩,⟨⟨(R u43 Z522 43),Z4120,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R Z5505 u120 120),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u107 Z2229 107),Z6736,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7456,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z907,(R Z4747 u120 120),Z907,Z907⟩,⟨Z1610,Z6010,Z1610,Z1610⟩,⟨(R Z2381 u78 78),(R Z6874 u118 118),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3264,Z7559,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z164,Z3575,Z7711,Z164⟩,⟨Z1153,(R (R (R (R Z5084 u14 14) u78 78) u84 84) u120 120),Z1153,Z1153⟩,⟨Z1887,Z6366,Z1887,Z1887⟩,⟨(R Z2649 u60 60),(R (R Z7032 u70 70) u118 118),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z366,Z3813,(R Z7843 u118 118),Z366⟩,⟨Z1317,(R (R Z5170 u14 14) u78 78),Z1317,Z1317⟩,⟨Z2069,(R Z6614 u118 118),Z2069,Z2069⟩,⟨Z2864,Z7264,Z2864,Z2864⟩⟩,⟨⟨Z593,(R (R Z4156 u14 14) u78 78),Z593,Z593⟩,⟨Z1497,(R (R Z5573 u87 87) u120 120),Z1497,Z1497⟩,⟨(R u43 Z2249 43),Z6791,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3143 109),Z7478,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z4768 u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u32 (R u16 Z1641 16) 32),(R Z6068 u70 70),(R u32 (R u16 Z1641 16) 32),(R u32 (R u16 Z1641 16) 32)⟩,⟨(R Z2485 u80 80),(R (R Z6913 u70 70) u118 118),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3318,Z7597,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,Z7603,(R u1 Z4 1)⟩,⟨Z992,(R Z4821 u87 87),Z992,Z992⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6082 u70 70),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2493 49),(R Z6935 u70 70),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z174,Z3595,(R Z7728 u118 118),Z174⟩,⟨Z1158,(R (R Z5090 u14 14) u78 78),Z1158,Z1158⟩,⟨(R u109 Z1918 109),Z6382,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2668 124),Z7068,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u16 Z371 16),Z3825,Z7848,(R u16 Z371 16)⟩,⟨(R Z1328 u28 28),(R (R Z5176 u14 14) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2080,Z6624,Z2080,Z2080⟩,⟨(R u113 Z2924 113),Z7277,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4162 u14 14) u78 78),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1507,(R (R Z5582 u87 87) u120 120),Z1507,Z1507⟩,⟨(R u107 Z2272 107),Z6797,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3153,(R Z7483 u118 118),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3388,Z7641,(R u65 Z29 65)⟩,⟨Z1065,(R (R Z4909 u14 14) u78 78),Z1065,Z1065⟩,⟨Z1777,Z6166,Z1777,Z1777⟩,⟨(R u113 Z2515 113),(R Z6960 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3639,Z7782,(R u65 Z233 65)⟩,⟨(R u32 Z1203 32),(R (R (R Z5109 u14 14) u78 78) u87 87),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1980,Z6442,Z1980,Z1980⟩,⟨Z2749,Z7140,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1348 92),(R Z5230 u87 87),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6678,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2982,(R Z7407 u118 118),Z2982,Z2982⟩⟩,⟨⟨Z764,(R (R Z4188 u14 14) u78 78),Z764,Z764⟩,⟨(R u32 Z1534 32),Z5838,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u109 Z2315 109),Z6826,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3191,Z7510,Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3498,Z7668,(R u65 Z63 65)⟩,⟨Z1102,Z5023,Z1102,Z1102⟩,⟨Z1833,Z6230,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R Z6981 u70 70),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z320,Z3708,Z7803,Z320⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R Z5129 u14 14) u78 78),(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨Z2035,Z6504,Z2035,Z2035⟩,⟨(R Z2834 u120 120),Z7193,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z495,(R Z3986 u84 84),Z495,Z495⟩,⟨(R u92 Z1391 92),(R (R (R Z5336 u84 84) u87 87) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2212 43),(R Z6717 u70 70),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7430 u118 118),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4616,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u32 Z1578 32),Z5972,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u45 Z2331 45),Z6857,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3239,Z7545,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3550,Z7687,(R u65 Z126 65)⟩,⟨Z1132,(R (R Z5072 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1874,Z6332,Z1874,Z1874⟩,⟨(R u113 Z2612 113),(R (R Z7018 u70 70) u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z353,Z3764,Z7831,Z353⟩,⟨Z1301,(R (R Z5157 u14 14) u78 78),Z1301,Z1301⟩,⟨Z2058,(R Z6586 u118 118),Z2058,Z2058⟩,⟨Z2852,(R Z7234 u118 118),Z2852,Z2852⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4132 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1472,(R (R Z5538 u87 87) u120 120),Z1472,Z1472⟩,⟨(R u107 Z2235 107),Z6758,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),Z7462,(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4755 u14 14) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R (R Z1620 u87 87) u96 96),Z6026,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6879 u118 118),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u32 Z3274 32),Z7565,(R u32 Z3274 32),(R u32 Z3274 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3351,(R Z7623 u118 118),(R u1 Z14 1)⟩,⟨Z999,Z4878,Z999,Z999⟩,⟨Z1749,Z6102,Z1749,Z1749⟩,⟨(R u49 Z2500 49),(R (R Z6942 u70 70) u118 118),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z182,Z3613,Z7769,Z182⟩,⟨Z1162,(R (R Z5095 u14 14) u78 78),Z1162,Z1162⟩,⟨(R u109 Z1931 109),Z6394,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),Z7086,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z389,Z3829,Z7852,Z389⟩,⟨(R u92 Z1335 92),(R (R Z5181 u14 14) u78 78),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2088,(R Z6638 u118 118),Z2088,Z2088⟩,⟨Z2942,Z7285,Z2942,Z2942⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4169 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1515,Z5626,Z1515,Z1515⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6802 u118 118),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3171,Z7488,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3415,Z7654,(R u65 Z34 65)⟩,⟨(R Z1089 u87 87),(R (R Z4914 u14 14) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1781,Z6186,Z1781,Z1781⟩,⟨(R u113 Z2520 113),(R Z6966 u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z257,Z3658,Z7786,Z257⟩,⟨(R u32 Z1210 32),(R (R (R Z5114 u14 14) u78 78) u87 87),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z1994 u70 70) u118 118),Z6460,(R (R Z1994 u70 70) u118 118),(R (R Z1994 u70 70) u118 118)⟩,⟨Z2756,Z7149,Z2756,Z2756⟩⟩,⟨⟨Z455,Z3878,Z455,Z455⟩,⟨Z1353,Z5257,Z1353,Z1353⟩,⟨Z2176,(R Z6690 u118 118),Z2176,Z2176⟩,⟨(R u124 Z2986 124),Z7411,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4376 u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1554,Z5846,Z1554,Z1554⟩,⟨(R u109 Z2319 109),Z6833,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3205 u118 118),Z7517,(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R Z7674 u118 118),(R u65 Z70 65)⟩,⟨Z1106,(R (R Z5058 u14 14) u78 78),Z1106,Z1106⟩,⟨Z1853,Z6300,Z1853,Z1853⟩,⟨(R u113 Z2556 113),(R Z6991 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z328,Z3715,(R Z7812 u118 118),Z328⟩,⟨Z1254,(R (R Z5133 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2046,(R Z6518 u118 118),Z2046,Z2046⟩,⟨(R (R Z2838 u87 87) u120 120),Z7201,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z505,Z4076,Z505,Z505⟩,⟨Z1397,(R (R Z5399 u84 84) u120 120),Z1397,Z1397⟩,⟨(R u43 Z2222 43),(R Z6722 u70 70),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),Z7436,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4680 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1582 32),Z5982,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u45 Z2337 45),Z6863,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3252,Z7551,Z3252,Z3252⟩⟩⟩,⟨⟨⟨Z139,Z3557,Z7702,Z139⟩,⟨(R (R Z1145 u70 70) u118 118),(R (R (R Z5076 u14 14) u78 78) u84 84),(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1878,Z6342,Z1878,Z1878⟩,⟨(R u113 Z2617 113),(R (R Z7023 u70 70) u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z357,Z3774,Z7835,Z357⟩,⟨Z1306,(R (R (R Z5161 u14 14) u78 78) u120 120),Z1306,Z1306⟩,⟨Z2062,Z6594,Z2062,Z2062⟩,⟨Z2856,Z7239,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4138 u14 14) u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1488,(R Z5559 u87 87),Z1488,Z1488⟩,⟨(R u107 Z2239 107),Z6782,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3108 45),Z7467,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z934,(R (R Z4760 u14 14) u78 78),Z934,Z934⟩,⟨(R Z1624 u87 87),(R Z6044 u70 70),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨Z2435,(R Z6889 u70 70),Z2435,Z2435⟩,⟨(R u32 Z3284 32),Z7571,(R u32 Z3284 32),(R u32 Z3284 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3359,(R Z7628 u118 118),(R u65 Z21 65)⟩,⟨Z1008,(R Z4894 u120 120),Z1008,Z1008⟩,⟨Z1768,Z6126,Z1768,Z1768⟩,⟨(R u113 Z2507 113),(R Z6947 u70 70),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3617,Z7773,(R Z191 u84 84)⟩,⟨Z1166,(R (R Z5100 u14 14) u78 78),Z1166,Z1166⟩,⟨Z1956,Z6414,Z1956,Z1956⟩,⟨(R u113 Z2720 113),Z7098,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z403 u70 70) u80 80),Z3845,(R (R Z403 u70 70) u80 80),(R (R Z403 u70 70) u80 80)⟩,⟨Z1340,(R (R Z5186 u14 14) u78 78),Z1340,Z1340⟩,⟨(R Z2098 u120 120),Z6652,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2965,Z7291,Z2965,Z2965⟩⟩,⟨⟨(R u109 Z659 109),(R (R (R Z4173 u14 14) u78 78) u120 120),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1519,Z5791,Z1519,Z1519⟩,⟨(R u45 Z2300 45),Z6810,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3178,(R Z7497 u118 118),Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3471,Z7658,(R u1 Z38 1)⟩,⟨(R Z1094 u87 87),(R (R Z4919 u14 14) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨(R u43 Z1801 43),Z6202,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2524 49),(R Z6971 u70 70),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z270,Z3680,Z7790,Z270⟩,⟨(R u32 Z1216 32),(R (R Z5119 u14 14) u78 78),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2017,(R Z6478 u118 118),Z2017,Z2017⟩,⟨Z2795,Z7165,Z2795,Z2795⟩⟩,⟨⟨Z475,Z3882,Z475,Z475⟩,⟨(R Z1381 u28 28),(R Z5294 u120 120),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2196,(R Z6700 u118 118),Z2196,Z2196⟩,⟨Z2990,Z7421,Z2990,Z2990⟩⟩,⟨⟨(R u16 Z784 16),(R Z4420 u87 87),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5865 u120 120),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2323 109),Z6848,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3209 u118 118),Z7532,(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3522,(R Z7678 u118 118),(R u1 Z89 1)⟩,⟨Z1110,(R (R Z5062 u14 14) u78 78),Z1110,Z1110⟩,⟨Z1862,Z6308,Z1862,Z1862⟩,⟨Z2575,(R (R Z7005 u70 70) u118 118),Z2575,Z2575⟩⟩,⟨⟨Z335,Z3735,Z7817,Z335⟩,⟨Z1267,(R (R Z5139 u14 14) u78 78),Z1267,Z1267⟩,⟨Z2050,Z6528,Z2050,Z2050⟩,⟨Z2843,Z7215,Z2843,Z2843⟩⟩,⟨⟨Z509,Z4104,Z509,Z509⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5435,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u107 Z2226 107),(R Z6729 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7443,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z894,(R Z4720 u120 120),Z894,Z894⟩,⟨Z1587,Z5998,Z1587,Z1587⟩,⟨(R u109 Z2360 109),Z6871,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3261,Z7556,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z161,Z3569,Z7707,Z161⟩,⟨Z1150,(R (R (R Z5081 u14 14) u78 78) u84 84),Z1150,Z1150⟩,⟨Z1884,Z6350,Z1884,Z1884⟩,⟨Z2640,(R Z7029 u70 70),Z2640,Z2640⟩⟩,⟨⟨(R u16 Z361 16),Z3800,(R Z7839 u118 118),(R u16 Z361 16)⟩,⟨Z1314,(R (R Z5166 u14 14) u78 78),Z1314,Z1314⟩,⟨Z2066,Z6602,Z2066,Z2066⟩,⟨Z2861,Z7260,Z2861,Z2861⟩⟩,⟨⟨Z565,(R (R Z4146 u14 14) u78 78),Z565,Z565⟩,⟨Z1494,(R Z5567 u87 87),Z1494,Z1494⟩,⟨(R u43 Z2244 43),Z6788,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3137 109),(R Z7475 u118 118),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z959,(R (R (R Z4764 u14 14) u78 78) u120 120),Z959,Z959⟩,⟨(R u32 (R u16 Z1633 16) 32),(R Z6056 u70 70),(R u32 (R u16 Z1633 16) 32),(R u32 (R u16 Z1633 16) 32)⟩,⟨Z2482,(R Z6905 u70 70),Z2482,Z2482⟩,⟨(R u124 Z3302 124),Z7579,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3376,Z7634,(R u65 Z25 65)⟩,⟨Z1042,(R (R (R Z4905 u14 14) u78 78) u84 84),Z1042,Z1042⟩,⟨Z1772,Z6142,Z1772,Z1772⟩,⟨(R u113 Z2511 113),(R (R Z6955 u70 70) u118 118),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,Z7777,(R u1 Z195 1)⟩,⟨Z1172,(R (R (R Z5104 u14 14) u78 78) u87 87),Z1172,Z1172⟩,⟨Z1966,Z6426,Z1966,Z1966⟩,⟨Z2736,Z7117,Z2736,Z2736⟩⟩,⟨⟨(R u1 Z414 1),Z3861,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1344 92),(R (R Z5194 u84 84) u87 87),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6666,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2973 124),Z7402,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4182 u14 14) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1526,Z5818,Z1526,Z1526⟩,⟨(R u45 Z2311 45),Z6821,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3182,Z7506,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3491,Z7664,(R u1 Z42 1)⟩,⟨Z1098,(R Z4952 u87 87),Z1098,Z1098⟩,⟨(R u107 Z1819 107),Z6214,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2528 49),(R Z6977 u70 70),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z300,Z3686,Z7794,Z300⟩,⟨Z1220,(R (R (R Z5123 u14 14) u78 78) u120 120),Z1220,Z1220⟩,⟨Z2022,Z6490,Z2022,Z2022⟩,⟨Z2809,Z7171,Z2809,Z2809⟩⟩,⟨⟨(R Z484 u14 14),Z3886,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u92 Z1387 92),(R Z5319 u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2203,Z6710,Z2203,Z2203⟩,⟨(R u43 Z3018 43),Z7426,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u32 (R u16 Z796 16) 32),Z4524,(R u32 (R u16 Z796 16) 32),(R u32 (R u16 Z796 16) 32)⟩,⟨(R u32 Z1574 32),(R Z5956 u70 70),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u109 Z2327 109),(R Z6852 u118 118),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3234,Z7536,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R Z7682 u118 118),(R u65 Z116 65)⟩,⟨Z1114,(R (R Z5067 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1867,Z6320,Z1867,Z1867⟩,⟨(R u113 Z2602 113),(R Z7011 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z349 u87 87),Z3760,Z7826,(R Z349 u87 87)⟩,⟨Z1279,(R (R Z5143 u14 14) u78 78),Z1279,Z1279⟩,⟨Z2054,Z6572,Z2054,Z2054⟩,⟨Z2847,Z7227,Z2847,Z2847⟩⟩,⟨⟨(R u43 Z528 43),(R (R Z4122 u14 14) u78 78),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1466,Z5508,Z1466,Z1466⟩,⟨(R u107 Z2230 107),Z6739,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3092 124),(R Z7457 u118 118),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z908,(R (R Z4751 u14 14) u78 78),Z908,Z908⟩,⟨Z1611,Z6012,Z1611,Z1611⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6875,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3266,Z7560,Z3266,Z3266⟩⟩⟩,⟨⟨⟨Z165,Z3577,Z7712,Z165⟩,⟨Z1154,(R (R (R Z5086 u14 14) u78 78) u84 84),Z1154,Z1154⟩,⟨Z1888,Z6370,Z1888,Z1888⟩,⟨(R Z2650 u60 60),(R (R Z7033 u70 70) u118 118),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u16 Z367 16),Z3816,(R Z7844 u118 118),(R u16 Z367 16)⟩,⟨Z1324,(R (R Z5171 u14 14) u78 78),Z1324,Z1324⟩,⟨Z2072,(R Z6616 u118 118),Z2072,Z2072⟩,⟨Z2865,Z7267,Z2865,Z2865⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4157 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1498,(R Z5576 u87 87),Z1498,Z1498⟩,⟨(R u43 Z2251 43),Z6792,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3145 109),(R Z7479 u118 118),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),Z4769,(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u32 (R u16 Z1645 16) 32),(R Z6070 u70 70),(R u32 (R u16 Z1645 16) 32),(R u32 (R u16 Z1645 16) 32)⟩,⟨(R Z2486 u80 80),(R Z6916 u70 70),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3319,Z7598,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3326,Z7604,(R u1 Z8 1)⟩,⟨Z993,(R Z4834 u120 120),Z993,Z993⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6086 u70 70) u118 118),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2495 49),(R Z6937 u70 70),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z176,Z3596,(R Z7729 u118 118),Z176⟩,⟨Z1159,(R (R Z5091 u14 14) u78 78),Z1159,Z1159⟩,⟨(R u109 Z1924 109),Z6384,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7073,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u16 Z373 16),Z3826,(R Z7849 u118 118),(R u16 Z373 16)⟩,⟨(R Z1330 u28 28),(R (R Z5177 u14 14) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2082,Z6628,Z2082,Z2082⟩,⟨(R u113 Z2928 113),(R Z7279 u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4164 u14 14) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1510,(R (R Z5583 u87 87) u120 120),Z1510,Z1510⟩,⟨(R u107 Z2273 107),Z6798,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3158,(R Z7484 u118 118),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3390,Z7642,(R u65 Z30 65)⟩,⟨Z1067,(R (R Z4910 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1778,Z6174,Z1778,Z1778⟩,⟨(R u113 Z2516 113),(R Z6962 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3641,(R Z7783 u118 118),(R u65 Z237 65)⟩,⟨(R u32 Z1206 32),(R (R (R Z5110 u14 14) u78 78) u87 87),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z1991 u70 70),Z6450,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2750,(R Z7141 u118 118),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z443 65),Z3875,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1350,(R Z5233 u87 87),Z1350,Z1350⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6682,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z2983 124),Z7408,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z767,(R (R Z4259 u84 84) u87 87),Z767,Z767⟩,⟨(R Z1544 u14 14),(R Z5839 u120 120),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2316 109),Z6827,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3196,Z7511,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3500,(R Z7669 u118 118),(R u65 Z64 65)⟩,⟨Z1103,(R Z5025 u120 120),Z1103,Z1103⟩,⟨Z1837,Z6294,Z1837,Z1837⟩,⟨(R u113 Z2550 113),(R Z6984 u70 70),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z321,Z3710,Z7806,Z321⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R Z5130 u14 14) u78 78),(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2041,Z6506,Z2041,Z2041⟩,⟨(R (R Z2835 u87 87) u120 120),Z7194,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨Z499,(R (R Z4050 u14 14) u78 78),Z499,Z499⟩,⟨(R u92 Z1392 92),(R (R Z5339 u84 84) u87 87),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u43 Z2213 43),(R Z6718 u70 70),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7432,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4636 u120 120),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u32 Z1579 32),Z5974,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u45 Z2332 45),Z6858,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3241,Z7546,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3551,Z7697,(R u65 Z127 65)⟩,⟨(R Z1142 u70 70),(R (R (R Z5073 u14 14) u78 78) u84 84),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1875,(R Z6334 u118 118),Z1875,Z1875⟩,⟨(R u113 Z2613 113),(R Z7020 u70 70),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z354,Z3765,Z7832,Z354⟩,⟨Z1302,(R (R Z5158 u14 14) u78 78),Z1302,Z1302⟩,⟨Z2059,(R Z6588 u118 118),Z2059,Z2059⟩,⟨Z2853,Z7235,Z2853,Z2853⟩⟩,⟨⟨(R u107 Z548 107),(R (R (R Z4134 u14 14) u78 78) u87 87),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1473,(R Z5540 u87 87),Z1473,Z1473⟩,⟨(R u107 Z2236 107),(R Z6760 u118 118),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7463,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4756 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1621 u96 96),Z6028,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6880 u118 118),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3278,Z7566,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7625,(R u1 Z18 1)⟩,⟨Z1001,(R Z4879 u120 120),Z1001,Z1001⟩,⟨Z1754,Z6110,Z1754,Z1754⟩,⟨(R u49 Z2502 49),(R Z6944 u70 70),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z185,Z3614,Z7770,Z185⟩,⟨Z1163,(R (R Z5096 u14 14) u78 78),Z1163,Z1163⟩,⟨Z1939,Z6398,Z1939,Z1939⟩,⟨(R u49 Z2694 49),Z7087,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z398,Z3830,Z398,Z398⟩,⟨(R u92 Z1336 92),(R (R Z5182 u14 14) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2090,Z6642,Z2090,Z2090⟩,⟨Z2946,Z7286,Z2946,Z2946⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4170 u14 14) u78 78),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1516,(R Z5643 u120 120),Z1516,Z1516⟩,⟨(R u107 Z2277 107),Z6803,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3173,Z7489,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z35,Z3417,Z7655,Z35⟩,⟨(R Z1090 u87 87),(R (R Z4915 u14 14) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1782,Z6188,Z1782,Z1782⟩,⟨(R u113 Z2521 113),(R (R Z6967 u70 70) u118 118),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3671,(R Z7787 u118 118),Z263⟩,⟨Z1211,(R (R Z5115 u14 14) u78 78),Z1211,Z1211⟩,⟨(R (R Z1995 u70 70) u118 118),Z6466,(R (R Z1995 u70 70) u118 118),(R (R Z1995 u70 70) u118 118)⟩,⟨Z2757,Z7151,Z2757,Z2757⟩⟩,⟨⟨Z459,Z3879,Z459,Z459⟩,⟨Z1358,Z5267,Z1358,Z1358⟩,⟨Z2177,(R Z6694 u118 118),Z2177,Z2177⟩,⟨(R u124 Z2987 124),Z7412,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z775 u80 80),(R Z4392 u87 87),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1563,(R Z5848 u120 120),Z1563,Z1563⟩,⟨(R u109 Z2320 109),Z6834,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3206 u118 118),(R Z7518 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3510,Z7675,(R u65 Z71 65)⟩,⟨Z1107,(R (R (R Z5059 u14 14) u78 78) u87 87),Z1107,Z1107⟩,⟨Z1856,Z6302,Z1856,Z1856⟩,⟨(R u113 Z2557 113),(R Z7002 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z330,Z3719,(R Z7813 u118 118),Z330⟩,⟨Z1255,(R (R (R Z5134 u14 14) u78 78) u120 120),Z1255,Z1255⟩,⟨Z2047,(R Z6520 u118 118),Z2047,Z2047⟩,⟨(R Z2839 u87 87),Z7206,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z506 u78 78),Z4080,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1403,(R (R Z5408 u84 84) u120 120),Z1403,Z1403⟩,⟨(R u43 Z2223 43),(R Z6725 u70 70),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),Z7439,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4692,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1583,Z5984,Z1583,Z1583⟩,⟨(R u109 Z2356 109),(R Z6865 u118 118),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3255,Z7552,Z3255,Z3255⟩⟩⟩,⟨⟨⟨Z141,Z3560,Z7703,Z141⟩,⟨(R (R Z1146 u70 70) u118 118),(R (R (R Z5077 u14 14) u78 78) u84 84),(R (R Z1146 u70 70) u118 118),(R (R Z1146 u70 70) u118 118)⟩,⟨Z1879,Z6344,Z1879,Z1879⟩,⟨Z2626,(R Z7026 u70 70),Z2626,Z2626⟩⟩,⟨⟨(R u16 Z358 16),Z3794,Z7836,(R u16 Z358 16)⟩,⟨Z1307,(R (R Z5163 u14 14) u78 78),Z1307,Z1307⟩,⟨Z2063,Z6596,Z2063,Z2063⟩,⟨Z2857,Z7240,Z2857,Z2857⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4140 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1489,(R Z5561 u87 87),Z1489,Z1489⟩,⟨(R u107 Z2240 107),Z6784,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3115 45),Z7468,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z941,(R (R Z4761 u14 14) u78 78),Z941,Z941⟩,⟨(R u32 Z1627 32),(R Z6046 u70 70),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u16 Z2455 16),(R Z6896 u70 70),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u124 Z3291 124),(R Z7574 u118 118),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3372,(R Z7629 u118 118),(R u65 Z22 65)⟩,⟨(R Z1010 u28 28),Z4896,(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨Z1769,Z6134,Z1769,Z1769⟩,⟨(R u113 Z2508 113),(R Z6950 u70 70),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3618,Z7774,(R Z192 u84 84)⟩,⟨Z1167,(R (R Z5101 u14 14) u78 78),Z1167,Z1167⟩,⟨Z1959,Z6418,Z1959,Z1959⟩,⟨(R u113 Z2725 113),Z7109,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3847,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1341,(R (R (R Z5188 u14 14) u78 78) u120 120),Z1341,Z1341⟩,⟨(R Z2099 u120 120),Z6654,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R Z2968 u60 60),Z7292,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 Z660 109),(R (R (R Z4174 u14 14) u78 78) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u32 Z1520 32),(R Z5792 u120 120),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u45 Z2306 45),Z6812,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3179,Z7499,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3472,Z7659,(R u1 Z39 1)⟩,⟨Z1095,(R (R Z4920 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u43 Z1802 43),Z6204,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2525 49),(R Z6973 u70 70),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z271 u14 14),Z3682,(R Z7791 u118 118),(R Z271 u14 14)⟩,⟨Z1217,(R (R Z5120 u14 14) u78 78),Z1217,Z1217⟩,⟨Z2018,(R Z6480 u118 118),Z2018,Z2018⟩,⟨Z2796,Z7166,Z2796,Z2796⟩⟩,⟨⟨(R Z480 u14 14),Z3883,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R Z1382 u28 28),(R Z5303 u120 120),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2199,Z6702,Z2199,Z2199⟩,⟨Z2991,Z7422,Z2991,Z2991⟩⟩,⟨⟨(R u32 (R u16 Z785 16) 32),Z4484,(R u32 (R u16 Z785 16) 32),(R u32 (R u16 Z785 16) 32)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5868,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2324 109),Z6849,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3210 u118 118),Z7533,(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3524,Z7679,(R u1 Z91 1)⟩,⟨Z1111,(R (R Z5064 u14 14) u78 78),Z1111,Z1111⟩,⟨Z1863,Z6314,Z1863,Z1863⟩,⟨(R u49 Z2576 49),(R Z7006 u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z341,Z3756,(R Z7819 u118 118),Z341⟩,⟨Z1275,(R (R Z5140 u14 14) u78 78),Z1275,Z1275⟩,⟨Z2051,Z6530,Z2051,Z2051⟩,⟨Z2844,Z7218,Z2844,Z2844⟩⟩,⟨⟨(R Z510 u78 78),(R Z4108 u120 120),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5473,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u107 Z2227 107),Z6733,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7453,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z904,Z4732,Z904,Z904⟩,⟨Z1590,Z6002,Z1590,Z1590⟩,⟨(R u109 Z2361 109),Z6872,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3262,(R Z7557 u118 118),Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z162,Z3572,(R Z7708 u118 118),Z162⟩,⟨Z1151,(R (R (R Z5082 u14 14) u78 78) u84 84),Z1151,Z1151⟩,⟨Z1885,Z6354,Z1885,Z1885⟩,⟨Z2641,(R Z7030 u70 70),Z2641,Z2641⟩⟩,⟨⟨(R u16 Z364 16),Z3810,Z7841,(R u16 Z364 16)⟩,⟨Z1315,(R (R Z5167 u14 14) u78 78),Z1315,Z1315⟩,⟨Z2067,Z6606,Z2067,Z2067⟩,⟨Z2862,(R Z7261 u118 118),Z2862,Z2862⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4148 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1495,(R (R Z5568 u87 87) u120 120),Z1495,Z1495⟩,⟨(R u43 Z2246 43),(R Z6789 u118 118),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3139 109),Z7476,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z960,(R (R Z4766 u14 14) u78 78),Z960,Z960⟩,⟨(R u32 (R u16 Z1635 16) 32),(R Z6058 u70 70),(R u32 (R u16 Z1635 16) 32),(R u32 (R u16 Z1635 16) 32)⟩,⟨(R Z2483 u80 80),(R Z6908 u70 70),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7584 u118 118),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3378,Z7635,(R u65 Z26 65)⟩,⟨Z1044,(R (R Z4906 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1774,(R Z6154 u118 118),Z1774,Z1774⟩,⟨(R u113 Z2512 113),(R Z6957 u70 70),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R Z7778 u118 118),(R u1 Z200 1)⟩,⟨Z1173,(R (R (R Z5106 u14 14) u78 78) u87 87),Z1173,Z1173⟩,⟨Z1967,Z6430,Z1967,Z1967⟩,⟨Z2742,Z7119,Z2742,Z2742⟩⟩,⟨⟨Z429,Z3866,Z429,Z429⟩,⟨(R u92 Z1345 92),(R Z5223 u87 87),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6670,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z2975 124),Z7403,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z724,(R (R Z4183 u14 14) u78 78),Z724,Z724⟩,⟨Z1528,(R Z5819 u120 120),Z1528,Z1528⟩,⟨(R u45 Z2312 45),Z6823,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3184,Z7507,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7665,(R u1 Z43 1)⟩,⟨Z1099,(R Z4962 u120 120),Z1099,Z1099⟩,⟨(R u107 Z1827 107),(R Z6218 u118 118),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2529 49),(R (R Z6978 u70 70) u118 118),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z310,Z3688,Z7795,Z310⟩,⟨(R u32 Z1221 32),(R (R Z5125 u14 14) u78 78),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2028,Z6498,Z2028,Z2028⟩,⟨Z2810,Z7188,Z2810,Z2810⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z3978 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u92 Z1388 92),(R (R Z5328 u84 84) u87 87),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2204,Z6712,Z2204,Z2204⟩,⟨(R u43 Z3019 43),Z7427,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u32 (R u16 Z797 16) 32),Z4536,(R u32 (R u16 Z797 16) 32),(R u32 (R u16 Z797 16) 32)⟩,⟨(R u32 Z1575 32),Z5958,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u109 Z2328 109),Z6853,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3235,Z7537,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3543,(R Z7683 u118 118),(R u65 Z117 65)⟩,⟨Z1115,(R (R Z5068 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1869,Z6322,Z1869,Z1869⟩,⟨(R u113 Z2603 113),(R (R Z7012 u70 70) u118 118),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z350 u87 87),Z3761,(R Z7827 u118 118),(R Z350 u87 87)⟩,⟨Z1281,(R (R (R Z5144 u14 14) u78 78) u120 120),Z1281,Z1281⟩,⟨Z2055,Z6574,Z2055,Z2055⟩,⟨Z2849,Z7229,Z2849,Z2849⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4124 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1467,(R Z5521 u87 87),Z1467,Z1467⟩,⟨(R u107 Z2232 107),Z6742,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7458,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z926,(R (R (R Z4752 u14 14) u78 78) u84 84),Z926,Z926⟩,⟨Z1614,(R Z6014 u118 118),Z1614,Z1614⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6876,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u32 Z3268 32),(R Z7561 u118 118),(R u32 Z3268 32),(R u32 Z3268 32)⟩⟩⟩,⟨⟨⟨Z166,Z3579,(R Z7714 u118 118),Z166⟩,⟨Z1155,(R (R (R Z5087 u14 14) u78 78) u84 84),Z1155,Z1155⟩,⟨Z1889,Z6372,Z1889,Z1889⟩,⟨Z2651,(R Z7035 u70 70),Z2651,Z2651⟩⟩,⟨⟨(R u16 Z368 16),Z3817,(R Z7845 u118 118),(R u16 Z368 16)⟩,⟨Z1325,(R (R Z5172 u14 14) u78 78),Z1325,Z1325⟩,⟨Z2076,Z6618,Z2076,Z2076⟩,⟨Z2866,Z7270,Z2866,Z2866⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4158 u14 14) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1500,(R (R Z5577 u87 87) u120 120),Z1500,Z1500⟩,⟨(R u107 Z2269 107),Z6793,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u109 Z3147 109),Z7480,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R Z986 u84 84),Z4801,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u32 (R Z1647 u28 28) 32),(R Z6072 u70 70),(R u32 (R Z1647 u28 28) 32),(R u32 (R Z1647 u28 28) 32)⟩,⟨(R u49 Z2490 49),(R Z6932 u70 70),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3321,Z7600,Z3321,Z3321⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3328,Z7611,(R u1 Z9 1)⟩,⟨Z995,Z4868,Z995,Z995⟩,⟨Z1731,(R Z6094 u70 70),Z1731,Z1731⟩,⟨(R u49 Z2497 49),(R Z6940 u70 70),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z178,Z3598,Z7731,Z178⟩,⟨Z1160,(R (R Z5093 u14 14) u78 78),Z1160,Z1160⟩,⟨(R u109 Z1925 109),(R Z6386 u118 118),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z7077,Z2681,Z2681⟩⟩,⟨⟨Z385,Z3827,(R Z7850 u118 118),Z385⟩,⟨Z1332,(R (R Z5178 u14 14) u78 78),Z1332,Z1332⟩,⟨Z2084,Z6630,Z2084,Z2084⟩,⟨(R u113 Z2934 113),Z7282,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4166 u14 14) u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1513,(R Z5586 u87 87),Z1513,Z1513⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6800,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3165,(R Z7485 u118 118),Z3165,Z3165⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3408,Z7652,(R u65 Z31 65)⟩,⟨Z1076,(R (R Z4912 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1779,Z6178,Z1779,Z1779⟩,⟨(R u113 Z2517 113),(R Z6963 u70 70),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3652,Z7784,(R u65 Z239 65)⟩,⟨Z1208,(R (R (R (R Z5111 u14 14) u78 78) u87 87) u120 120),Z1208,Z1208⟩,⟨(R (R Z1992 u70 70) u118 118),Z6452,(R (R Z1992 u70 70) u118 118),(R (R Z1992 u70 70) u118 118)⟩,⟨Z2751,Z7142,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,(R Z5234 u87 87),Z1351,Z1351⟩,⟨Z2155,Z6686,Z2155,Z2155⟩,⟨(R u124 Z2984 124),Z7409,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4272 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1550,Z5842,Z1550,Z1550⟩,⟨(R u109 Z2317 109),Z6828,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3197,Z7513,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3501,Z7672,(R u65 Z65 65)⟩,⟨Z1104,(R Z5032 u120 120),Z1104,Z1104⟩,⟨Z1849,Z6296,Z1849,Z1849⟩,⟨(R u113 Z2551 113),(R Z6987 u70 70),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z322,Z3712,Z7810,Z322⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R Z5131 u14 14) u78 78),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2043,Z6510,Z2043,Z2043⟩,⟨(R (R Z2836 u87 87) u120 120),Z7197,(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨Z500,(R (R Z4052 u14 14) u78 78),Z500,Z500⟩,⟨(R u92 Z1394 92),(R Z5384 u84 84),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2214 43),(R Z6719 u70 70),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),Z7433,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4644,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u32 Z1580 32),Z5976,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u45 Z2334 45),(R Z6859 u118 118),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3244,Z7547,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3553,Z7699,(R u65 Z128 65)⟩,⟨(R Z1143 u118 118),(R (R (R (R Z5074 u14 14) u78 78) u84 84) u87 87),(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨Z1876,(R Z6336 u118 118),Z1876,Z1876⟩,⟨(R u113 Z2614 113),(R Z7021 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3769,(R Z7833 u118 118),(R u16 Z355 16)⟩,⟨Z1304,(R (R Z5159 u14 14) u78 78),Z1304,Z1304⟩,⟨Z2060,Z6590,Z2060,Z2060⟩,⟨Z2854,Z7236,Z2854,Z2854⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4135 u14 14) u78 78) u87 87),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1477,(R Z5541 u87 87),Z1477,Z1477⟩,⟨(R u107 Z2237 107),Z6779,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3099 124),(R Z7464 u118 118),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4757 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1622 u87 87) u96 96),(R Z6034 u70 70),(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6882,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u32 Z3279 32),Z7567,(R u32 Z3279 32),(R u32 Z3279 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z7626,(R u65 Z19 65)⟩,⟨Z1002,Z4884,Z1002,Z1002⟩,⟨Z1755,Z6114,Z1755,Z1755⟩,⟨(R u49 Z2505 49),(R Z6945 u70 70),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3615,Z7771,(R Z188 u84 84)⟩,⟨Z1164,(R (R Z5097 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1943,Z6402,Z1943,Z1943⟩,⟨(R u113 Z2718 113),Z7090,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u80 80),Z3831,(R (R Z400 u70 70) u80 80),(R (R Z400 u70 70) u80 80)⟩,⟨(R u92 Z1337 92),(R (R (R Z5183 u14 14) u78 78) u120 120),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2093,Z6646,Z2093,Z2093⟩,⟨Z2952,(R Z7287 u118 118),Z2952,Z2952⟩⟩,⟨⟨(R u45 Z638 45),(R (R Z4171 u14 14) u78 78),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1517,Z5662,Z1517,Z1517⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6805,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3176,Z7492,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3418,(R Z7656 u118 118),(R u1 Z36 1)⟩,⟨(R Z1091 u87 87),(R (R Z4916 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1784,Z6190,Z1784,Z1784⟩,⟨Z2522,(R Z6969 u70 70),Z2522,Z2522⟩⟩,⟨⟨(R Z268 u14 14),Z3672,Z7788,(R Z268 u14 14)⟩,⟨(R u32 Z1212 32),(R (R Z5116 u14 14) u78 78),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1996,Z6474,Z1996,Z1996⟩,⟨Z2759,(R Z7154 u118 118),Z2759,Z2759⟩⟩,⟨⟨Z469,Z3880,Z469,Z469⟩,⟨Z1360,(R Z5281 u120 120),Z1360,Z1360⟩,⟨Z2178,(R Z6696 u118 118),Z2178,Z2178⟩,⟨(R u124 Z2988 124),Z7414,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z776,(R (R Z4408 u87 87) u120 120),Z776,Z776⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5859 u120 120),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2321 109),(R Z6835 u118 118),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3207,Z7521,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3517,Z7676,(R Z87 u70 70)⟩,⟨Z1108,(R (R Z5060 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1858,Z6304,Z1858,Z1858⟩,⟨(R u113 Z2558 113),(R Z7003 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z331,Z3722,(R Z7814 u118 118),Z331⟩,⟨Z1260,(R (R Z5136 u14 14) u78 78),Z1260,Z1260⟩,⟨Z2048,Z6522,Z2048,Z2048⟩,⟨Z2841,Z7207,Z2841,Z2841⟩⟩,⟨⟨(R Z507 u78 78),Z4092,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1412,(R (R Z5413 u84 84) u120 120),Z1412,Z1412⟩,⟨(R u43 Z2224 43),(R Z6726 u70 70),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),(R Z7440 u118 118),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4704,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z5986,Z1584,Z1584⟩,⟨(R u109 Z2357 109),Z6869,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3258,(R Z7553 u118 118),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z158,Z3563,Z7704,Z158⟩,⟨(R (R Z1147 u70 70) u118 118),(R (R (R Z5079 u14 14) u78 78) u84 84),(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨Z1880,Z6346,Z1880,Z1880⟩,⟨Z2628,(R (R Z7027 u70 70) u118 118),Z2628,Z2628⟩⟩,⟨⟨Z359,Z3795,(R Z7837 u118 118),Z359⟩,⟨Z1312,(R (R Z5164 u14 14) u78 78),Z1312,Z1312⟩,⟨Z2064,Z6598,Z2064,Z2064⟩,⟨Z2858,Z7246,Z2858,Z2858⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4142 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1490,(R (R Z5562 u87 87) u120 120),Z1490,Z1490⟩,⟨(R u107 Z2241 107),Z6785,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),(R Z7470 u118 118),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z954,(R (R Z4762 u14 14) u78 78),Z954,Z954⟩,⟨(R u32 (R u16 Z1628 16) 32),(R Z6050 u70 70),(R u32 (R u16 Z1628 16) 32),(R u32 (R u16 Z1628 16) 32)⟩,⟨Z2456,(R Z6902 u70 70),Z2456,Z2456⟩,⟨Z3293,Z7576,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,Z7631,(R u65 Z23 65)⟩,⟨(R Z1011 u28 28),(R Z4899 u120 120),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1770,Z6138,Z1770,Z1770⟩,⟨(R u113 Z2509 113),(R Z6953 u70 70),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3619,Z7775,(R Z193 u84 84)⟩,⟨Z1168,(R (R (R Z5102 u14 14) u78 78) u87 87),Z1168,Z1168⟩,⟨Z1962,Z6420,Z1962,Z1962⟩,⟨(R u113 Z2726 113),Z7113,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z405 u70 70) u80 80),Z3848,(R (R Z405 u70 70) u80 80),(R (R Z405 u70 70) u80 80)⟩,⟨Z1342,(R (R (R Z5189 u14 14) u78 78) u120 120),Z1342,Z1342⟩,⟨(R Z2100 u120 120),(R Z6658 u118 118),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2970 u60 60),Z7399,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 Z663 109),(R (R (R Z4175 u14 14) u78 78) u120 120),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u32 Z1521 32),(R Z5798 u120 120),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u45 Z2309 45),(R Z6814 u118 118),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3180,Z7503,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3488,Z7662,(R u1 Z40 1)⟩,⟨Z1096,(R Z4944 u84 84),Z1096,Z1096⟩,⟨(R u107 Z1815 107),Z6206,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2526 49),(R Z6975 u70 70),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R Z272 u14 14),Z3683,(R Z7792 u118 118),(R Z272 u14 14)⟩,⟨(R u32 Z1218 32),(R (R Z5121 u14 14) u78 78),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2020,Z6486,Z2020,Z2020⟩,⟨Z2797,(R Z7167 u118 118),Z2797,Z2797⟩⟩,⟨⟨(R Z481 u14 14),Z3884,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R Z1383 u28 28),Z5305,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2201,Z6706,Z2201,Z2201⟩,⟨Z2997,Z7423,Z2997,Z2997⟩⟩,⟨⟨(R u32 (R u16 Z787 16) 32),Z4508,(R u32 (R u16 Z787 16) 32),(R u32 (R u16 Z787 16) 32)⟩,⟨Z1572,(R Z5871 u120 120),Z1572,Z1572⟩,⟨(R u109 Z2325 109),Z6850,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z7534,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3525,Z7680,(R u1 Z100 1)⟩,⟨Z1112,(R (R Z5065 u14 14) u78 78),Z1112,Z1112⟩,⟨Z1864,Z6316,Z1864,Z1864⟩,⟨(R u49 Z2579 49),(R Z7007 u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z344,Z3758,Z7821,Z344⟩,⟨Z1276,(R (R Z5141 u14 14) u78 78),Z1276,Z1276⟩,⟨Z2052,Z6532,Z2052,Z2052⟩,⟨Z2845,(R Z7223 u118 118),Z2845,Z2845⟩⟩,⟨⟨(R Z511 u78 78),Z4116,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5482,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u107 Z2228 107),Z6734,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z3089 124),Z7455,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z906,(R (R Z4733 u14 14) u78 78),Z906,Z906⟩,⟨Z1591,Z6006,Z1591,Z1591⟩,⟨(R u109 Z2363 109),Z6873,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3263,Z7558,Z3263,Z3263⟩⟩⟩,⟨⟨⟨Z163,Z3574,Z7710,Z163⟩,⟨Z1152,(R (R (R Z5083 u14 14) u78 78) u84 84),Z1152,Z1152⟩,⟨Z1886,Z6358,Z1886,Z1886⟩,⟨Z2647,(R (R Z7031 u70 70) u118 118),Z2647,Z2647⟩⟩,⟨⟨Z365,Z3811,Z7842,Z365⟩,⟨Z1316,(R (R (R Z5168 u14 14) u78 78) u120 120),Z1316,Z1316⟩,⟨Z2068,Z6610,Z2068,Z2068⟩,⟨Z2863,Z7263,Z2863,Z2863⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4154 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1496,(R Z5570 u87 87),Z1496,Z1496⟩,⟨(R u43 Z2247 43),Z6790,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3141 109),Z7477,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z4767 u14 14) u78 78),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R u32 (R u16 Z1639 16) 32),(R Z6066 u70 70),(R u32 (R u16 Z1639 16) 32),(R u32 (R u16 Z1639 16) 32)⟩,⟨(R Z2484 u80 80),(R Z6912 u70 70),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3317,Z7587,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3380,Z7638,(R u65 Z27 65)⟩,⟨Z1063,(R (R (R Z4907 u14 14) u78 78) u87 87),Z1063,Z1063⟩,⟨Z1775,Z6158,Z1775,Z1775⟩,⟨(R u113 Z2513 113),(R Z6958 u70 70),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,Z7780,(R u1 Z206 1)⟩,⟨Z1201,(R (R (R Z5107 u14 14) u78 78) u87 87),Z1201,Z1201⟩,⟨Z1969,(R Z6434 u118 118),Z1969,Z1969⟩,⟨Z2745,Z7137,Z2745,Z2745⟩⟩,⟨⟨(R u65 Z434 65),Z3868,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1346 92),(R Z5224 u87 87),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6674 u118 118),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2976 124),Z7405,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u16 Z732 16),(R (R Z4184 u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u32 Z1530 32),(R Z5828 u120 120),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u109 Z2313 109),Z6824,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3185,(R Z7508 u118 118),Z3185,Z3185⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7666,(R u1 Z44 1)⟩,⟨Z1100,(R Z4968 u87 87),Z1100,Z1100⟩,⟨(R u107 Z1828 107),Z6222,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2530 49),(R Z6979 u70 70),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z316,Z3691,Z7796,Z316⟩,⟨Z1224,(R (R Z5126 u14 14) u78 78),Z1224,Z1224⟩,⟨Z2029,Z6500,Z2029,Z2029⟩,⟨Z2827,Z7190,Z2827,Z2827⟩⟩,⟨⟨Z488,(R (R Z3979 u14 14) u78 78),Z488,Z488⟩,⟨(R u92 Z1389 92),(R (R Z5332 u84 84) u87 87),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2205,(R Z6713 u70 70),Z2205,Z2205⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7428,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u16 (R Z799 u14 14) 16),Z4552,(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨(R u32 Z1576 32),Z5962,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2329,Z6854,Z2329,Z2329⟩,⟨Z3236,Z7538,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3545,(R Z7684 u118 118),(R u65 Z118 65)⟩,⟨Z1122,(R (R (R Z5069 u14 14) u78 78) u120 120),Z1122,Z1122⟩,⟨Z1870,Z6326,Z1870,Z1870⟩,⟨(R u113 Z2604 113),(R Z7015 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z351 u87 87),Z3762,(R Z7828 u118 118),(R Z351 u87 87)⟩,⟨Z1286,(R (R Z5146 u14 14) u78 78),Z1286,Z1286⟩,⟨Z2056,Z6578,Z2056,Z2056⟩,⟨Z2850,Z7230,Z2850,Z2850⟩⟩,⟨⟨(R u107 Z542 107),(R (R (R Z4128 u14 14) u78 78) u84 84),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1468,(R Z5530 u87 87),Z1468,Z1468⟩,⟨(R u107 Z2233 107),Z6743,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7459,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z927,(R (R Z4753 u14 14) u78 78),Z927,Z927⟩,⟨Z1617,Z6018,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6877,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3272,(R Z7562 u118 118),Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z167,Z3589,Z7717,Z167⟩,⟨Z1156,(R (R (R Z5088 u14 14) u78 78) u87 87),Z1156,Z1156⟩,⟨Z1890,Z6374,Z1890,Z1890⟩,⟨(R Z2652 u60 60),(R Z7036 u70 70),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z369,Z3818,Z7846,Z369⟩,⟨Z1326,(R (R Z5173 u14 14) u78 78),Z1326,Z1326⟩,⟨Z2077,Z6620,Z2077,Z2077⟩,⟨Z2893,Z7271,Z2893,Z2893⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4159 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1503,(R Z5579 u87 87),Z1503,Z1503⟩,⟨(R u107 Z2270 107),Z6794,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3150 109),Z7481,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z988 u87 87),(R Z4809 u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6074 u70 70),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2491 49),(R Z6933 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3322,(R Z7601 u118 118),Z3322,Z3322⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36880 ok36880)
