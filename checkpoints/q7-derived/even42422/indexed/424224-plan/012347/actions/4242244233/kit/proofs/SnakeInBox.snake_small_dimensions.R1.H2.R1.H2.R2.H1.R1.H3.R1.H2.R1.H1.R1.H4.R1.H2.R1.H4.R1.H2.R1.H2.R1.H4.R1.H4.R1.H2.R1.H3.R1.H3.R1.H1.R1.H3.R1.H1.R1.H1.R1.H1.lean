import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s32241 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 218399) (lf 9023580830489668) (lf 3589)) (node (lf 10421728490834980) (lf 12079132) (lf 10421728490834980) (lf 10421728490834980)) (node (lf 104011) (lf 29966233608) (lf 104011) (lf 104011)) (node (lf 65919723) (lf 8386818906552334) (lf 65919723) (lf 65919723))) (node (node (lf 9293627408781830) (lf 211277) (lf 9293627408781830) (lf 9293627408781830)) (node (lf 15719494197) (lf 41439262) (lf 15719494197) (lf 15719494197)) (node (lf 54894285) (lf 15349988228134) (lf 54894285) (lf 54894285)) (node (lf 16271074901) (lf 8175028430464036) (lf 16271074901) (lf 16271074901))) (node (node (lf 40708755) (lf 219517) (lf 40708755) (lf 40708755)) (node (lf 5624718383880622104) (lf 34124390440) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 65385113) (lf 14527778299972) (lf 65385113) (lf 65385113)) (node (lf 34559356649) (lf 9020278269049894) (lf 34559356649) (lf 34559356649))) (node (node (lf 21247108234) (lf 65073219) (lf 21247108234) (lf 21247108234)) (node (lf 11267803901884472) (lf 32826) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 117349) (lf 9020136803563528) (lf 117349) (lf 117349)) (node (lf 9024756340341950) (lf 13081949796408) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 83595) (lf 214313) (lf 83595) (lf 83595)) (node (lf 121509) (lf 24174422044) (lf 121509) (lf 121509)) (node (lf 10891856397) (lf 14522126453772) (lf 10891856397) (lf 10891856397)) (node (lf 34019333837) (lf 6626089265810452) (lf 34019333837) (lf 34019333837))) (node (node (lf 40705675) (lf 221525) (lf 40705675) (lf 40705675)) (node (lf 25414683285) (lf 17475986551838) (lf 25414683285) (lf 25414683285)) (node (lf 6128983214411523092) (lf 16383600024618) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 33484564181) (lf 8386821859342372) (lf 33484564181) (lf 33484564181))) (node (node (lf 24333593235) (lf 24445217820) (lf 24333593235) (lf 24333593235)) (node (lf 16794286651) (lf 17069842143278) (lf 16794286651) (lf 16794286651)) (node (lf 128735) (lf 17624188387438) (lf 128735) (lf 128735)) (node (lf 32298555) (lf 12942094397482) (lf 32298555) (lf 32298555))) (node (node (lf 7824008685366414) (lf 17062862796824) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 28641168005) (lf 53516352) (lf 28641168005) (lf 28641168005)) (node (lf 62245541) (lf 9018488072980492) (lf 62245541) (lf 62245541)) (node (lf 34560669944) (lf 17618526308408) (lf 34560669944) (lf 34560669944)))) (node (node (node (lf 43324037) (lf 210231) (lf 43324037) (lf 43324037)) (node (lf 10633247847109646) (lf 27400372252) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 31863442061) (lf 14525079779342) (lf 31863442061) (lf 31863442061)) (node (lf 34288293583) (lf 6909076073117716) (lf 34288293583) (lf 34288293583))) (node (node (lf 53811851) (lf 202089) (lf 53811851) (lf 53811851)) (node (lf 25683650215) (lf 8883525435584542) (lf 25683650215) (lf 25683650215)) (node (lf 45591) (lf 28369779768) (lf 45591) (lf 45591)) (node (lf 8742593090398388) (lf 8601226628356132) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 14433815) (lf 17596462) (lf 14433815) (lf 14433815)) (node (lf 8740697631) (lf 17341499867188) (lf 8740697631) (lf 8740697631)) (node (lf 58043085) (lf 8385168833792008) (lf 58043085) (lf 58043085)) (node (lf 34560407285) (lf 9021515756511274) (lf 34560407285) (lf 34560407285))) (node (node (lf 10280715587439138) (lf 24467500056) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 52792967) (lf 27701320776) (lf 52792967) (lf 52792967)) (node (lf 62770855) (lf 7331287467587596) (lf 62770855) (lf 62770855)) (node (lf 200969) (lf 8386962519522364) (lf 200969) (lf 200969)))) (node (node (node (lf 43848327) (lf 211265) (lf 43848327) (lf 43848327)) (node (lf 8527149196461202) (lf 54041628) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32132931215) (lf 14522669618212) (lf 32132931215) (lf 32132931215)) (node (lf 17343763025) (lf 6626091413294116) (lf 17343763025) (lf 17343763025))) (node (node (lf 37558921) (lf 199029) (lf 37558921) (lf 37558921)) (node (lf 8739122713) (lf 27400372264) (lf 8739122713) (lf 8739122713)) (node (lf 114327) (lf 15352409923644) (lf 114327) (lf 114327)) (node (lf 64868023) (lf 14315952304166) (lf 64868023) (lf 64868023))) (node (node (lf 14955017) (lf 83520) (lf 14955017) (lf 14955017)) (node (lf 17062194719) (lf 17066889347126) (lf 17062194719) (lf 17062194719)) (node (lf 118501) (lf 8597237140579336) (lf 118501) (lf 118501)) (node (lf 9024618093459644) (lf 8386823738390578) (lf 9024618093459644) (lf 9024618093459644))) (node (node (lf 24471487622) (lf 13764325838872) (lf 24471487622) (lf 24471487622)) (node (lf 31327621831) (lf 34146942036) (lf 31327621831) (lf 31327621831)) (node (lf 6489413298765205544) (lf 6625951021549582) (lf 6489413298765205544) (lf 6489413298765205544)) (node (lf 218387) (lf 8601229849581628) (lf 218387) (lf 218387))))) (node (node (node (node (lf 9739) (lf 199973) (lf 9023445002147920) (lf 9739)) (node (lf 14376787499) (lf 27400359964) (lf 14376787499) (lf 14376787499)) (node (lf 54368971) (lf 15349980363784) (lf 54368971) (lf 54368971)) (node (lf 62772939) (lf 9023161265868814) (lf 62772939) (lf 62772939))) (node (node (lf 27017941639) (lf 218445) (lf 27017941639) (lf 27017941639)) (node (lf 8201194005) (lf 21223201822) (lf 8201194005) (lf 8201194005)) (node (lf 108115) (lf 16246160021542) (lf 108115) (lf 108115)) (node (lf 16808995413) (lf 9019453366887460) (lf 16808995413) (lf 16808995413))) (node (node (lf 7400970914441363) (lf 213375) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16524801587) (lf 14043220831278) (lf 16524801587) (lf 16524801587)) (node (lf 48715) (lf 17620557430852) (lf 48715) (lf 48715)) (node (lf 34559349465) (lf 9021515219640358) (lf 34559349465) (lf 34559349465))) (node (node (lf 16005653) (lf 66668158) (lf 16005653) (lf 16005653)) (node (lf 102083) (lf 17344721098810) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 8317823746088968) (lf 27576869) (lf 27576869)) (node (lf 131713) (lf 16243057784888) (lf 131713) (lf 131713)))) (node (node (node (lf 6836920372497540) (lf 199979) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 62212749) (lf 24442858524) (lf 62212749) (lf 62212749)) (node (lf 14654151181) (lf 14525079255052) (lf 14654151181) (lf 14654151181)) (node (lf 66444005) (lf 6697282644239380) (lf 66444005) (lf 66444005))) (node (node (lf 53302923) (lf 218455) (lf 53302923) (lf 53302923)) (node (lf 16792832795812) (lf 17063668121630) (lf 16792832795812) (lf 16792832795812)) (node (lf 32940337813) (lf 28366630962) (lf 32940337813) (lf 32940337813)) (node (lf 34022484709) (lf 8386959298296868) (lf 34022484709) (lf 34022484709))) (node (node (lf 28628560517) (lf 83484) (lf 28628560517) (lf 28628560517)) (node (lf 8740170269) (lf 65073198) (lf 8740170269) (lf 8740170269)) (node (lf 108187) (lf 9776433994760) (lf 108187) (lf 108187)) (node (lf 66975475) (lf 16790399774762) (lf 66975475) (lf 66975475))) (node (node (lf 17054233) (lf 20416319512) (lf 17054233) (lf 17054233)) (node (lf 7473132551373956) (lf 17482429013056) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 118375) (lf 9018625511934988) (lf 118375) (lf 118375)) (node (lf 67501304) (lf 17620136927288) (lf 67501304) (lf 67501304)))) (node (node (node (lf 51714693) (lf 219447) (lf 51714693) (lf 51714693)) (node (lf 15449483827) (lf 29392924) (lf 15449483827) (lf 15449483827)) (node (lf 8318658068976780) (lf 14522665423892) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32139496654) (lf 9020138414176276) (lf 32139496654) (lf 32139496654))) (node (node (lf 105101) (lf 200045) (lf 105101) (lf 105101)) (node (lf 33201942183) (lf 29383720) (lf 33201942183) (lf 33201942183)) (node (lf 60951) (lf 26331613240) (lf 60951) (lf 60951)) (node (lf 33354359) (lf 6626366559638566) (lf 33354359) (lf 33354359))) (node (node (lf 40185479) (lf 99886) (lf 40185479) (lf 40185479)) (node (lf 17062723127) (lf 47243316) (lf 17062723127) (lf 17062723127)) (node (lf 65119) (lf 6626087655197704) (lf 65119) (lf 65119)) (node (lf 34023008957) (lf 9023989657692202) (lf 34023008957) (lf 34023008957))) (node (node (lf 47532677) (lf 14588952212504) (lf 47532677) (lf 47532677)) (node (lf 102985) (lf 27702369356) (lf 102985) (lf 102985)) (node (lf 119401) (lf 9020137340434444) (lf 119401) (lf 119401)) (node (lf 208137) (lf 8317006091683900) (lf 208137) (lf 208137)))) (node (node (node (lf 43855495) (lf 220481) (lf 43855495) (lf 43855495)) (node (lf 8202250803) (lf 28483561500) (lf 8202250803) (lf 8202250803)) (node (lf 32132402831) (lf 29973573668) (lf 32132402831) (lf 32132402831)) (node (lf 12956660217206864) (lf 8385310030842916) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 54861449) (lf 213369) (lf 54861449) (lf 54861449)) (node (lf 16255315481) (lf 33317486632) (lf 16255315481) (lf 16255315481)) (node (lf 8670640303869078) (lf 16383604743228) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 17345866297) (lf 16789862903846) (lf 17345866297) (lf 17345866297))) (node (node (lf 20574709896) (lf 52512328) (lf 20574709896) (lf 20574709896)) (node (lf 66682550) (lf 27428165686) (lf 66682550) (lf 66682550)) (node (lf 117411) (lf 14311925772296) (lf 117411) (lf 117411)) (node (lf 6886012574026480702) (lf 8598067411450930) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 15829951136902) (lf 39903256) (lf 15829951136902) (lf 15829951136902)) (node (lf 28104297097) (lf 33887942776) (lf 28104297097) (lf 28104297097)) (node (lf 17073763371208) (lf 9018900658279438) (lf 17073763371208) (lf 17073763371208)) (node (lf 205077) (lf 8177093504442430) (lf 205077) (lf 205077))))) (node (node (node (node (lf 75397) (lf 208165) (lf 8601373194116200) (lf 75397)) (node (lf 61691531) (lf 33855393820) (lf 61691531) (lf 61691531)) (node (lf 54367883) (lf 15972884860936) (lf 54367883) (lf 54367883)) (node (lf 8812479994762410) (lf 11289873106964) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 52769417) (lf 216399) (lf 52769417) (lf 52769417)) (node (lf 5550549658663143444) (lf 12528166399006) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 108227) (lf 28364533802) (lf 108227) (lf 108227)) (node (lf 16271059509) (lf 15964957601828) (lf 16271059509) (lf 16271059509))) (node (node (lf 11416121877) (lf 221567) (lf 11416121877) (lf 11416121877)) (node (lf 16524273195) (lf 34124362798) (lf 16524273195) (lf 16524273195)) (node (lf 6237280849675981850) (lf 17620560576592) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17144231350488) (lf 9023164487094310) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 81439) (lf 12389920552984) (lf 81439) (lf 81439)) (node (lf 13578310213) (lf 65073210) (lf 13578310213) (lf 13578310213)) (node (lf 30722597) (lf 9023160460562440) (lf 30722597) (lf 30722597)) (node (lf 17347441265) (lf 13494536666168) (lf 17347441265) (lf 17347441265)))) (node (node (node (lf 18092549) (lf 210223) (lf 18092549) (lf 18092549)) (node (lf 14910510631) (lf 47737884) (lf 14910510631) (lf 14910510631)) (node (lf 5984586550283110412) (lf 14527763619852) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 122479) (lf 13076581085204) (lf 122479) (lf 122479))) (node (node (lf 10342373893) (lf 218459) (lf 10342373893) (lf 10342373893)) (node (lf 93751) (lf 27690310686) (lf 93751) (lf 93751)) (node (lf 8600134121530564) (lf 15349991373874) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484556981) (lf 9020690317477924) (lf 33484556981) (lf 33484556981))) (node (node (lf 14588969297028) (lf 41436702) (lf 14588969297028) (lf 14588969297028)) (node (lf 11126791401141300) (lf 12531119189044) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 8811378329097370) (lf 7328538151626760) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17346914925) (lf 8175716430542890) (lf 17346914925) (lf 17346914925))) (node (node (lf 22051) (lf 14039194295320) (lf 22051) (lf 22051)) (node (lf 101959) (lf 57408) (lf 101959) (lf 101959)) (node (lf 31247911) (lf 12938067865612) (lf 31247911) (lf 31247911)) (node (lf 201987) (lf 16799258171448) (lf 201987) (lf 201987)))) (node (node (node (lf 6907426824589445) (lf 212283) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 5516420955310679586) (lf 14045636759580) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 10892383759) (lf 15349983509524) (lf 10892383759) (lf 10892383759)) (node (lf 17343766125) (lf 8599300335509524) (lf 17343766125) (lf 17343766125))) (node (node (lf 10615537167) (lf 205711) (lf 10615537167) (lf 10615537167)) (node (lf 16929599868054) (lf 17066620905512) (lf 16929599868054) (lf 16929599868054)) (node (lf 111303) (lf 32804497464) (lf 111303) (lf 111303)) (node (lf 65400563) (lf 12254361707558) (lf 65400563) (lf 65400563))) (node (node (lf 41758343) (lf 51211318) (lf 41758343) (lf 41758343)) (node (lf 8471211567) (lf 24444433462) (lf 8471211567) (lf 8471211567)) (node (lf 114335) (lf 8385306272746504) (lf 114335) (lf 114335)) (node (lf 34560391869) (lf 14317562916914) (lf 34560391869) (lf 34560391869))) (node (node (lf 7394316839) (lf 14039194304536) (lf 7394316839) (lf 7394316839)) (node (lf 14114132489) (lf 33876408396) (lf 14114132489) (lf 14114132489)) (node (lf 15194180169) (lf 9021511729979404) (lf 15194180169) (lf 15194180169)) (node (lf 204045) (lf 8388199470112828) (lf 204045) (lf 204045)))) (node (node (node (lf 5509485063) (lf 206149) (lf 5509485063) (lf 5509485063)) (node (lf 8201201189) (lf 65073180) (lf 8201201189) (lf 8201201189)) (node (lf 8389164252630158) (lf 15971281588260) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 30729779) (lf 6626366291203108) (lf 30729779) (lf 30729779))) (node (node (lf 107149) (lf 219513) (lf 107149) (lf 107149)) (node (lf 7664325145) (lf 53516328) (lf 7664325145) (lf 7664325145)) (node (lf 31765065) (lf 17622165946428) (lf 31765065) (lf 31765065)) (node (lf 6777925770117435480) (lf 7331290957248550) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 29031214216) (lf 55658068) (lf 29031214216) (lf 29031214216)) (node (lf 34141465758) (lf 33333768246) (lf 34141465758) (lf 34141465758)) (node (lf 118435) (lf 16785836371976) (lf 118435) (lf 118435)) (node (lf 34560931519) (lf 8599304362041394) (lf 34560931519) (lf 34560931519))) (node (node (lf 7661178377) (lf 21218475036) (lf 7661178377) (lf 7661178377)) (node (lf 31329723081) (lf 14518635730952) (lf 31329723081) (lf 31329723081)) (node (lf 33347194056) (lf 12938336301070) (lf 33347194056) (lf 33347194056)) (node (lf 220441) (lf 8177094309748804) (lf 220441) (lf 220441))))) (node (node (node (node (lf 75399) (lf 204071) (lf 9023586199198828) (lf 75399)) (node (lf 87693) (lf 27669322780) (lf 87693) (lf 87693)) (node (lf 14649955909) (lf 17620541702152) (lf 14649955909) (lf 14649955909)) (node (lf 16806894157) (lf 8174064210298900) (lf 16806894157) (lf 16806894157))) (node (node (lf 11278859) (lf 212309) (lf 11278859) (lf 11278859)) (node (lf 32932981427) (lf 21223207966) (lf 32932981427) (lf 32932981427)) (node (lf 15726848581) (lf 14526160865322) (lf 15726848581) (lf 15726848581)) (node (lf 6705727369736931380) (lf 17614231334948) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 11422415381) (lf 42807320) (lf 11422415381) (lf 11422415381)) (node (lf 5660817894048289818) (lf 29392942) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 128733) (lf 17623383081064) (lf 128733) (lf 128733)) (node (lf 33356411) (lf 12254898578474) (lf 33356411) (lf 33356411))) (node (node (lf 15277104901262) (lf 14039194286104) (lf 15277104901262) (lf 15277104901262)) (node (lf 28642218693) (lf 52465728) (lf 28642218693) (lf 28642218693)) (node (lf 61196997) (lf 9017388561344524) (lf 61196997) (lf 61196997)) (node (lf 17346916929) (lf 17617720998968) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 9710085) (lf 202035) (lf 9710085) (lf 9710085)) (node (lf 8468057615) (lf 28476208156) (lf 8468057615) (lf 8468057615)) (node (lf 31864494789) (lf 16385202773004) (lf 31864494789) (lf 31864494789)) (node (lf 17075330607) (lf 16237689073684) (lf 17075330607) (lf 17075330607))) (node (node (lf 18427027659274) (lf 197987) (lf 18427027659274) (lf 18427027659274)) (node (lf 5586648824694721558) (lf 41476126) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 8600133718083732) (lf 16797529598002) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34021419701) (lf 9021514951204900) (lf 34021419701) (lf 34021419701))) (node (node (lf 14592728181380) (lf 83496) (lf 14592728181380) (lf 14592728181380)) (node (lf 66157236) (lf 17066620908596) (lf 66157236) (lf 66157236)) (node (lf 24422941) (lf 6625950216243208) (lf 24422941) (lf 24422941)) (node (lf 6849983639570143292) (lf 9020278805920810) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 87715) (lf 24199063576) (lf 87715) (lf 87715)) (node (lf 20745735) (lf 34124390464) (lf 20745735) (lf 20745735)) (node (lf 61198023) (lf 16236615331852) (lf 61198023) (lf 61198023)) (node (lf 220075) (lf 6909218880781372) (lf 220075) (lf 220075)))) (node (node (node (lf 18616839) (lf 198973) (lf 18616839) (lf 18616839)) (node (lf 32662973107) (lf 17344184225820) (lf 32662973107) (lf 32662973107)) (node (lf 6020685853485730830) (lf 16246155302932) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17343766097) (lf 9023574388038676) (lf 17343766097) (lf 17343766097))) (node (node (lf 54337163) (lf 215409) (lf 54337163) (lf 54337163)) (node (lf 7664855593) (lf 17066889341992) (lf 7664855593) (lf 7664855593)) (node (lf 126675) (lf 14525360274492) (lf 126675) (lf 126675)) (node (lf 66973427) (lf 8597241167111206) (lf 66973427) (lf 66973427))) (node (node (lf 78361) (lf 99898) (lf 78361) (lf 78361)) (node (lf 17062196783) (lf 17479207777334) (lf 17062196783) (lf 17062196783)) (node (lf 54887) (lf 7330049980126216) (lf 54887) (lf 54887)) (node (lf 9024618900871356) (lf 16791473516594) (lf 9024618900871356) (lf 9024618900871356))) (node (node (lf 5298136284355380230) (lf 20430487576) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5912387943877871624) (lf 34145369166) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 16267907625) (lf 9023985631160332) (lf 16267907625) (lf 16267907625)) (node (lf 200975) (lf 8389848737566780) (lf 200975) (lf 200975)))) (node (node (node (lf 9291426234108932) (lf 214345) (lf 9291426234108932) (lf 9291426234108932)) (node (lf 15717393957) (lf 21218480158) (lf 15717393957) (lf 15717393957)) (node (lf 15187877453) (lf 16797525927972) (lf 15187877453) (lf 15187877453)) (node (lf 64874163) (lf 6626916047021092) (lf 64874163) (lf 64874163))) (node (node (lf 13381139) (lf 212349) (lf 13381139) (lf 13381139)) (node (lf 16257413673) (lf 57384) (lf 16257413673) (lf 16257413673)) (node (lf 65385173) (lf 16385215880254) (lf 65385173) (lf 65385173)) (node (lf 6777925770114281528) (lf 9020140830095398) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 15482395) (lf 57411) (lf 15482395) (lf 15482395)) (node (lf 17070649) (lf 26862452794) (lf 17070649) (lf 17070649)) (node (lf 124611) (lf 7331286930716680) (lf 124611) (lf 124611)) (node (lf 34291445439) (lf 9023166097707058) (lf 34291445439) (lf 34291445439))) (node (node (lf 14107824677) (lf 21223193628) (lf 14107824677) (lf 14107824677)) (node (lf 8177095005538440) (lf 15346490689544) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 28628523) (lf 6697969033705486) (lf 28628523) (lf 28628523)) (node (lf 210207) (lf 8600956045414468) (lf 210207) (lf 210207)))))) (node (node (node (node (node (lf 5637) (lf 203041) (lf 8319482677219408) (lf 5637)) (node (lf 10421728490834952) (lf 24441802780) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 20748875) (lf 14525078206472) (lf 20748875) (lf 20748875)) (node (lf 62248651) (lf 9020137608869902) (lf 62248651) (lf 62248651))) (node (node (lf 9293627408781828) (lf 212301) (lf 9293627408781828) (lf 9293627408781828)) (node (lf 7664323093) (lf 21235781662) (lf 7664323093) (lf 7664323093)) (node (lf 54894281) (lf 14526159816742) (lf 54894281) (lf 54894281)) (node (lf 16807945813) (lf 8315765919867940) (lf 16807945813) (lf 16807945813))) (node (node (lf 47000211) (lf 221565) (lf 47000211) (lf 47000211)) (node (lf 8471737907) (lf 47212590) (lf 8471737907) (lf 8471737907)) (node (lf 17071611154584) (lf 15971289976900) (lf 17071611154584) (lf 17071611154584)) (node (lf 34559355625) (lf 9020690585913382) (lf 34559355625) (lf 34559355625))) (node (node (lf 16005659) (lf 65111672) (lf 16005659) (lf 16005659)) (node (lf 35395) (lf 33855406138) (lf 35395) (lf 35395)) (node (lf 28627557) (lf 8175849306094600) (lf 28627557) (lf 28627557)) (node (lf 9024756338244798) (lf 13494268229688) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 99979) (lf 216361) (lf 99979) (lf 99979)) (node (lf 96909) (lf 24175994908) (lf 96909) (lf 96909)) (node (lf 14651005453) (lf 14522663326732) (lf 14651005453) (lf 14651005453)) (node (lf 66444011) (lf 11702189970452) (lf 66444011) (lf 66444011))) (node (node (lf 44899979) (lf 210263) (lf 44899979) (lf 44899979)) (node (lf 32932981397) (lf 14177439088670) (lf 32932981397) (lf 32932981397)) (node (lf 6128983214008076308) (lf 16385210637354) (lf 6128983214008076308) (lf 6128983214008076308)) (node (lf 33484564149) (lf 8597928093448228) (lf 33484564149) (lf 33484564149))) (node (node (lf 28628560531) (lf 42759196) (lf 28628560531) (lf 28628560531)) (node (lf 8202775069) (lf 54041646) (lf 8202775069) (lf 8202775069)) (node (lf 114331) (lf 9638995040264) (lf 114331) (lf 114331)) (node (lf 66976507) (lf 15965762908202) (lf 66976507) (lf 66976507))) (node (node (lf 8141337) (lf 21246262296) (lf 8141337) (lf 8141337)) (node (lf 30791801541) (lf 27409815616) (lf 30791801541) (lf 30791801541)) (node (lf 64342725) (lf 11426238319628) (lf 64342725) (lf 64342725)) (node (lf 34560669944) (lf 15970863194168) (lf 34560669944) (lf 34560669944)))) (node (node (node (lf 51712645) (lf 213303) (lf 51712645) (lf 51712645)) (node (lf 10633247847107598) (lf 27669331996) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 8318658068976836) (lf 17622153887758) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288291535) (lf 8175713477752852) (lf 34288291535) (lf 34288291535))) (node (node (lf 53811851) (lf 207209) (lf 53811851) (lf 53811851)) (node (lf 25683650199) (lf 16800808) (lf 25683650199) (lf 25683650199)) (node (lf 42567) (lf 29980392504) (lf 42567) (lf 42567)) (node (lf 8883330578753716) (lf 9023439096567844) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 14429703) (lf 27431573550) (lf 14429703) (lf 14429703)) (node (lf 17062723131) (lf 27427641396) (lf 17062723131) (lf 17062723131)) (node (lf 66435797) (lf 9018487536109576) (lf 66435797) (lf 66435797)) (node (lf 34560407277) (lf 9023165023965226) (lf 34560407277) (lf 34560407277))) (node (node (lf 10280713976038404) (lf 8738251655375896) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 60661447) (lf 28506630216) (lf 60661447) (lf 60661447)) (node (lf 64868007) (lf 8175712404011020) (lf 64868007) (lf 64868007)) (node (lf 201993) (lf 9020281221839932) (lf 201993) (lf 201993)))) (node (node (node (lf 52236935) (lf 213313) (lf 52236935) (lf 52236935)) (node (lf 16654319568018) (lf 27678252060) (lf 16654319568018) (lf 16654319568018)) (node (lf 32132404935) (lf 14523743364132) (lf 32132404935) (lf 32132404935)) (node (lf 6633810031209926736) (lf 6696460157996068) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 73357) (lf 205173) (lf 73357) (lf 73357)) (node (lf 16257413687) (lf 27669332008) (lf 16257413687) (lf 16257413687)) (node (lf 126663) (lf 15971287879740) (lf 126663) (lf 126663)) (node (lf 127609) (lf 15965226037286) (lf 127609) (lf 127609))) (node (node (lf 5047131659050690568) (lf 34368) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 17062190623) (lf 17479207780406) (lf 17062190623) (lf 17062190623)) (node (lf 120549) (lf 12937530994696) (lf 120549) (lf 120549)) (node (lf 130687) (lf 8597929972496434) (lf 130687) (lf 130687))) (node (node (lf 30917873314) (lf 27420301336) (lf 30917873314) (lf 30917873314)) (node (lf 31325523593) (lf 65073264) (lf 31325523593) (lf 31325523593)) (node (lf 6489413298764681256) (lf 9018488341415950) (lf 6489413298764681256) (lf 6489413298764681256)) (node (lf 220435) (lf 9023442317793340) (lf 220435) (lf 220435))))) (node (node (node (node (lf 4650039322884967428) (lf 202021) (lf 9023582441102416) (lf 4650039322884967428)) (node (lf 10492234943714850) (lf 20508) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 61709003) (lf 14526151952392) (lf 61709003) (lf 61709003)) (node (lf 62772907) (lf 9023436143777806) (lf 62772907) (lf 62772907))) (node (node (lf 40178309) (lf 210255) (lf 40178309) (lf 40178309)) (node (lf 15719492133) (lf 41442334) (lf 15719492133) (lf 15719492133)) (node (lf 43603) (lf 16383598976038) (lf 43603) (lf 43603)) (node (lf 16808995381) (lf 12941289091108) (lf 16808995381) (lf 16808995381))) (node (node (lf 76309) (lf 215423) (lf 76309) (lf 76309)) (node (lf 8202769947) (lf 47737902) (lf 8202769947) (lf 8202769947)) (node (lf 42571) (lf 15971293122640) (lf 42571) (lf 42571)) (node (lf 9024343486091480) (lf 8319477040074790) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 16005645) (lf 66684542) (lf 16005645) (lf 16005645)) (node (lf 104131) (lf 55617594) (lf 104131) (lf 104131)) (node (lf 30726757) (lf 8599298724896776) (lf 30726757) (lf 30726757)) (node (lf 17347443321) (lf 16380497262648) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 68101) (lf 203051) (lf 68101) (lf 68101)) (node (lf 16243074091148) (lf 24444431388) (lf 16243074091148) (lf 16243074091148)) (node (lf 5984586550283113540) (lf 14525347691532) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 62245581) (lf 8597238751192084) (lf 62245581) (lf 62245581))) (node (node (lf 7118946179815563) (lf 210267) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16792832795796) (lf 17475986554910) (lf 16792832795796) (lf 16792832795796)) (node (lf 32941386437) (lf 29977243698) (lf 32941386437) (lf 32941386437)) (node (lf 34022484693) (lf 8598065532402724) (lf 34022484693) (lf 34022484693))) (node (node (lf 28635902613) (lf 34332) (lf 28635902613) (lf 28635902613)) (node (lf 16794286645) (lf 66123822) (lf 16794286645) (lf 16794286645)) (node (lf 128715) (lf 6624438387743752) (lf 128715) (lf 128715)) (node (lf 66975467) (lf 17615036641322) (lf 66975467) (lf 66975467))) (node (node (lf 38662584344) (lf 20417892376) (lf 38662584344) (lf 38662584344)) (node (lf 8036082504795268) (lf 55617600) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 29151847) (lf 12250872046604) (lf 29151847) (lf 29151847)) (node (lf 67500280) (lf 16248963387448) (lf 67500280) (lf 67500280)))) (node (node (node (lf 43330181) (lf 220471) (lf 43330181) (lf 43330181)) (node (lf 7933290003) (lf 33317486620) (lf 7933290003) (lf 7933290003)) (node (lf 8318657665534092) (lf 14523739169812) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34154075342) (lf 8317000722974740) (lf 34154075342) (lf 34154075342))) (node (node (lf 73231) (lf 203117) (lf 73231) (lf 73231)) (node (lf 13081309170838) (lf 34124356648) (lf 13081309170838) (lf 13081309170838)) (node (lf 6165082517612825622) (lf 31193878584) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780407) (lf 6696735304340518) (lf 31780407) (lf 31780407))) (node (node (lf 48050839) (lf 51210292) (lf 48050839) (lf 48050839)) (node (lf 8740691487) (lf 33333243956) (lf 8740691487) (lf 8740691487)) (node (lf 48671) (lf 6696456399899656) (lf 48671) (lf 48671)) (node (lf 34560404205) (lf 12943168139314) (lf 34560404205) (lf 34560404205))) (node (node (lf 60123813) (lf 39875608) (lf 60123813) (lf 60123813)) (node (lf 14114132549) (lf 28507678796) (lf 14114132549) (lf 14114132549)) (node (lf 15194181161) (lf 8176262159829004) (lf 15194181161) (lf 15194181161)) (node (lf 198925) (lf 9020693538703420) (lf 198925) (lf 198925)))) (node (node (node (lf 52252295) (lf 222127) (lf 52252295) (lf 52252295)) (node (lf 7664330277) (lf 17070915889180) (lf 7664330277) (lf 7664330277)) (node (lf 8389164252632262) (lf 14525353983012) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12956660217204816) (lf 9018628733160484) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 107151) (lf 214393) (lf 107151) (lf 107151)) (node (lf 8739121705) (lf 33855406120) (lf 8739121705) (lf 8739121705)) (node (lf 23374409) (lf 16385215355964) (lf 23374409) (lf 23374409)) (node (lf 16271069753) (lf 17614499770406) (lf 16271069753) (lf 16271069753))) (node (node (lf 14863981684872) (lf 52528712) (lf 14863981684872) (lf 14863981684872)) (node (lf 34141465758) (lf 8880504999811126) (lf 34141465758) (lf 34141465758)) (node (lf 120551) (lf 15961199505416) (lf 120551) (lf 120551)) (node (lf 6886012573489609790) (lf 9020279879662642) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 7661178405) (lf 33325903896) (lf 7661178405) (lf 7661178405)) (node (lf 31329718981) (lf 34156379256) (lf 31329718981) (lf 31329718981)) (node (lf 33347194084) (lf 12251140482062) (lf 33347194084) (lf 33347194084)) (node (lf 213273) (lf 9021518440865854) (lf 213273) (lf 213273))))) (node (node (node (node (lf 83589) (lf 197927) (lf 9023585662327912) (lf 83589)) (node (lf 31451858058) (lf 24441805852) (lf 31451858058) (lf 31451858058)) (node (lf 61707915) (lf 16246152157192) (lf 61707915) (lf 61707915)) (node (lf 121453) (lf 6625951826855956) (lf 121453) (lf 121453))) (node (node (lf 13764332424324) (lf 218447) (lf 13764332424324) (lf 13764332424324)) (node (lf 5552520258781471764) (lf 12528167971870) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 124627) (lf 14525087119402) (lf 124627) (lf 124627)) (node (lf 16807938645) (lf 16239836557348) (lf 16807938645) (lf 16807938645))) (node (node (lf 11422413333) (lf 20418672664) (lf 11422413333) (lf 11422413333)) (node (lf 5658706694147429402) (lf 27400372270) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 114397) (lf 16248990390376) (lf 114397) (lf 114397)) (node (lf 17625670865112) (lf 9023439365003302) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 16530959) (lf 12527360030744) (lf 16530959) (lf 16530959)) (node (lf 11427678725) (lf 66123834) (lf 11427678725) (lf 11427678725)) (node (lf 26511909) (lf 9023572777425928) (lf 26511909) (lf 26511909)) (node (lf 17347441217) (lf 15968447265848) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 5511685) (lf 216367) (lf 5511685) (lf 5511685)) (node (lf 8468059663) (lf 17066889341980) (lf 8468059663) (lf 8468059663)) (node (lf 28105348805) (lf 15971275296780) (lf 28105348805) (lf 28105348805)) (node (lf 15195756111) (lf 13488899518484) (lf 15195756111) (lf 15195756111))) (node (node (lf 18420581274628) (lf 221531) (lf 18420581274628) (lf 18420581274628)) (node (lf 7664854567) (lf 28495620126) (lf 7664854567) (lf 7664854567)) (node (lf 7755433910044820) (lf 14526162962482) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484548789) (lf 8177090014781476) (lf 33484548789) (lf 33484548789))) (node (node (lf 14592728181394) (lf 42810398) (lf 14592728181394) (lf 14592728181394)) (node (lf 11126790997698588) (lf 24474840116) (lf 11126790997698588) (lf 11126790997698588)) (node (lf 113245) (lf 5851894024521736) (lf 113245) (lf 113245)) (node (lf 17346910781) (lf 8316453919946794) (lf 17346910781) (lf 17346910781))) (node (node (lf 26147) (lf 39869464) (lf 26147) (lf 26147)) (node (lf 20746823) (lf 65073216) (lf 20746823) (lf 20746823)) (node (lf 27037223) (lf 13487825776652) (lf 27037223) (lf 27037223)) (node (lf 203659) (lf 17623895038008) (lf 203659) (lf 203659)))) (node (node (node (lf 69127) (lf 215355) (lf 69127) (lf 69127)) (node (lf 5516420680164066322) (lf 14595394670620) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 14919441935) (lf 14526155098132) (lf 14919441935) (lf 14919441935)) (node (lf 15195757137) (lf 8389843368857620) (lf 15195757137) (lf 15195757137))) (node (node (lf 9505144613639174) (lf 209263) (lf 9505144613639174) (lf 9505144613639174)) (node (lf 16930540702870) (lf 24442858536) (lf 16930540702870) (lf 16930540702870)) (node (lf 126681) (lf 32807643192) (lf 126681) (lf 126681)) (node (lf 66974455) (lf 6626916315456550) (lf 66974455) (lf 66974455))) (node (node (lf 48053911) (lf 42762298) (lf 48053911) (lf 48053911)) (node (lf 8471211551) (lf 14043220833334) (lf 8471211551) (lf 8471211551)) (node (lf 52837) (lf 9018624975064072) (lf 52837) (lf 52837)) (node (lf 34021431997) (lf 15966836650034) (lf 34021431997) (lf 34021431997))) (node (node (lf 13838864935) (lf 14176633782296) (lf 13838864935) (lf 13838864935)) (node (lf 5912387943877872708) (lf 28508203086) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 16270021193) (lf 9023160997433356) (lf 16270021193) (lf 16270021193)) (node (lf 206093) (lf 8599305704218684) (lf 206093) (lf 206093)))) (node (node (node (lf 9808646663) (lf 209221) (lf 9808646663) (lf 9808646663)) (node (lf 8201201173) (lf 66123804) (lf 8201201173) (lf 8201201173)) (node (lf 8389164117101710) (lf 15972892200996) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 64875251) (lf 8596691142857764) (lf 64875251) (lf 64875251))) (node (node (lf 107145) (lf 199555) (lf 107145) (lf 107145)) (node (lf 16255314473) (lf 27678252072) (lf 16255314473) (lf 16255314473)) (node (lf 23368217) (lf 14526166108222) (lf 23368217) (lf 23368217)) (node (lf 6777925770117435448) (lf 8175715893671974) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 29031213192) (lf 55674452) (lf 29031213192) (lf 29031213192)) (node (lf 8740698681) (lf 33870641206) (lf 8740698681) (lf 8740698681)) (node (lf 124651) (lf 17610473238536) (lf 124651) (lf 124651)) (node (lf 34560929519) (lf 8319478650687538) (lf 34560929519) (lf 34560929519))) (node (node (lf 14107824679) (lf 12390725860380) (lf 14107824679) (lf 14107824679)) (node (lf 31327621769) (lf 15343269451784) (lf 31327621769) (lf 31327621769)) (node (lf 33347193032) (lf 13488094212110) (lf 33347193032) (lf 33347193032)) (node (lf 211229) (lf 8388200543854660) (lf 211229) (lf 211229))))) (node (node (node (node (lf 83591) (lf 207143) (lf 9023998516062316) (lf 83591)) (node (lf 121515) (lf 23580) (lf 121515) (lf 121515)) (node (lf 10354461197) (lf 17622152314888) (lf 10354461197) (lf 10354461197)) (node (lf 12815647716463716) (lf 8596276678510612) (lf 12815647716463716) (lf 12815647716463716))) (node (node (lf 11279883) (lf 214357) (lf 11279883) (lf 11279883)) (node (lf 24340417173) (lf 14589757518878) (lf 24340417173) (lf 24340417173)) (node (lf 15725791765) (lf 14527771484202) (lf 15725791765) (lf 15725791765)) (node (lf 6705586425683814452) (lf 7331290688813092) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 4973805503337735172) (lf 39880216) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 96829) (lf 34124365870) (lf 96829) (lf 96829)) (node (lf 113307) (lf 16799283079276) (lf 113307) (lf 113307)) (node (lf 32831035) (lf 6626916852327466) (lf 32831035) (lf 32831035))) (node (node (lf 15281266963606) (lf 14176633763864) (lf 15281266963606) (lf 15281266963606)) (node (lf 30789702341) (lf 26872942656) (lf 30789702341) (lf 30789702341)) (node (lf 61196965) (lf 6274107029604364) (lf 61196965) (lf 61196965)) (node (lf 17346912833) (lf 14319978842168) (lf 17346912833) (lf 17346912833)))) (node (node (node (lf 18098693) (lf 211253) (lf 18098693) (lf 18098693)) (node (lf 14910508559) (lf 29724) (lf 14910508559) (lf 14910508559)) (node (lf 28105345677) (lf 16795909023756) (lf 28105345677) (lf 28105345677)) (node (lf 15195741743) (lf 16375128551444) (lf 15195741743) (lf 15195741743))) (node (node (lf 9434638161548292) (lf 202083) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 5588619561984091174) (lf 33327476766) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 45651) (lf 17622163324978) (lf 45651) (lf 45651)) (node (lf 8883537143515348) (lf 8389845516341284) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 77335) (lf 99880) (lf 77335) (lf 77335)) (node (lf 97855) (lf 14592710311988) (lf 97855) (lf 97855)) (node (lf 32815693) (lf 6696318960945160) (lf 32815693) (lf 32815693)) (node (lf 6849983639570135100) (lf 9020691122784298) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 91811) (lf 8738114216421400) (lf 91811) (lf 91811)) (node (lf 5876288089845695494) (lf 17350626701376) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 61197991) (lf 16786373242892) (lf 61197991) (lf 61197991)) (node (lf 222127) (lf 7331431348993084) (lf 222127) (lf 222127)))) (node (node (node (lf 10231303) (lf 203069) (lf 10231303) (lf 10231303)) (node (lf 32662447763) (lf 53516316) (lf 32662447763) (lf 32662447763)) (node (lf 6020685853350202382) (lf 16383594257428) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17343765097) (lf 9023986704902164) (lf 17343765097) (lf 17343765097))) (node (node (lf 41754247) (lf 216433) (lf 41754247) (lf 41754247)) (node (lf 7664855577) (lf 16806952) (lf 7664855577) (lf 7664855577)) (node (lf 108183) (lf 15349993995324) (lf 108183) (lf 108183)) (node (lf 64874167) (lf 12941557526566) (lf 64874167) (lf 64874167))) (node (node (lf 6564361) (lf 33865660474) (lf 6564361) (lf 6564361)) (node (lf 17062196767) (lf 14043220836406) (lf 17062196767) (lf 17062196767)) (node (lf 58983) (lf 12250335175688) (lf 58983) (lf 58983)) (node (lf 9024618900863164) (lf 17616110383154) (lf 9024618900863164) (lf 9024618900863164))) (node (node (lf 5299825684777029154) (lf 17062862815256) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 28104298181) (lf 55631956) (lf 28104298181) (lf 28104298181)) (node (lf 6489413298765219880) (lf 10189556164622) (lf 6489413298765219880) (lf 6489413298765219880)) (node (lf 206095) (lf 8600954971672636) (lf 206095) (lf 206095)))) (node (node (node (lf 9293625257364484) (lf 216393) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 15717393941) (lf 12528165343262) (lf 15717393941) (lf 15717393941)) (node (lf 15187877449) (lf 17622159654948) (lf 15187877449) (lf 15187877449)) (node (lf 65922739) (lf 6697284791723044) (lf 65922739) (lf 65922739))) (node (node (lf 13383187) (lf 213919) (lf 13383187) (lf 13383187)) (node (lf 16257413657) (lf 65073192) (lf 16257413657) (lf 16257413657)) (node (lf 56994457) (lf 16797532743742) (lf 56994457) (lf 56994457)) (node (lf 6777925769845846072) (lf 8175853332626470) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 15480339) (lf 99952) (lf 15480339) (lf 15480339)) (node (lf 17331157561) (lf 27400372282) (lf 17331157561) (lf 17331157561)) (node (lf 124579) (lf 8175711867140104) (lf 124579) (lf 124579)) (node (lf 34291441343) (lf 8601228507404338) (lf 34291441343) (lf 34291441343))) (node (node (lf 14103628297) (lf 14177439071260) (lf 14103628297) (lf 14103628297)) (node (lf 8177644761352328) (lf 14522125405192) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29152811) (lf 7331287736023054) (lf 29152811) (lf 29152811)) (node (lf 213279) (lf 9023168513626180) (lf 213279) (lf 213279)))))) (node (node (node (node (node (lf 9733) (lf 205089) (lf 8389851421921360) (lf 9733)) (node (lf 87595) (lf 15224860) (lf 87595) (lf 87595)) (node (lf 28088907) (lf 15349711927304) (lf 28088907) (lf 28088907)) (node (lf 62248619) (lf 9020687364687886) (lf 62248619) (lf 62248619))) (node (node (lf 40178311) (lf 215373) (lf 40178311) (lf 40178311)) (node (lf 15718443557) (lf 12528165346334) (lf 15718443557) (lf 15718443557)) (node (lf 54893257) (lf 14527770435622) (lf 54893257) (lf 54893257)) (node (lf 15733664309) (lf 8386134664569892) (lf 15733664309) (lf 15733664309))) (node (node (lf 47001235) (lf 210303) (lf 47001235) (lf 47001235)) (node (lf 8471737899) (lf 24442858542) (lf 8471737899) (lf 8471737899)) (node (lf 47691) (lf 16246167885892) (lf 47691) (lf 47691)) (node (lf 34559355609) (lf 8177090283216934) (lf 34559355609) (lf 34559355609))) (node (node (lf 8194897421) (lf 66143868) (lf 8194897421) (lf 8194897421)) (node (lf 38467) (lf 34124365882) (lf 38467) (lf 38467)) (node (lf 30724709) (lf 7331836686534664) (lf 30724709) (lf 30724709)) (node (lf 9024755801373886) (lf 14318905096248) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 83603) (lf 219433) (lf 83603) (lf 83603)) (node (lf 121533) (lf 47212572) (lf 121533) (lf 121533)) (node (lf 12502469133) (lf 14523737072652) (lf 12502469133) (lf 12502469133)) (node (lf 62248653) (lf 12251945788436) (lf 62248653) (lf 62248653))) (node (node (lf 53288587) (lf 213335) (lf 53288587) (lf 53288587)) (node (lf 32930876053) (lf 14589757521950) (lf 32930876053) (lf 32930876053)) (node (lf 32940337861) (lf 16795916888106) (lf 32940337861) (lf 32940337861)) (node (lf 34021435093) (lf 9020140561659940) (lf 34021435093) (lf 34021435093))) (node (node (lf 28635900563) (lf 42762268) (lf 28635900563) (lf 28635900563)) (node (lf 16793237045) (lf 55617582) (lf 16793237045) (lf 16793237045)) (node (lf 108235) (lf 6624300948789256) (lf 108235) (lf 108235)) (node (lf 66451187) (lf 16240641863722) (lf 66451187) (lf 66451187))) (node (node (lf 17055261) (lf 12389920559128) (lf 17055261) (lf 17055261)) (node (lf 28642216581) (lf 17344721098816) (lf 28642216581) (lf 28642216581)) (node (lf 64342693) (lf 6626088192068620) (lf 64342693) (lf 64342693)) (node (lf 34560669944) (lf 16245742149688) (lf 34560669944) (lf 34560669944)))) (node (node (node (lf 39131781) (lf 214327) (lf 39131781) (lf 39131781)) (node (lf 91699) (lf 28476211228) (lf 91699) (lf 91699)) (node (lf 7754883078391948) (lf 14521860114452) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 17486886587598) (lf 8316450967156756) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 72325) (lf 209257) (lf 72325) (lf 72325)) (node (lf 24608853655) (lf 27669322792) (lf 24608853655) (lf 24608853655)) (node (lf 60999) (lf 26328467512) (lf 60999) (lf 60999)) (node (lf 8883537139837108) (lf 9023576535522340) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 40185491) (lf 28505319470) (lf 40185491) (lf 40185491)) (node (lf 8740695599) (lf 8880504731375668) (lf 8740695599) (lf 8740695599)) (node (lf 66435789) (lf 6274243931687944) (lf 66435789) (lf 66435789)) (node (lf 34560407229) (lf 9023439901874218) (lf 34560407229) (lf 34560407229))) (node (node (lf 5263726380768838660) (lf 13764315345944) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 54365831) (lf 52486216) (lf 54365831) (lf 54365831)) (node (lf 60657319) (lf 8316449893414924) (lf 60657319) (lf 60657319)) (node (lf 204041) (lf 7331843665856572) (lf 204041) (lf 204041)))) (node (node (node (lf 43851399) (lf 215361) (lf 43851399) (lf 43851399)) (node (lf 16654588003474) (lf 17482429013020) (lf 16654588003474) (lf 16654588003474)) (node (lf 27836386959) (lf 15348377084964) (lf 27836386959) (lf 27836386959)) (node (lf 12956660217206888) (lf 7329778860313636) (lf 12956660217206888) (lf 12956660217206888))) (node (node (lf 54861453) (lf 203659) (lf 54861453) (lf 54861453)) (node (lf 7664849433) (lf 32808) (lf 7664849433) (lf 7664849433)) (node (lf 102039) (lf 16246165788732) (lf 102039) (lf 102039)) (node (lf 16271600185) (lf 16240104992806) (lf 16271600185) (lf 16271600185))) (node (node (lf 20574972553) (lf 99904) (lf 20574972553) (lf 20574972553)) (node (lf 34275683999) (lf 26891292726) (lf 34275683999) (lf 34275683999)) (node (lf 124645) (lf 13074970472456) (lf 124645) (lf 124645)) (node (lf 6886012574028586078) (lf 9020142440708146) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 30913938566) (lf 27688737816) (lf 30913938566) (lf 30913938566)) (node (lf 29180138181) (lf 66123888) (lf 29180138181) (lf 29180138181)) (node (lf 33481412297) (lf 6626088460504078) (lf 33481412297) (lf 33481412297)) (node (lf 198933) (lf 9023579756747836) (lf 198933) (lf 198933))))) (node (node (node (node (lf 69253) (lf 204069) (lf 8601235755161704) (lf 69253)) (node (lf 10492233332311050) (lf 29380636) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 53843595) (lf 14527762571272) (lf 53843595) (lf 53843595)) (node (lf 65918635) (lf 9023573582732302) (lf 65918635) (lf 65918635))) (node (node (lf 52761221) (lf 213327) (lf 52761221) (lf 52761221)) (node (lf 15719492117) (lf 17475986545694) (lf 15719492117) (lf 15719492117)) (node (lf 42515) (lf 16795915839526) (lf 42515) (lf 42515)) (node (lf 16271067733) (lf 13078728568868) (lf 16271067733) (lf 16271067733))) (node (node (lf 11416119827) (lf 217471) (lf 11416119827) (lf 11416119827)) (node (lf 16524801579) (lf 16806958) (lf 16524801579) (lf 16524801579)) (node (lf 63051) (lf 16246171031632) (lf 63051) (lf 63051)) (node (lf 17625670871272) (lf 8389845784776742) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 8194894349) (lf 20411594776) (lf 8194894349) (lf 8194894349)) (node (lf 100933) (lf 17345794844730) (lf 100933) (lf 100933)) (node (lf 28625477) (lf 8389841758244872) (lf 28625477) (lf 28625477)) (node (lf 17347443313) (lf 16792815695928) (lf 17347443313) (lf 17347443313)))) (node (node (node (lf 3412485) (lf 207147) (lf 3412485) (lf 3412485)) (node (lf 8468059687) (lf 13768341875740) (lf 8468059687) (lf 8468059687)) (node (lf 5984585725245949964) (lf 15349981412364) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 66443981) (lf 9019451219403796) (lf 66443981) (lf 66443981))) (node (node (lf 72205) (lf 212315) (lf 72205) (lf 72205)) (node (lf 16791892478100) (lf 26885001246) (lf 16791892478100) (lf 16791892478100)) (node (lf 29718055573) (lf 14525089216562) (lf 29718055573) (lf 29718055573)) (node (lf 34022484661) (lf 9020278000614436) (lf 34022484661) (lf 34022484661))) (node (node (lf 28635900549) (lf 99868) (lf 28635900549) (lf 28635900549)) (node (lf 16794286621) (lf 66649134) (lf 16794286621) (lf 16794286621)) (node (lf 104091) (lf 10188750858248) (lf 104091) (lf 104091)) (node (lf 17488635880682) (lf 6697972791801898) (lf 17488635880682) (lf 17488635880682))) (node (node (lf 18979) (lf 39866392) (lf 18979) (lf 18979)) (node (lf 8036632260609156) (lf 17070915889216) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 27577895) (lf 8597237677450252) (lf 27577895) (lf 27577895)) (node (lf 197891) (lf 16386402865208) (lf 197891) (lf 197891)))) (node (node (node (lf 51718789) (lf 205113) (lf 51718789) (lf 51718789)) (node (lf 15450533427) (lf 33855406108) (lf 15450533427) (lf 15450533427)) (node (lf 8318658068973708) (lf 28358766612) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34154073294) (lf 8177087867297812) (lf 34154073294) (lf 34154073294))) (node (node (lf 10615528971) (lf 207213) (lf 10615528971) (lf 10615528971)) (node (lf 16930540709030) (lf 24175994920) (lf 16930540709030) (lf 16930540709030)) (node (lf 111315) (lf 31197024312) (lf 111315) (lf 111315)) (node (lf 33353271) (lf 8174478943081510) (lf 33353271) (lf 33353271))) (node (node (lf 41758355) (lf 24470388790) (lf 41758355) (lf 41758355)) (node (lf 17062723119) (lf 33870116916) (lf 17062723119) (lf 17062723119)) (node (lf 114383) (lf 7329775102217224) (lf 114383) (lf 114383)) (node (lf 34560404157) (lf 13080607617074) (lf 34560404157) (lf 34560404157))) (node (node (lf 15692243223684) (lf 17062862812184) (lf 15692243223684) (lf 15692243223684)) (node (lf 10890807817) (lf 53534796) (lf 10890807817) (lf 10890807817)) (node (lf 16267922985) (lf 9020687096252428) (lf 16267922985) (lf 16267922985)) (node (lf 199949) (lf 8177093236006972) (lf 199949) (lf 199949)))) (node (node (node (lf 6977933276680327) (lf 198981) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 7664330261) (lf 17345794844700) (lf 7664330261) (lf 7664330261)) (node (lf 7825252091006094) (lf 15349987703844) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12956660216680528) (lf 6274522567693348) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 72329) (lf 215971) (lf 72329) (lf 72329)) (node (lf 8739121689) (lf 34124365864) (lf 8739121689) (lf 8739121689)) (node (lf 31765077) (lf 16795921606716) (lf 31765077) (lf 31765077)) (node (lf 16271061561) (lf 6697972254930982) (lf 16271061561) (lf 16271061561))) (node (node (lf 29031214228) (lf 53560908) (lf 29031214228) (lf 29031214228)) (node (lf 66682526) (lf 28501911606) (lf 66682526) (lf 66682526)) (node (lf 124647) (lf 16236078460936) (lf 124647) (lf 124647)) (node (lf 6885977045520137278) (lf 8176267260102706) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 5513169417) (lf 33862776856) (lf 5513169417) (lf 5513169417)) (node (lf 29178038921) (lf 34157427836) (lf 29178038921) (lf 29178038921)) (node (lf 31333140680) (lf 6626913094231054) (lf 31333140680) (lf 31333140680)) (node (lf 214297) (lf 8319480261300286) (lf 214297) (lf 214297))))) (node (node (node (node (lf 99973) (lf 200999) (lf 9023997979191400) (lf 99973)) (node (lf 87717) (lf 15227932) (lf 87717) (lf 87717)) (node (lf 8247326714725514) (lf 16383591111688) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16806894187) (lf 6696320571557908) (lf 16806894187) (lf 16806894187))) (node (node (lf 71179) (lf 221519) (lf 71179) (lf 71179)) (node (lf 5552520258781464596) (lf 24469072926) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 108179) (lf 14525355555882) (lf 108179) (lf 108179)) (node (lf 16807930421) (lf 16377276035108) (lf 16807930421) (lf 16807930421))) (node (node (lf 7121152517) (lf 20418691096) (lf 7121152517) (lf 7121152517)) (node (lf 5660817894048293930) (lf 27669332014) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 113363) (lf 16248993536104) (lf 113363) (lf 113363)) (node (lf 17625670340824) (lf 9023576803957798) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 5155429569463331854) (lf 20417886232) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 5840188786643076100) (lf 66649146) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62247653) (lf 10189287729164) (lf 62247653) (lf 62247653)) (node (lf 17347437121) (lf 16380765699128) (lf 17347437121) (lf 17347437121)))) (node (node (node (lf 9705989) (lf 220463) (lf 9705989) (lf 9705989)) (node (lf 14914706987) (lf 16806940) (lf 14914706987) (lf 14914706987)) (node (lf 31863445189) (lf 16246153205772) (lf 31863445189) (lf 31863445189)) (node (lf 15195756079) (lf 14313536385044) (lf 15195756079) (lf 15195756079))) (node (node (lf 9434638161548292) (lf 207763) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 15986880051) (lf 8740314044999710) (lf 15986880051) (lf 15986880051)) (node (lf 8600134121530516) (lf 16246163167282) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 34021427925) (lf 8317827504185380) (lf 34021427925) (lf 34021427925))) (node (node (lf 7471476828873860) (lf 51199006) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 11126791401138204) (lf 8738255413472308) (lf 11126791401138204) (lf 11126791401138204)) (node (lf 24422989) (lf 6274106492733448) (lf 24422989) (lf 24422989)) (node (lf 16807942717) (lf 8386822664648746) (lf 16807942717) (lf 16807942717))) (node (node (lf 84643) (lf 12389922138136) (lf 84643) (lf 84643)) (node (lf 27038279) (lf 66123840) (lf 27038279) (lf 27038279)) (node (lf 62771943) (lf 14312462643212) (lf 62771943) (lf 62771943)) (node (lf 206083) (lf 17624163474488) (lf 206083) (lf 206083)))) (node (node (node (lf 3936775) (lf 219451) (lf 3936775) (lf 3936775)) (node (lf 5516420955041973266) (lf 52465692) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 6020685853485732934) (lf 14527765717012) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17343766121) (lf 8600949602963476) (lf 17343766121) (lf 17343766121))) (node (node (lf 9505146761122822) (lf 211313) (lf 9505146761122822) (lf 9505146761122822)) (node (lf 8668436843023510) (lf 24444431400) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 111255) (lf 34393335352) (lf 111255) (lf 111255)) (node (lf 65400551) (lf 6697285060158502) (lf 65400551) (lf 65400551))) (node (node (lf 48049799) (lf 29731) (lf 48049799) (lf 48049799)) (node (lf 17062196791) (lf 47739958) (lf 17062196791) (lf 17062196791)) (node (lf 54885) (lf 11700579357704) (lf 54885) (lf 54885)) (node (lf 34021423805) (lf 16241715605554) (lf 34021423805) (lf 34021423805))) (node (node (lf 7394315783) (lf 14588952215576) (lf 7394315783) (lf 7394315783)) (node (lf 5912387942937561096) (lf 54059086) (lf 5912387942937561096) (lf 5912387942937561096)) (node (lf 16270021161) (lf 9023435875342348) (lf 16270021161) (lf 16270021161)) (node (lf 208141) (lf 9021518172430396) (lf 208141) (lf 208141)))) (node (node (node (lf 5509485061) (lf 206151) (lf 5509485061) (lf 5509485061)) (node (lf 15719492147) (lf 66649116) (lf 15719492147) (lf 15719492147)) (node (lf 107089) (lf 16383598451748) (lf 107089) (lf 107089)) (node (lf 65923827) (lf 9018903611069476) (lf 65923827) (lf 65923827))) (node (node (lf 27954583688) (lf 201607) (lf 27954583688) (lf 27954583688)) (node (lf 16255314457) (lf 17482429013032) (lf 16255314457) (lf 16255314457)) (node (lf 31765017) (lf 15972899016766) (lf 31765017) (lf 31765017)) (node (lf 6777925770117427256) (lf 8316453383075878) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 8141339) (lf 57379) (lf 8141339) (lf 8141339)) (node (lf 17071677) (lf 34139077686) (lf 17071677) (lf 17071677)) (node (lf 120515) (lf 6697968228399112) (lf 120515) (lf 120515)) (node (lf 34560929471) (lf 8389847395389490) (lf 34560929471) (lf 34560929471))) (node (node (lf 14103629321) (lf 12528165338140) (lf 14103629321) (lf 14103629321)) (node (lf 8177645701663940) (lf 14519709476872) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 120427) (lf 15962004811790) (lf 120427) (lf 120427)) (node (lf 212253) (lf 9021519246172228) (lf 212253) (lf 212253))))) (node (node (node (node (lf 99975) (lf 208167) (lf 9023998784497774) (lf 99975)) (node (lf 96933) (lf 33317477404) (lf 96933) (lf 96933)) (node (lf 14649955853) (lf 14519710525452) (lf 14649955853) (lf 14649955853)) (node (lf 12814822679300172) (lf 9018489146722324) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 40704651) (lf 217429) (lf 40704651) (lf 40704651)) (node (lf 32930883237) (lf 41448478) (lf 32930883237) (lf 32930883237)) (node (lf 6128983214411523140) (lf 15971283161130) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 6705727163172169780) (lf 8175715625236516) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 4974933053048890372) (lf 51195928) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8740173365) (lf 52465710) (lf 8740173365) (lf 8740173365)) (node (lf 114387) (lf 17623916806252) (lf 114387) (lf 114387)) (node (lf 33355323) (lf 8597241703982122) (lf 33355323) (lf 33355323))) (node (node (lf 15281266963598) (lf 39860248) (lf 15281266963598) (lf 15281266963598)) (node (lf 27567426181) (lf 17069305270336) (lf 27567426181) (lf 27567426181)) (node (lf 64346853) (lf 6625950753114124) (lf 64346853) (lf 64346853)) (node (lf 17345864257) (lf 15969252575288) (lf 17345864257) (lf 17345864257)))) (node (node (node (lf 18106885) (lf 212277) (lf 18106885) (lf 18106885)) (node (lf 14914706959) (lf 33317483548) (lf 14914706959) (lf 14914706959)) (node (lf 31864494733) (lf 17622153363468) (lf 31864494733) (lf 31864494733)) (node (lf 17074789935) (lf 16787446984724) (lf 17074789935) (lf 17074789935))) (node (node (lf 18427027659268) (lf 207203) (lf 18427027659268) (lf 18427027659268)) (node (lf 5588619561984091158) (lf 33864349726) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45639) (lf 28369254456) (lf 45639) (lf 45639)) (node (lf 8883537143515316) (lf 8600951750447140) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 14430743) (lf 51175464) (lf 14430743) (lf 14430743)) (node (lf 8740697655) (lf 47218740) (lf 8740697655) (lf 8740697655)) (node (lf 24418845) (lf 7329637663262728) (lf 24418845) (lf 24418845)) (node (lf 6849983639568037948) (lf 8177090820087850) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 84517) (lf 12527361092632) (lf 84517) (lf 84517)) (node (lf 54366919) (lf 27432884296) (lf 54366919) (lf 54366919)) (node (lf 64872167) (lf 17611010109452) (lf 64872167) (lf 64872167)) (node (lf 210183) (lf 8175856285416508) (lf 210183) (lf 210183)))) (node (node (node (lf 4722237929827078151) (lf 207165) (lf 4722237929827078151) (lf 4722237929827078151)) (node (lf 12531150963858) (lf 27409815580) (lf 12531150963858) (lf 12531150963858)) (node (lf 28105873095) (lf 16795911120916) (lf 28105873095) (lf 28105873095)) (node (lf 15195230801) (lf 6274247689784356) (lf 15195230801) (lf 15195230801))) (node (node (lf 54337159) (lf 218023) (lf 54337159) (lf 54337159)) (node (lf 16255315509) (lf 29736) (lf 16255315509) (lf 16255315509)) (node (lf 114375) (lf 14526165583932) (lf 114375) (lf 114375)) (node (lf 66973415) (lf 13078997004326) (lf 66973415) (lf 66973415))) (node (node (lf 14955029) (lf 27669333568) (lf 14955029) (lf 14955029)) (node (lf 8470158879) (lf 14180660314166) (lf 8470158879) (lf 8470158879)) (node (lf 58987) (lf 7330599735944200) (lf 58987) (lf 58987)) (node (lf 9024618898766012) (lf 6697973865543730) (lf 9024618898766012) (lf 9024618898766012))) (node (node (lf 5299825134215644166) (lf 17337741770776) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31325523653) (lf 33341632596) (lf 31325523653) (lf 31325523653)) (node (lf 6489131342348980264) (lf 6274107298039822) (lf 6489131342348980264) (lf 6489131342348980264)) (node (lf 208143) (lf 9023167439884348) (lf 208143) (lf 208143)))) (node (node (node (lf 9293627404848132) (lf 218441) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 8202250789) (lf 21223198750) (lf 8202250789) (lf 8202250789)) (node (lf 15187876425) (lf 14522670142502) (lf 15187876425) (lf 15187876425)) (node (lf 8813030826419378) (lf 6908391025828900) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 4938833749578622995) (lf 215421) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 16255308313) (lf 66123816) (lf 16255308313) (lf 16255308313)) (node (lf 65385161) (lf 17620555857982) (lf 65385161) (lf 65385161)) (node (lf 34559356661) (lf 8316590822030374) (lf 34559356661) (lf 34559356661))) (node (node (lf 41760403) (lf 65073187) (lf 41760403) (lf 41760403)) (node (lf 33849917) (lf 27669332026) (lf 33849917) (lf 33849917)) (node (lf 100003) (lf 8316449356544008) (lf 100003) (lf 100003)) (node (lf 34290392767) (lf 8601365946358834) (lf 34290392767) (lf 34290392767))) (node (node (lf 14107824649) (lf 14589757504540) (lf 14107824649) (lf 14107824649)) (node (lf 8177645701663880) (lf 14522662278152) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 28087851) (lf 8175712672446478) (lf 28087851) (lf 28087851)) (node (lf 215327) (lf 8390124689217604) (lf 215327) (lf 215327)))))) (node (node (node (node (node (lf 9735) (lf 198949) (lf 9023170124238928) (lf 9735)) (node (lf 7931188747) (lf 16797724) (lf 7931188747) (lf 7931188747)) (node (lf 5948486421909898250) (lf 14525346642952) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 65920747) (lf 9021511998414862) (lf 65920747) (lf 65920747))) (node (node (lf 52761223) (lf 216397) (lf 52761223) (lf 52761223)) (node (lf 15718443541) (lf 21221628958) (lf 15718443541) (lf 15718443541)) (node (lf 28105611464) (lf 15971282112550) (lf 28105611464) (lf 28105611464)) (node (lf 16808995429) (lf 8597240898675748) (lf 16808995429) (lf 16808995429))) (node (node (lf 47003283) (lf 211867) (lf 47003283) (lf 47003283)) (node (lf 8202774059) (lf 24444431406) (lf 8202774059) (lf 8202774059)) (node (lf 63069) (lf 16795923703876) (lf 63069) (lf 63069)) (node (lf 33484559065) (lf 8388196517322790) (lf 33484559065) (lf 33484559065))) (node (node (lf 7612941) (lf 66160252) (lf 7612941) (lf 7612941)) (node (lf 101059) (lf 17344184225850) (lf 101059) (lf 101059)) (node (lf 27576901) (lf 8177086256685064) (lf 27576901) (lf 27576901)) (node (lf 8989227831901374) (lf 15968178829368) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 99987) (lf 197931) (lf 99987) (lf 99987)) (node (lf 121485) (lf 17066620905500) (lf 121485) (lf 121485)) (node (lf 14649952781) (lf 28356669452) (lf 14649952781) (lf 14649952781)) (node (lf 34019330765) (lf 6626913899537428) (lf 34019330765) (lf 34019330765))) (node (node (lf 44906123) (lf 214359) (lf 44906123) (lf 44906123)) (node (lf 12943601780884) (lf 41451550) (lf 12943601780884) (lf 12943601780884)) (node (lf 29181184661) (lf 17620550615082) (lf 29181184661) (lf 29181184661)) (node (lf 34021435061) (lf 8175853064191012) (lf 34021435061) (lf 34021435061))) (node (node (lf 24333593221) (lf 17948) (lf 24333593221) (lf 24333593221)) (node (lf 16793237021) (lf 57390) (lf 16793237021) (lf 16793237021)) (node (lf 128723) (lf 7327988395808776) (lf 128723) (lf 128723)) (node (lf 66451179) (lf 16378081341482) (lf 66451179) (lf 66451179))) (node (node (lf 17055257) (lf 12527360036888) (lf 17055257) (lf 17055257)) (node (lf 8036632798268098) (lf 54041664) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 60132005) (lf 6696456936770572) (lf 60132005) (lf 60132005)) (node (lf 67501308) (lf 16795500060728) (lf 67501308) (lf 67501308)))) (node (node (node (lf 43326085) (lf 217399) (lf 43326085) (lf 43326085)) (node (lf 7933291059) (lf 32796) (lf 7933291059) (lf 7933291059)) (node (lf 8317833031813260) (lf 14522128550932) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34154075366) (lf 8597925945964564) (lf 34154075366) (lf 34154075366))) (node (node (lf 53811845) (lf 199021) (lf 53811845) (lf 53811845)) (node (lf 25683644055) (lf 23592) (lf 25683644055) (lf 25683644055)) (node (lf 36375) (lf 28371355704) (lf 36375) (lf 36375)) (node (lf 126583) (lf 9023988852385828) (lf 126583) (lf 126583))) (node (node (lf 41759383) (lf 83502) (lf 41759383) (lf 41759383)) (node (lf 8740695583) (lf 28501387316) (lf 8740695583) (lf 8740695583)) (node (lf 48719) (lf 11425701448712) (lf 48719) (lf 48719)) (node (lf 34023009005) (lf 9023577340828714) (lf 34023009005) (lf 34023009005))) (node (node (lf 10280715586651140) (lf 14039194301464) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8106588688450694) (lf 33338486856) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 8671741968485542) (lf 8386818638116876) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 206089) (lf 8176268602279996) (lf 206089) (lf 206089)))) (node (node (node (lf 52240007) (lf 217409) (lf 52240007) (lf 52240007)) (node (lf 92725) (lf 55617564) (lf 92725) (lf 92725)) (node (lf 32132404879) (lf 28362960932) (lf 32132404879) (lf 32132404879)) (node (lf 12955629021876304) (lf 8174203796737060) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 73353) (lf 211321) (lf 73353) (lf 73353)) (node (lf 16255315497) (lf 29392936) (lf 16255315497) (lf 16255315497)) (node (lf 126615) (lf 16247776401468) (lf 126615) (lf 126615)) (node (lf 17345866345) (lf 16377544470566) (lf 17345866345) (lf 17345866345))) (node (node (lf 29165431433) (lf 33865660480) (lf 29165431433) (lf 29165431433)) (node (lf 50162846) (lf 8880230121902134) (lf 50162846) (lf 50162846)) (node (lf 117443) (lf 13487288905736) (lf 117443) (lf 117443)) (node (lf 6886012574028577854) (lf 8386961177345074) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 15829951136902) (lf 28494047256) (lf 15829951136902) (lf 15829951136902)) (node (lf 31327621829) (lf 66649200) (lf 31327621829) (lf 31327621829)) (node (lf 33481411273) (lf 6626363338413070) (lf 33481411273) (lf 33481411273)) (node (lf 202005) (lf 9023992073611324) (lf 202005) (lf 202005))))) (node (node (node (node (lf 71301) (lf 207141) (lf 9023448223373416) (lf 71301)) (node (lf 10492234942923786) (lf 33317474332) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 61710027) (lf 15971274248200) (lf 61710027) (lf 61710027)) (node (lf 61707947) (lf 6274108103346196) (lf 61707947) (lf 61707947))) (node (node (lf 27017941637) (lf 215375) (lf 27017941637) (lf 27017941637)) (node (lf 15717386773) (lf 24200636446) (lf 15717386773) (lf 15717386773)) (node (lf 109267) (lf 14523744937002) (lf 109267) (lf 109267)) (node (lf 16271067701) (lf 14315683868708) (lf 16271067701) (lf 16271067701))) (node (node (lf 7121154581) (lf 219519) (lf 7121154581) (lf 7121154581)) (node (lf 8471209515) (lf 29742) (lf 8471209515) (lf 8471209515)) (node (lf 63003) (lf 16383609986128) (lf 63003) (lf 63003)) (node (lf 17625670871256) (lf 8600952018882598) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 5119330265992800268) (lf 20413167640) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 11428729413) (lf 57402) (lf 11428729413) (lf 11428729413)) (node (lf 28625445) (lf 8600947992350728) (lf 28625445) (lf 28625445)) (node (lf 17347443265) (lf 17617452562488) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 9703941) (lf 208171) (lf 9703941) (lf 9703941)) (node (lf 6319525391) (lf 14043220831260) (lf 6319525391) (lf 6319525391)) (node (lf 5984586550283113484) (lf 14526153000972) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17349179197644) (lf 12939141607444) (lf 17349179197644) (lf 17349179197644))) (node (node (lf 10342373899) (lf 215387) (lf 10342373899) (lf 10342373899)) (node (lf 16792832788628) (lf 27421874206) (lf 16792832788628) (lf 16792832788628)) (node (lf 32939281045) (lf 14525357653042) (lf 32939281045) (lf 32939281045)) (node (lf 33484557013) (lf 8176265381054500) (lf 33484557013) (lf 33484557013))) (node (node (lf 12389946041476) (lf 33865660444) (lf 12389946041476) (lf 12389946041476)) (node (lf 16793233949) (lf 34124390446) (lf 16793233949) (lf 16793233949)) (node (lf 128667) (lf 6624850704607240) (lf 128667) (lf 128667)) (node (lf 129661) (lf 7331291494119466) (lf 129661) (lf 129661))) (node (node (lf 20003) (lf 17062862802968) (lf 20003) (lf 20003)) (node (lf 8036632797480068) (lf 17345794844736) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 29150759) (lf 9019450145661964) (lf 29150759) (lf 29150759)) (node (lf 199555) (lf 17623358165048) (lf 199555) (lf 199555)))) (node (node (node (lf 51726981) (lf 210235) (lf 51726981) (lf 51726981)) (node (lf 5514450355327091730) (lf 34124365852) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 106063) (lf 14525081352212) (lf 106063) (lf 106063)) (node (lf 15195757161) (lf 8317825356701716) (lf 15195757161) (lf 15195757161))) (node (node (lf 10615528967) (lf 209261) (lf 10615528967) (lf 10615528967)) (node (lf 16930540709014) (lf 47212584) (lf 16930540709014) (lf 16930540709014)) (node (lf 114393) (lf 31730751544) (lf 114393) (lf 114393)) (node (lf 31247927) (lf 9018903879504934) (lf 31247927) (lf 31247927))) (node (node (lf 48049811) (lf 47793718) (lf 48049811) (lf 48049811)) (node (lf 17062723103) (lf 34138553396) (lf 17062723103) (lf 17062723103)) (node (lf 130783) (lf 8174200038640648) (lf 130783) (lf 130783)) (node (lf 34560400061) (lf 13492926050354) (lf 34560400061) (lf 34560400061))) (node (node (lf 85543) (lf 17337741767704) (lf 85543) (lf 85543)) (node (lf 14112033289) (lf 33339535436) (lf 14112033289) (lf 14112033289)) (node (lf 16270021221) (lf 8177086793555980) (lf 16270021221) (lf 16270021221)) (node (lf 203021) (lf 8317830725410876) (lf 203021) (lf 203021)))) (node (node (node (lf 70153) (lf 202053) (lf 70153) (lf 70153)) (node (lf 15718443571) (lf 57372) (lf 15718443571) (lf 15718443571)) (node (lf 8389164252632206) (lf 14527769911332) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 124531) (lf 11704337454116) (lf 124531) (lf 124531))) (node (node (lf 54860425) (lf 217465) (lf 54860425) (lf 54860425)) (node (lf 16257413685) (lf 52465704) (lf 16257413685) (lf 16257413685)) (node (lf 23374361) (lf 17620555333692) (lf 23374361) (lf 23374361)) (node (lf 17345860153) (lf 6909078489036838) (lf 17345860153) (lf 17345860153))) (node (node (lf 14863981684872) (lf 54101582) (lf 14863981684872) (lf 14863981684872)) (node (lf 34141465758) (lf 47767606) (lf 34141465758) (lf 34141465758)) (node (lf 118467) (lf 16373517938696) (lf 118467) (lf 118467)) (node (lf 34560931567) (lf 8598479728314418) (lf 34560931567) (lf 34560931567))) (node (node (lf 14103629349) (lf 34131213336) (lf 14103629349) (lf 14103629349)) (node (lf 31325522569) (lf 28364553770) (lf 31325522569) (lf 31325522569)) (node (lf 17073763371208) (lf 8597237945885710) (lf 17073763371208) (lf 17073763371208)) (node (lf 218393) (lf 9023580025183294) (lf 218393) (lf 218393))))) (node (node (node (node (lf 71303) (lf 202023) (lf 8601373730987116) (lf 71303)) (node (lf 96939) (lf 16800796) (lf 96939) (lf 96939)) (node (lf 105037) (lf 16795907975176) (lf 105037) (lf 105037)) (node (lf 16806894181) (lf 7329639273875476) (lf 16806894181) (lf 16806894181))) (node (node (lf 3938827) (lf 211285) (lf 3938827) (lf 3938827)) (node (lf 25414690453) (lf 8949358694788126) (lf 25414690453) (lf 25414690453)) (node (lf 109141) (lf 15349989276714) (lf 109141) (lf 109141)) (node (lf 15729994293) (lf 16789594468388) (lf 15729994293) (lf 15729994293))) (node (node (lf 11416119813) (lf 39863832) (lf 11416119813) (lf 11416119813)) (node (lf 5660817894048293914) (lf 32814) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113355) (lf 16798746208360) (lf 113355) (lf 113355)) (node (lf 128635) (lf 9023989120821286) (lf 128635) (lf 128635))) (node (node (lf 25677344399) (lf 13764315330584) (lf 25677344399) (lf 25677344399)) (node (lf 5840189336935760900) (lf 14045636759616) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 64344805) (lf 6624851241478156) (lf 64344805) (lf 64344805)) (node (lf 17346916977) (lf 16793084132408) (lf 17346916977) (lf 17346916977)))) (node (node (node (lf 18094597) (lf 197939) (lf 18094597) (lf 18094597)) (node (lf 14910510607) (lf 27400369180) (lf 14910510607) (lf 14910510607)) (node (lf 29717011141) (lf 16383592160268) (lf 29717011141) (lf 29717011141)) (node (lf 17075330639) (lf 15962810118164) (lf 17075330639) (lf 17075330639))) (node (node (lf 18427023725572) (lf 220075) (lf 18427023725572) (lf 18427023725572)) (node (lf 8470687271) (lf 8881051534403614) (lf 8470687271) (lf 8470687271)) (node (lf 8599858840176788) (lf 16795918985266) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 34021427893) (lf 8599302482993188) (lf 34021427893) (lf 34021427893))) (node (node (lf 14592727393412) (lf 42762280) (lf 14592727393412) (lf 14592727393412)) (node (lf 66419381) (lf 47215668) (lf 66419381) (lf 66419381)) (node (lf 32815701) (lf 11288262494216) (lf 32815701) (lf 32815701)) (node (lf 6849983639570143324) (lf 9020141366966314) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 85667) (lf 12389923711000) (lf 85667) (lf 85667)) (node (lf 19172871) (lf 66649152) (lf 19172871) (lf 19172871)) (node (lf 64869095) (lf 15961736376332) (lf 64869095) (lf 64869095)) (node (lf 209815) (lf 17624968783928) (lf 209815) (lf 209815)))) (node (node (node (lf 10228231) (lf 220475) (lf 10228231) (lf 10228231)) (node (lf 24609384083) (lf 26872942620) (lf 24609384083) (lf 24609384083)) (node (lf 6020685853485732878) (lf 15971277393940) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 15195755089) (lf 9023162071175188) (lf 15195755089) (lf 15195755089))) (node (node (lf 41754251) (lf 213361) (lf 41754251) (lf 41754251)) (node (lf 8739122741) (lf 47737896) (lf 8739122741) (lf 8739122741)) (node (lf 108231) (lf 34418262072) (lf 108231) (lf 108231)) (node (lf 65400503) (lf 8175028698899494) (lf 65400503) (lf 65400503))) (node (node (lf 6414433838244998) (lf 83514) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 8471207455) (lf 17341768299574) (lf 8471207455) (lf 8471207455)) (node (lf 51779) (lf 6626362533106696) (lf 51779) (lf 51779)) (node (lf 9024618900871388) (lf 16379155083314) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 13838868007) (lf 39878680) (lf 13838868007) (lf 13838868007)) (node (lf 5912387943877872648) (lf 33340059726) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 15194165801) (lf 9023573314296844) (lf 15194165801) (lf 15194165801)) (node (lf 197903) (lf 8319479992864828) (lf 197903) (lf 197903)))) (node (node (node (lf 9808654857) (lf 213321) (lf 9808654857) (lf 9808654857)) (node (lf 7126927893) (lf 34124390428) (lf 7126927893) (lf 7126927893)) (node (lf 10892384841) (lf 16795915315236) (lf 10892384841) (lf 10892384841)) (node (lf 64349875) (lf 12254093272100) (lf 64349875) (lf 64349875))) (node (node (lf 13380115) (lf 211325) (lf 13380115) (lf 13380115)) (node (lf 8739115545) (lf 55617576) (lf 8739115545) (lf 8739115545)) (node (lf 56994505) (lf 16247776925758) (lf 56994505) (lf 56994505)) (node (lf 6777679273082794040) (lf 8386822127777830) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 15481371) (lf 83568) (lf 15481371) (lf 15481371)) (node (lf 17071673) (lf 8883528656810038) (lf 17071673) (lf 17071673)) (node (lf 120483) (lf 6909074462504968) (lf 120483) (lf 120483)) (node (lf 34560925375) (lf 8600953629495346) (lf 34560925375) (lf 34560925375))) (node (node (lf 7661177353) (lf 21221620764) (lf 7661177353) (lf 7661177353)) (node (lf 7614145052117128) (lf 14521856968712) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29153899) (lf 16786641678350) (lf 29153899) (lf 29153899)) (node (lf 215325) (lf 8319481066606660) (lf 215325) (lf 215325))))) (node (node (node (node (lf 75403) (lf 211241) (lf 75403) (lf 75403)) (node (lf 84621) (lf 34124356636) (lf 84621) (lf 84621)) (node (lf 14651005509) (lf 14521858017292) (lf 14651005509) (lf 14651005509)) (node (lf 12815647313021004) (lf 11427312061460) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 53287563) (lf 218453) (lf 53287563) (lf 53287563)) (node (lf 32930883221) (lf 17063668118558) (lf 32930883221) (lf 32930883221)) (node (lf 6128138514200037396) (lf 16246161070122) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 34022484723) (lf 8316453114640420) (lf 34022484723) (lf 34022484723))) (node (node (lf 4974933053049678340) (lf 42749980) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 8740173341) (lf 53516334) (lf 8740173341) (lf 8740173341)) (node (lf 114379) (lf 17623919951980) (lf 114379) (lf 114379)) (node (lf 32302651) (lf 9019454172193834) (lf 32302651) (lf 32302651))) (node (node (lf 15281266961550) (lf 20430469144) (lf 15281266961550) (lf 15281266961550)) (node (lf 30791799493) (lf 17344184225856) (lf 30791799493) (lf 30791799493)) (node (lf 62245573) (lf 8596275604768780) (lf 62245573) (lf 62245573)) (node (lf 34560932601) (lf 16244131530808) (lf 34560932601) (lf 34560932601)))) (node (node (node (lf 39129733) (lf 219445) (lf 39129733) (lf 39129733)) (node (lf 10633247847109670) (lf 33855403036) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 29715958413) (lf 14522663851022) (lf 29715958413) (lf 29715958413)) (node (lf 6597218146260130862) (lf 17612083851284) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 72331) (lf 209251) (lf 72331) (lf 72331)) (node (lf 5588619561984085014) (lf 34132786206) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 61017) (lf 29979867192) (lf 61017) (lf 61017)) (node (lf 8883537143507124) (lf 9023164218658852) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 14429715) (lf 42762286) (lf 14429715) (lf 14429715)) (node (lf 8740697647) (lf 17066620911668) (lf 8740697647) (lf 8740697647)) (node (lf 32815645) (lf 8174062599686152) (lf 32815645) (lf 32815645)) (node (lf 6849983638762731580) (lf 8388197054193706) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 10277415441155076) (lf 12527362665496) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 60658375) (lf 8739769926326344) (lf 60658375) (lf 60658375)) (node (lf 62770887) (lf 6909074999375884) (lf 62770887) (lf 62770887)) (node (lf 198921) (lf 8316593774820412) (lf 198921) (lf 198921)))) (node (node (node (lf 39654023) (lf 209815) (lf 39654023) (lf 39654023)) (node (lf 16654588274338) (lf 17344721098780) (lf 16654588274338) (lf 16654588274338)) (node (lf 32132931271) (lf 14522132745252) (lf 32132931271) (lf 32132931271)) (node (lf 17343765073) (lf 11429459545124) (lf 17343765073) (lf 17343765073))) (node (node (lf 54345359) (lf 219505) (lf 54345359) (lf 54345359)) (node (lf 8739122729) (lf 26862452776) (lf 8739122729) (lf 8739122729)) (node (lf 126687) (lf 14527776202812) (lf 126687) (lf 126687)) (node (lf 66973367) (lf 13491315437606) (lf 66973367) (lf 66973367))) (node (node (lf 7656974857) (lf 32803) (lf 7656974857) (lf 7656974857)) (node (lf 17062194735) (lf 47743030) (lf 17062194735) (lf 17062194735)) (node (lf 6381115388755739682) (lf 8175024672367624) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 8918858818762940) (lf 8316454993688626) (lf 8918858818762940) (lf 8918858818762940))) (node (node (lf 5299825683971458054) (lf 26883428376) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 27030030985) (lf 33878505556) (lf 27030030985) (lf 27030030985)) (node (lf 6489412817325690920) (lf 11289067800590) (lf 6489412817325690920) (lf 6489412817325690920)) (node (lf 212243) (lf 8390123615475772) (lf 212243) (lf 212243)))) (node (node (node (lf 4758337233296296964) (lf 203083) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8202250773) (lf 14177439076382) (lf 8202250773) (lf 8202250773)) (node (lf 28105874121) (lf 14525086070822) (lf 28105874121) (lf 28105874121)) (node (lf 125557) (lf 7330603494040612) (lf 125557) (lf 125557))) (node (node (lf 39660179) (lf 217469) (lf 39660179) (lf 39660179)) (node (lf 5622748059043647512) (lf 66649128) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 56988313) (lf 17622166470718) (lf 56988313) (lf 56988313)) (node (lf 33485089513) (lf 8598065800838182) (lf 33485089513) (lf 33485089513))) (node (node (lf 41760395) (lf 65095288) (lf 41760395) (lf 41760395)) (node (lf 33849913) (lf 28476211258) (lf 33849913) (lf 33849913)) (node (lf 8530729332999330) (lf 8386818101245960) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 9024756340350174) (lf 9023990731434034) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 10418427941898248) (lf 41434140) (lf 10418427941898248) (lf 10418427941898248)) (node (lf 8177645701662856) (lf 28355620872) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 62773995) (lf 8316450161850382) (lf 62773995) (lf 62773995)) (node (lf 217375) (lf 9023443391535172) (lf 217375) (lf 217375)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x894cb762f6624f3928eb5892cdae38762472a18969890ca5e3ad508b47690893f6d1da3f6623f36a8da22bf623b483908215e61a7869920988dce563948afd88cc9263948cf988bc1be236622b2478a8225a62272478969888c732258621f2408812222621b2478961885c20612e62130a88782274620f2daa20b2ca8bd9881cd463588afd880ce361908e7587fc48e7ae61fb28082d987dcc723b461f316d857987bc2a60cd61eb280a1ad879c2fe06b8331425d0d642561e34839209867c65a86761df2a48d9a1a48ecd876ca9236686c23b361d747d91f1874d1fa8708941873d13639d91da47e61cb1ec913344ca1c747d90ed870d1da44d61bf2a48e323c7a19e3b3a1bb47ca1b747d92113f5d13247d8fd586ccb6a3bf61af0a582d986acd3e3548afd400d16e4004feb47d8fe9869d20e43061a30a58dbe167619f3c7a19b38c8e75865cd66864c9f2387438701e8385863ca821cc8965862c0fa409d0264798f7d861cb8a2e189d1860cc16323617f36f8f012c2cb0a3738bb50f3c36e2e283cd131cae62bb820e131617b2bb8ad603083c93f7d16e3f761773f8900d85ccb2a2f5615f2cb8bd542dc4ce857400b0d6849e002838d405d0b6405616f27e89d185aca020b7616727382dd858ca023698e21857ce5e19c453f0dd853d856cb4635e4d333748d31855cbfe11561532fd846e04d8419132c376132614f2dda0e184fcb8284f614b33ba119851cb6a323453f081853e82f614304d845e106613f0dd85820f1613b026826d84dd04e40350e345a90e184ce0d6403612f0c5816584ac77e1fe5a9b0f79a99849cbf230f61231e08051847c13205d611b081a1170dd84c5844c9ee27460932cb8bd90f3c0d60f34e2b026a091386ce1a2698e29460d1ca4604f9b47a8f99843d0563d9a0b1842cae63234f5b3d68015841cb6a83b61030d7856612850b747290b583fcc1a298475f1c388821d7506f27b89693f8d1e641b4f773dd8fe183eceee1b44ec329588913acceb228c8ec183dc70e1d760f303589d183bceee32360eb2da8bd9839cb6a2f551c746891c5467cbf20d88132213919d838c0ca0f260b70f083c600b8ad6109519f82d84193dbcf6e46760d74799025833c36a0278b4e0e660bb2c5870601b884e1cb8d2a30f502f2da8e062f54f673d9902d6c5d05e45fcabe3db917d402d1a240240cf1c480ce2348b7e1e35b133008c062985b0b33b8d796aece9a3818d79414d02a47a905142cd04e42c5ab34138f95698c70e0278b4e1d55a4f3bb8f51470c70e0278b4e1d6504f479904d226c29627d82e1223c89a28b888d08ec36a110843a10f842a6c49af26939ab2833a0ba6c28b4e0e6a0ba6c28b4e1109b1210e9af210f9a4e10a9ab283381322fc84ce4709a6208e9aba14e9b162c59b1639a9a62019831a04c8bf2606a0d6837cc3e05da0db4668fa745a8fa5835c31a1c3882e1d5875e27b896a2a194e53d7c6f2526423b019831a1c381320d8860e07b841e4138f5e3e58fca05d823a20b892e1d751c31338bf20d885361529ad26ae9b161838b1639a8ce2107904e4158f5e3d990b247090721988d3217184a182ec43e693842a6ac81321109b122fc836210e9af22c6884e01ba0ba8359aba183841e4138f5e3e5918e05d8c3e0c68e6a698854a6c560d701b870614d853a6989b160c6893605d872e834cf9e437d1ca43760bb10f9a4e01b84426c4884e2c6870610e9af210a9ab283381322fc83620da839a2b28b4a6c58e6a30f918e4658f5e3d9904e437841e1cb860e24d9aba82e9a61833c1322fc83620da8022015809e0e480966c29a621c18b1a213831a05d8f963e78f5e3d9904e437841e1cb860e24d9aba82f9b15832d196831d1ca40560c32c780720e360bf33b84c582ec20613151773d991762af60b730e904e479918d82cc36202d845e0ee4ff34838ff182bcb3e3ab60ab33b853a360602f17c85c617d934d806c5ce17e937d721dc8680ba01a328a029721e02e8085c337219c321469d39721c5161479c8580ec0ae2d683b980be02e32d8c9e80e602f80b8caa80d60a70548a61828c1463028425827d1d647690c943dd1de2f9d1ba43d4be32f98ac22f860772a6a0751f5c7d61ee89d1616cc163245857615985a274609b3be8c95825e06a0d087ff0bf80511fcc7fe26887f1824c70e2578b461d7608f3ba8f51822cc123038a61821c9fe0b7608327f82e12f1d1f644c4bc32f18aa62f051270bf81553dccf72449607f09582dd81eca9a1de881223f88d981dc77a2384c9b3058425325cc9a2b58c9581cca020b842e70bb864618b42d30b989aa0b44c372fc8c3581bcb562fd8c7d81ac29a0be8341819cb2e2f44c433108c4e2bf60633118c522bf605f16b867a816c48e15e6057123863a149605327a85d237a604f32b8ca67eb604b5d995760d393d559ae04a59a96c216d967d812d3b64e185ae4dd566b17685c259a60472a397ad04fc13a04f8a61810c206130603f0d68385) (ReplayFast.packedGroup 6 0x31b88a9483ce3287d51f736b8e2147ac07e0218965479c2aa476c0c627451d71d1a219472cb3a2cf8e1627187e946ec29e01451a727da1e5468cf228be51932a8a095462cd9a8bf517b16ba055146c51a8c943872c9838545cca7e867516f2a8a21145ac37282d51670d7a141458c5f2806515f0faa039435c35a83044a727da07d0ecc35e0ec43670d984a5128c366128449f0d9849d0eec35e0ee43b70d783b5106c362106441f0d8841d105c362105472b1c187291cbc7061cb43830d683810e3c35a0e34943245894124ec91624e494724589453b3ca923b3432b2a583293b4ca923b44ecb2a48ec93b6ca923b648b72a388b522cca8e22c48ab2a388a922bca8e22b438b0d683890dfc35a0df41fb43581f942bd0d642b50ff45b90fd3f0d16e3f04f7b45b8f7943ed16e43e401747280153f3d1ca3f34f874728f85404d1ea404515b47a9191443d1ba443504746e9045265d1da26550434769041455d1da4754fc747d8fc53d8d1f63d8510747d910541ed1f641e50eb48390e902ed20e02e509f483909d418d20e41850bf42f91a5454d0be46250e742f90e51ddd16a1dd4fb745a8fb53e3d16a3e3509b46890993f4d1a23f44abf4798abd3d6d1e63d64faf4798fad2afd1722af514f45e8abd288d166288514b4578a2143fd16228850eb4558a213f1d15a288499745389953f0d1522654fbf4528995203d0fe203477743a877507ecfc607e4f7b3f081f93d8cfbe07e40bb3de80b9005cf6200563c32d683bf0d783bd6aecb2e6ae63bf00fa115888c9ee2a0a2218d6c28e0cd4ed72a48ed5814cd96814473f2a1873d86cca9e86c634b280a349885c9fe8d661530dda215838c36285460bf0dba0e1828c37282860ab2d2a0a969ec37682f4c9b0dc8c990e6c36a0e6474f1c3874d1d6c70e1d64cfb2498cf9084c92a08443d30db83d10f2c36e0f243c70db83c50f0c36e0f049732478971259c91e259496f247896d20ac71620a47531c387511d5c70e1d548db2a688d91e3c7121e344270dc8425237ca9a23748d72a688d5238ca9a23848e72a688e53c3ca9e3c34eff2a78efd3c1ca9e3c1423b08e9a79130c37613044bb0dd84b912fc37612f60430dda0418b8c29681c433f2a8833d0cccaa20cc43372a883353c0ca9e3c04f0b2a78f0988cce468b84db336ca231853c36e853606b2a8a0698eec28a0b563b702181250d0caa20d063b31df89d18ebc77a24187f98eac81222463a787480510cecaa20ce61ef1b2a1ed8e8c90a1fb639f2b68bd58e6c27a15f473f2478d6a1cf61b336ea1b18e5c9ce0b663932a6877a2746327143851e74561e70b682e2091a295874caa2879513f1f189d144dcd2a8745113048828e820510b33590f38c990f124fc9d62458a7e30c871e444893e44f913645b91da480910a39e8316218511329f83120c38e7a218920245b9111874c91629f865e874638f8c29201871e1c6441638b2cd8bd9874ce7608ca1d18e1d1321e963838a68ded8dfc1ae06d80518dec7f21fb8b2e2dc8bd547ccd923c58e3229f865e34591f239d6377095a2a98dce09e1c0636f86987018dace4e3928afd8d9ca362978ebd8d8d1da43c635f2bfa1aa3688e158d6c28e8d5c1220b5520b37c91ce4838a924828ecd41cd1ca41c635336ba34f3568e1d86dce3a2a486aa3668ecd428e1b6428634b36b8e258d1ce3a1aaa25d8d0c92a274622f2a8877a241a22d8cfc5ce8cecd9637c625b27da25985fcaa21b2a17d8cdc18e0146333245893d8cbc7661eb506746e9066121632b33691d68c9d1da46c624727ca2458c8ce262dc89d18c7cf3e8c6cda638763171c787a53dac01645a8f69896cd72896496b2478a8625a63130fe9a858c3c9ca0b5630b45b913d8c1db1a6a083de6a8511748391158c0cd5a3ad62fb2a48d928be62ff1afa2d58becc723358ed687891a98bdc57e42090c1891c91e89162f3260897e15f62ef24589da08c8d2229c8941888c91e888618f247a18d46dd1ba46d62eb26a89ce3875dff76a9dfe13c9cc58b9ca8a3ab49632ea8df11cfc73e25862e32a78f3e3698f0141bc91e2a18d7241b6247355a2458b7ddea2119b49896c91e2a1a2598b6c28e2a883320b882da06b82428a5506b43590698b5c3a215f62d3486a2cf46e90658b2c91e89651f337a859b16691f18b1e1d643162c38a68de9092c25a09280518afca863af62bb2048a618adca5a225459b47d91d1165c59627385998acce36345a2af1928e758aac2968a9c9f60b662a32458d1225061ef28d8a2687b629f048a0818a6cbc64746297045810a0146293364a1bd8a3c2f28a2c57a8a1c62e8a0d08689fd1f6428627b245871e24e627738ca1d9420d20e420627387891cd451d20e451899589bcdb236e8afd25ac9f625a50d343590d189ad21a448d1ba448626735c8a863ad605b36585ba81662632768a7e2458d1239d831225044ab15d857e07c84a9897c48e0b9625b0958969895c9e22e98df187dca921b1a1f5)) (q (ReplayFast.packedGroup 6 0x3c66772d783b999cc6da167666f3128afd99ac146326661b359a61940ed15240e66670ae9319998cb8282f59d701a837d61cd9d661c8aa20c983161ba93f1997ca02389457713f8506751457315d899215c665b27e8a0204942af0b282ad995c06e1caa0d205a6653017a03d993c0d603288d9832cb1e992a0ca30e48c32ff8b822308c91992c06a80f66479919c4a1449ced991c4e61389c218a0c5b68a0664331e8ed13b2cd923c88ec998fccee130663b23c88f65de66372ff8c5d074c8d607488e575adc9e75a85067d2660b02f82ca982663327c8a86355a2198f6cf168f6641b2a2a41998bc7de2cc80861d6661b280825688aa61a25b64d3275a4d198acb2a2ce8e15989c202050805193ece3a93e64972788ba6925662327d811609482d5987cce2840661b36b8296985ce220b7a6130218b321f78755733cbaa2e995dd6a7c3a21af9db969fda9e7489cce0f89a7d6a7e6120f583ee6a766136b583da771660f2a18a8a83d5daf73d83266ee5abf2cf8b463ac5a8b6af83f60f79a896afddae0f69abd982c07e04966071578206132660307181e223665ff007803e09865fb006803209865f74c18ba64b565f300d803a89b65ef4bd92d623d92dd7d4df467d48cb67d265eb9468bd582bca8635aa0ae88665e70e89dd5978d6965c8848e5b865df00f826d715e5de7159d0e1439c1d715c50a1419c55977deb2712851e73b65db06f8c91975c08a09b65d30268051973c0960278965972cade2ba8c91971cac632465c328688a996de21a96da22596fe0623ae4cf312f8cf633c8f0196ee226886820696dc09a09765b381aa5ae0d09192296878a23665af27282a2236a5ab2088051863c9ee863637f02280922594a179648a15453e36a3ae4a178df87ff964833e0ce82a21ff477738d8e7502cca16201880a451914e02c8775969ca5622165a324287f1967c78a06e88d9966c1960cf65972b98d81949e1b694aa525964c2fa0a68335963c4ea15e62ff0bea2fd962c6a60a0a56e0bc90924008329961ca8a3168eb9960e2ee08c8646123907d461cbba03e8f8e461657f8d190a286d657b0be8a6122bc80622b4f072958f058f7c2a28f7601b23e88061d9a01924fc8fa24f64c39308df18e0c9da8e0894195dce3630c8e7995bc28295b482b20a8a6195cc48e1a9864a7ae6517068a5160ca64d329a871e934656f1a9a05995ad0fe48065673958f0d958c94241fd07e149655f8318f9d0abc1fe0ab655b2b68d81955cba64686553026a0f58faca6a201a38632da3e9953ca6a25047c31f887c2274654b2dc8b6e274654723ea1c9950e51a8da653f29a885e4438941946cb2e9465017405866994ec1be0cc46e32a88a9e1b865373488a6a8b065331c7a3318e3e38e866652f3648d965ba652b425922141fe30a41f65271aaa0598a0c27a12386aa366a3468a0857986ed04e106427338c86b6879a1ba3b3426709c802209965233448de9947c9d68fa517731c8ed5203d176203651b2ca8eb144dce3244d651790788b1944ce3a1ac8ecd943d156814650b021a0f5941c71629862af34aa2ad940c71e7e264ff2daa23593ec6b290564f72ff8afd8abce368ab64f345390e21ca64ef0e390e640864eb3218c822bf64e7889a21a3ab8252938cb3e1d564df36585ba37b64db0658331935c78e27464d324e910e21864cf24ea4cb8a68de1931cde2930cfc247864bf1c6889592ecada35e64b72d1874d42bc62e42b920592cc81a22564af33a8d7992ac5ba37a64a71de88d5928c2960b8649f87491a5926cc428da8ead925d1568d8a0c1924c1220b4648f3688cf9859c9a6859648b2968891921cb461d664831d9a09591fc1ba014647b1d68b3e224647703283d191ccbb28cf646f9098ebd91acda6389646786c8bd9918cf3e391a45f3698efd916c21603782d18c3c9a28c36457366a3d5914cb4e83d644f27382e1912c28e0b864471c687f5910cda212f643f1fb871a8cc643b1c68cfe886643727188e590cc6ca0cd61cb1c78a6a872a3318b0e2c2250642f024875590ac2a636f86ca16764272958895908cdbe1b28f0d907d1223ff641b8da8a61905cc723b464132648de9903c8162bf44b336d84b233e640b1d087ed901d212875a1e547cc9ea17a91f1900ce323648ec93efc9161fe87f21d8871a3ef8bc624e63ff00f825d44cc7b244c8939084c29e08448cf82288ce20a633b174a3398fec77a23663f78da8eb58fcc81a22263ef021875146ec2aa46e63eb1c7a332215910f44391398e1ca6a1c7a3868cc4f733dc91bd8f9c7a687188558f8c2020cc63df0a680518f6cd928f5ce323b363d31b4833d084c4ae08463cf2d187558f2e29a24e63c720488d5362cc7622c4d7f3628aca35f63272c4a03d8bfc29a0844f6b3da914d8becdbe3c062132cc8755879ca7e38d864e39d60c38308de1867cba61ec61433918f01830c98a1e960b73918efd825c80622a607f0268755815c812236603b31c86be3b5601b) (ReplayFast.packedGroup 6 0x2678a619e4c9da27897859e3cbc68a8647f06ca47d9e2e1c245267872d283991b1e7861ad86c658767875ca86ae596650f94391f99e0cb3a35d677f1e288e59dece463ae67772a6877a84463cb2ec8a6a1c7a3c99dccb3e954676f1de8e7d92acd9692a676b2cea76798da56631765972b1a5959afd1ea0b556b319f8c761c08cd646d90cd550c68e1a096b154be6be54b95419d8c6563458e759d7c7028b18e719d6cc769d58f72334675731d88ad8cae32a37c67533458c3239c5e4b7c49e4a1839ea95a0d6823458d1259d56835a08d225d7674f1c48922274674b2a7891e2a18e4604f674705f818a01463bb27d82468ee63cb276a3c99d0df427d9884e6de673f26689b60b5673b26689b60b66397269a395036c29203667370dd836e168673326c892684585a17d8c2967d882e154bc68254b672f1fe87ee2cca0f59cad21289f862d9c9c91629a8fc59c8c8ae041cf72335410304080020414de7379897e37d671f23e8ba687263cb8f28df51ecc8fa1ec671b241a3f91ecca6a1c789ea8958ba647491de2f18be68cc82b61ec671729aa53154bc67a1a1952d95dca7695d6547275a545872c9d68726387275a385472cb2a472670327aa7019c4c34a60866b31a4a6b181bc6c681b502f2cb902d987c4de987603b366a0398cec29a0cc45771438575483cf1a4834f7b27aa339246c91a3de41fb24681f93d8c91a3d8670b3c9a7099beca9e9be4a1f2d18a1d18ace3218a670f2daa1710abc0be0ab64330a9a4310e1c35a0e1473f27b873d9c2ce3a1a18ecf3648ecd96ac8e2237878a96a670746d8cd9844c91e84448cf298814a23340c703187be1e3670336585d237b66ff0a382e2874a2959bec9221c48a0236989d19bdc64295d66f37c49b622139f059bbcd5a3ac5d83760a6ee140851674966ef7c49fc21429d3d7d8c9a61685d837d89d8213e9fc1873cd2a87389419bad212875a1998c1cd1280a5b1b8c19b1a0fe83f674a66e71c38af22b389f6259a21a0958d799b8c2ca2745e1b7159c7a1359c3575dca5e3ae5b1b6c69e1a0f69d7597de5f64bd66db2a789221c4a6ab36fa6a9940c8ee94066c327c89659abca02248871236ba6ab0a589d19a9c2a616961df2bfa1de4c192ca3ca93163698a9e4b289221c4a69228089d20a39ecd9a4d23a85dc3524965f2b3568a028c75ecf85d9259754df2a75484d67b361df3ce92c939fc1b220888d9300e6363178c023bf4a1f257875918acf1e877462718a8a1e1894e7339c8a0e39f475f0248b3e1d753270e8932586ecc222bf61770d29269457c35e4575a430d2957d67cc30e4ce53470d4934567bcb760f1585701a985566dd27649ca2955fcd7f266d98d167ad01e3e380f166dd8020fd9999651c0fa64bcf8e40759032908a263af98a32a78f4d621c06a04b98579ae838d608c3464eb58132dd83d15c2cf523ad56239aa9555467cb1a46754c72dd80c20f4549b2fc841911ee6c226f8a9e2708aa211e86da58894c6661843a52698da60485a5588caa22a7847a1b684ce26e89be270899e58b962210b843a111844a64b98da61599ee04c8bf201a841a415a0c62c7838d531caa2588a6da2a78aa255586ae5c2447b9a084791b7c49e85d838d11ec6de9b089be270847a16994c666198da604c3f20fb99ea9b498111b7e6c22a78aa21b7847a531949b66198da0f583f20fb982111ec47a10a843e11094c666d998664b86f226f899e26e89c2615813267b8bf266d84ce5269962183866242c841d526c9be26789ba270985666d8a42289853a14d8ebe628831a52654c72a78aa258894c69a9a6ad61ecb820f150bb31e964d19ac66a0598fa642e565f2fd846286e40cb03283c1531d4c6588e69258854c72a78aa29ab95321b1970911ec47a5978a9a2a78c963978f4e640988669099e2071987a0c5994631e8c7253159472a68a9e5328c7653b59032a799025f38a9e3cd976d640cf1a3c79761597ce5e2a78f4e6408a9e597590362199e2071987a0c594353d0cc6e591447b3d0a68211e8e5e2a78f4e67f965f58b8f363c7965d3d0e68211e99b63d0a6c161ccbee30e4f433978a9a2a78c9667c846e64b842a10d98da67b8e6a39999f667f8f426618e060fc99e911eca9a2a7990211e8466325994610c98719b6c6b21b1953181bc69e1b0960d640e6ae588ca9e2a89902588869e54359032a78aa21a0868654658e7229a06d608e6da64057f35fc83fa0fb98e55fcd8220fc97f19b7c0c20f266db0f183c22dd80c260866d703083c19b4c0c29b3cb760f2558b31c8c6e56255935648c7a57966cb02a80f19b1c79224366c35728aa29ad95019afc69e1a4868654866bb95781659adc34a50566b31b086aa54c66af2a78aa258695121ad963599dc0ae99d66ab1a997099a9c6ae1ac95559a8c0c29a7cb820f2669b119813610666973ca8f365f666932a78aa29a3c69a1a5867e550668b02b83bd9a1c0b611da6759a0ca9e2a886d999fca9a2a78c9599ec2c2))) (q (q (ReplayFast.packedGroup 6 0x53394de1e48dc62f89f267d78eee50d9f5a31d94c28f294b6931ca8a0648c5aa2363cb27888fa94c9f4608581e60b453932a18a8a53394b6348a3c9310c4b23108ebd4e3d3924e362bf17785f217d93498a8c9fe09480a116ac3760db85a947ee8723ef834a47e94ce276a8da51885c6537a6b63658baa8cf91ce4209b1650d51fba36946217191fa1a0813e896944a18ea56e42090c21c051fb0d294753efc34a52a4af72eaa859221cbaa33543a735ca2bd04fe5225daa5222a583a604f891634489da47ea8b25d88fbe5af82823658886240890a5d397321d98ba693148872768d1229b8af65cc8ba62214af72768d1229b812227f8af53efc3a647ea5225d8813e344a8b2a3697322e98dc63d589da29b970287992028c2a2a20648be20c39ba52bdcfbe2e48de20b491d2085a78d221cde293391d21c68bc6875a8be8a8831239c413f94891fa5d583a6371813e2218dc63d5a5222f8a8ce5d89cce7d74887a2c8dc60e9813e3d5a5228dd8be259e9762733865ea1d413f242a18e0948256888a5a204f8b2e2bd413f27d8a82247a18e1cc812222182461fb89ba848813e206a89d9d4e83e474a1d69d443a7a2da5220e993aea2c97425d58a7e34489da5d8a0c25cc812227fa8e25af8d960b482168a8912e2f19116474962e378a7f22e4a3ae5d368e33449762830a8df5cca8db0a5a29da35c15a0c751fba2da5229c493290e9e5220e9a8b25d0967a1978d165d8a75247e9156a34e83e57262d79fc962d43fe3ba01449778b591cd0e9e8b29c4a5225d097628dda8ce57296be5c082822ea92c64af8a7e0ba8a961938e361a983a695da4728cf91ee480973225d8ff243f832a2008806065a71a5d362d7420962e6c5c2821aea2d50e9ce360a0864e0ba8d961a9a28a1268a7e47391d23fc9082427a1d60ca857e18ca1e639e83a20e98bf204d841a3439b15a33d6be17395c9a32c8f6a31c766a30c1a231da861022c08a09868bf309819222368bb23da32da2dc346a2ce5225236057240a055a2bc6ae58d68ab2e98bb257368a70a08329a14c5e6a1468a38338895362c766362680729ba805a27c90a1cc888994cc8fa94c6843122839e1686523880a84192bc9da9486203880834a518868e171834a92b87029eec64251d64af0d294160a0868e1718d96430908215f83a250d6473278a471880e4aea1ca3760d2a20286b89fe53394aa344941651d85f22ec8682190a859880e7ba533a1c229b8d1247ea20251d689b01783895c6d4da52c871e52f570f5c3971a5c4647b91e8889a25c24e0b467bb085a7ba5336893344a201582c696582688f2048902224688b2c4838da21c9ca0b86883403838d9fbc84e4cc637f2c9838d47ac71e9fba481028c74247aa37e97380a1920c8ee92067bb29ba7b9a14cbb237965a31cc812296864afa14834a92b94e5a1ec8f6335686f2788ba61d98916930685b8dc8de592bc6563458dc63d5a85a35fa4ada16e85aa1b86560d2a87253789f6371a87aa1fe2221cc8122242a379a1ecdc63d58be2733a87719c9fb9a1cc34e0d29339a1bc34a52d686b29ba20192bc6727f348872958a32888873292b8b3a2216867194947da18ccd63dc88b1904c982904685f22f89d1a16e8520d285de51d94e61a0864238d8a76a15e2c69d8615b259a15a88968530d29449215ca7639e8a1a215684f03389d137dcba6278915637d898a89560c323ea0c1a12c34e4ce684730c94dda10c34a539683f179a81956fcbaa2e995bd9fbe7eea0f60c329a871e2e9a0c1a0fc9da29a8939a0ecdc28ec683717c85c656b68332cf874d830c9e2830682f1b38f018b1e2c61c0682b1de89069cb682717c8701a08cd6e3538afda07c71e7d04bd386c8bd1933c9da933631723ea315830c93a44e8bc62f991d2830681b2ea8de5a05e3621e968137e2884e6e061231c4a12194cca6a2e9a5328e18bc626291d2895680f2cf8b2a1fa643b3e68f8137dd1568d88df690e87a55c6c71e5c6680b36f8efda01c2268734deb36585c637a68032ca8bd19ffc8069c955431a79541862d15e02ba1899fecd1239d6077241a0759fdcba623e8cd59fcc8f2068a755907c8f2068832a907a7559fbd12244e4d7b201911643a8987261a0952bdcaf635e67eb9fa86961a0961d9fad7029f9c6ae58b67e3023a78592ecac292e67df7c6851274b66479919d167a584ee71767db0f487862e088e59eccac29ec67d72b38ade2f462c39528bd136dc9da8b04597169859636da115914c09e914671f0ae82c29c753931c79391452c99645267d36af874d9f3cd9238e86b648265eb86ca5e99f2c0960e667c71f98be1981e60615467c33708db681867bf0f083c6034a185282c15210948631e0a111216c85a28288619c1c9a626a85a147fe70647f62131f3a2119eec9da8a867b72cf8c0631767b32b58c5d9ebce6a80767ab33a8e599e9c0ee0b15d277d59d260fd9ad90a7c596169829e84567a32d1a79f024a0f59e6cdbe3c26797) (ReplayFast.packedGroup 6 0x9d469030518425a3fc082a3ecb360e668f724a891e09b66bf27d82529af68f333b84bd9f2c54a9f268ef02aa8eb01680f98b2c9f68b240a327b80a1751dd467439ec613e9eb1751e8ea75184d67c668eb13484e274b68e712385b276868e30e88485a37ca0238768db019831a05968cf04b816da31c0c204968c370884f674b64d7861a4d59bbc66e9bb68bf2a18e463ab5cb772d9f6e1419d8da2dc20209768b32478926361687f1a69175a06c6d2a065b1736585ce6c5687736f8f0da14cdbe1098c1a3bf626b272833122dced689a88b5a06c28e0cf67eb0168b06213a7cf1e787299eddc5e71e851670862db8b682fa9bf61bf25fa1bd0aac2aa167529b4a6a7570a58dae9cd67172f38bca88d51d735789f247566f723ca75554bd54254b633b3cda6f5472c9fa472486b21aa7b5307c9d69c54a130bea339282cc1e28240b328480b18fac8f68fa64e72a1a4e596bc29a96b513327591319bdca769bd643790d8f099dbcbca38566b72058c21419ccee3614fff4198ffd97ce62e021875a2d18e2194ccbca1df87e9949cb4a36165232f28e25941ce6e1408e79932ce3239e64c324a892613064ab1e188d9924c5ca46255c756181a2571622b27ca2298f2cdae1548e1a3878b3626a89fa89485a1347cd1e3da62bb241a76d867c71e86756a31ab96a18a6c81a0555d9b248a505757c5f2a064ffb2e98cc53a7c902363c81223749773168ebd226cd2292a454324a892613242132a6a2b904fcdc604f8d8e94885423fe8792084889a03792ca4b0967a5728bb2179819225d82ca5239d5e2a291a62068be27d79b6e0c59f0e3a781e6224497757285e62ec948e25d9d5f5d590f7348a2ee8a68de525dd5ca2ec92c24b287922a28dc627da22a2598cfe3528d6a1c689761d887665d389028f1a4ea3d48be275749772788de643d87a9226cd8e084967a3fe889a5d58d2225da85257249773639756084a3ca59e489b2268d8e25d489b226a5216c3db0e75983da7824213363821225dd6be25d8ff9084c13e94885428968ffa1e48a8a363a4924b081da079811691e8716296881a766a2960b38211924e52204f8ffa1508d8e5d88ba692488ea240974e3fe876636397622e9a8b1924d7620b4824e89687922a2819291e88125d388f6a31962d90fe4ca25063cb4748bc68bb948d3fec5429ad890a94889fe0488ffa3638a96928a3ca5af97625d5828229ca49208595ca27689163658baa90f6493924a52190fc5ce9e3a4c247487622f1a43d766e4a286b81160428242014881a060a4793fee5221508dc627da87e9ad454336385425d04df7928a1ae037821695145439498df6363854259e97625d58d228304df736397429499d9a04f8d8e948a5f227d8a8652397625af82ea23e85ba37d8ffa46ca53258b66db2f89f5d94ccd962788ba637c91ce42082821ae832a15f84769fd5d9b363974204fa5229498d8e97c9d9a27895ca5db85e62eca7ce5c062d71e189d1766c13e2a1a5220a589f69498792278a622363a5f22478dc62a78e4636fa6da4b095ca52389d2a2a85e60ba87625d88be223e8df6447a2d65d3878a1e19d9a4778be61eb87a6037871a8eea21a0148d4a35a88228188afe93a84223085d9b23e95ca17989f637d91b23fe92c2278891ea14a53233f899288982460148822298814e9fd962e9fa83ca0ca847611b9d9997ce25a59e65332ec85e637c6527363a5325db854259ea5f25af8282949970197ce522363a8dd962e54a2f5653702687ed94cc54236397425cc967a523a5325af8d9616ea58a5d589da08ca535962cd8e04fa5221509742523a5325d896be0a082ea048967a4b092ca2a1a3ba1cfa2a297c80529d297021a9a58a06581ea241a87597cc2822a7962e1aea41e5d381ba9c68292218881e97c68b3a30962da27c7ce07a6533a36a521757dba60c39cad6e5ce3a3fc454304f8d8e948a89e150948d25dd5ca3658d8e91c85ce25d45435d0a25a5d5871e1e48dc615082d257280de0458bb21d497622f888fa9519fe20c381de6e545435d0a25a5d5871e2788792371821609387525d88ba623ea54694c95ca2f883ee7f89d5e15081e27e383166e5689f363a6b65d895ca363a52204889fe92896be365813e896975627685ce25da78da1dd74ea16e41e58b678f2eaa33d9c7c28a09082d59adcd8e5cc65a3088894159dc22259d656f009804a09765239c4a3c91ece71e1ec64cf204a59d913cb3e83d63cb363948d566d59a4d585e64db559b17a85fa566560b025826d287c09a287468f1a396097d6c9a22365393269a44d482c2961b551fb259a3ce8894d8f9ad834a36385f247e8bb227894ea9f394753fccd924824d8f0d2a87204f8a9e17c91fa2ec89e2496925251d94de0bc86827d6944a18e93922bd870233f8d2243090ca5338ff242091568d8891e27da56e895a21a8898df65188d8e264898a1c6809a09188ea23d8296274832a1ea94c21e2819603780529d281e97d6c13e2eca25a)) (q (ReplayFast.packedGroup 6 0x48890d2496863e49daab316f8701aabc6863b46aab0a3a6f93b4ce3a31b8ed1aa9c6ca88c6aa32778656a016a7327c8d6625b5e1b35989f6a9c5d2f7159e1a13684ee74b674f36b8aa20a9a74d75dca3675d6a9f596867e5ca65439508eb9aa6ca8688650bf42f905daa5cdae36f8f5131fcbee31f6a63142a899040c7a2040480f1d9876a20364072a3880643aaa618f6cf168f68d1290162a7095a2a5aa4d1a65926a8faa39c5e0b09a5daa3c2ba0ad9ac5aa2c3a276e6a8706fa22e2968339aa0ca8a0846a7f1b48a1587cc6aa366a1f286d6a7b48691229206a772e98ff1a82cd563ad65c30999c7d3b2c76623d8c6e9708ec9a6fc21e29ca9bd353cd4ea82655722f8c9594ac69a95561f394a827a123a1f1a9cc25625b67f7026a2113dcc76623b8c769fd8f728256a6f095aa01a9ae4b61d3aa672cc8e19a98d102217656b95aa575a97c28e1b4833584ce13299464d783ca4d595ec92a95e6a5b36b89d141fcd2241f50a33668e3a8d190a23b65dd37749cbe13c9da1a95dcbe13b9da1a92ca6ea926a5392883c5924c27a924656f420a05d6c4ca86247a632355a246386a1921c38b32026a56e26f8daa368a8b62bfa36a6c46a4f2b68dc2845859d960cd2216ea58141fe2ee191823241f65d3048a29ea5c82d20a2a5d17aadeaa32d9ea5373d11e373a8152c3c0622c3671736989fa9c58e25a92c9d62506a479f79a91a5ac90a22464ff369a96a93f8f01a90ca9e61ea7be293a45d765c3a21a89d961839dd98a1e28615c6a3f0f1987a36ea0b5a8ec3c603283c22b7801a1ff5d9b429908a15c4303011804e0c09d99a8dc0ee088a1c92f7cada2f74fd73f582c587fc67a87f628f123a28d6c4db123ab65031e4a8329406943137a94140ec8768844bc332e8dd61e883fa2f04fbb2d683e602d845e40e4c7f3298b5e22981aa31f90be3ee6a3327da21990bc79221da42da8bca9e3d464e3021a4e191acf3e91a6a2b3ce813da89c5f25676a230d49449a87e432297a421a86e3de2746a1736b8a028d2a0923876a1338e8ed10ffc3a20ff506b41a9129a83d08a8bc6a0b39284b1a81c2228cc65a327ea31990dca729684f073c1a435a80cd6688a69ff092a225a7eca8629869f7280a2d9a7ccdaa368a061a7bcd668b269eb9528bd9873ca6e275a1cd8e4c9fa8e469e70a2a1f9a78ca5a28d890a1ce818e222646f2a28c5a91b69df27e87f9962cb3696267cb2d2a7c99f3c9d21f182e12c3cb0e9f34ccf30c8ccd2ace0d6413a0b22ac9165a76c9ba26889ca26ba54a1f18bd9a75de62779845e6fe5e7f79f845e7835ccba759cca0fa9b0da75c37a0fd9b0d40ec3ba40e8bb5a74cb2a31769cf7f29e6e1189df1a72cd2236d629329b8d128a46203397a201419cdae280a34a3878b2e41969c731d8485a70c28a090a1f9a6fcd2217a8db5a6ec67a39d5ef71359ef5a6dcbf284355832fc813205d9ab2106556f249a11555ac28e0cc550f543958234a9569543cd16348956d542c68e543952219f9509543c67a1a2950da6cc79e99566ab2a7a6a95ddc292476468f1a0868d5d6c84e99556835a097765d68d2a59f689b2c8a899a6bd61a54486a658369ab0a5828e1b369a72dba54a1f5875a27c8be185bcbda2f58dae85b604fa69a04e7e68c9e7e769a77e89fb232e9fbda68c1c60cc697727c8a86a5d699f7c79d4a0f59df18f8c28e0b8a6fe073a3e19ebc2fe0cc602b9eba029374e99e3778dd27ed699f7f38dd67ee67df0fb83e273067b777883d674d64ef01ea4ee1ca65eb391a5e9146e7b6146a7dd44cc51673b44eb13a9d4541cd072137850a73c507374584f27a546df1c79131002c00a415841e00180121b7400b8319072002699b2c7a649a65cdae16769930a5859da63e1ea8b8807e09b698b2b08b763618e21945c766945672b123a72a86d59fb67ea7be780698738d864e0bb862d905ce32905698385f8a5e90c50af03583c939dce3642b8e75a5ec3a2a5e870185ee2e287a82962808da63918f3e8c7a45e8d28d3e354853e2da8afe85e85a1a5fc3a2a5ed0c24208571a5dceb63868e1e2dba369a5cc292044a081a5be1a686d64f32ca8e198cdc1868cd5b971ac9b951c1c70693c4b0b32d8b09843e10e459696b3698f09a59ceee32548272098c22297815586ec9222498a4a293a1b9a58d7625db8f1a5da695f2cc8759a47cbf29a6679f2cca79da46e91ea45a91a3c8976da56c132a55cbf210769532dda94f0f383d203489d1a52c51e43562033cca201a51cca661c69433388365a4fc13683881aa3ed9059a4ecb120e269370f58389a4cca5e0d0692f27fa12201481121fb68979648a168a5a895a4ac29206d83318fcc12227f8a821cca18e242a2a21fb824684881828fc5c5b716850613b9eb5716dc7e1359c5908dc1ee08d69276c0879e7e5692320788e5a47d7665f18f2a5f5691b5d8a9173c98f3a5f3691312383a2769690f12ea15208282d5a42c2020c069079eca1719d4cf2e1978d16) (ReplayFast.packedGroup 6 0xa3d400f64986760e797de24489b226d823e6248ab6168991e159a942338a61e07c800e07d83be2d78b661cb8b6265089323f090aa18c8e3634ca0fa653472f1cb88362128d3a34d8e363728dda4524ab7249892a14ba11508fc2ba0c3893608f456f249892a14ca1150d9c38203f993201e901e3e383d640c97f903fd022454901e3e383d60de891e24a80fe611806a2ad856e67597fa02b99ea03c836662459d7249891e98b993a2d699d664d902a1e48bba2ef8cc232e8dc6375994e64f994a3a5a78140aca4a2478a2a40a59d724787d21d48b0b21c845515bd01e3e380fe6118ab6408915200083d6247856e67597fa98b87d28fb993a921875a21c8b5a6528ac22b1993e3758b0a2ed994e327a0ee65059d701a83d640cc0ae99e456f03f984601a83d615b8ab7021809a5fe989202b99e915bd93640891524078f8e292891e28a856e64e8b5a2ad879240ae47a1d44ab72ee8cba112993d15bc91e98ba95e5fe879202b80f903fd022454901e3e383d624780922ad993615b993a98ba95e5fe879201780ae0b080fd2adc092247903a21d993a9e887522d6994a1e48dd62ef456f247875e64f80922d68cba2ee8bb61e48dd692199490e0c3d60e083d62478ab5000c3d60e7891e26c89b616983b2000902a404856e2adcb262c7993264f875e675984515bc00240c909a40a901226c89b60e785a60ec992a15b83d6247892aa4d805601c98921bb85fe0d9c2b2098400326c89b60e785a60ec992a15b83d624783663f8900e000a3c20ef993a2a9a93601e805e64ca62e5fe40030f5891e00080aea4da93a5fe8b260edd93a98b99310ecc4ce135a4c2647436764a856e0f583660eda68a11c97fa073987d0d9d92a15b89b226d839e16983d62adaace6478366840800e0ec867e1ab8a5226d83365496acf26c89b60e785a61504f473bb8f45ab2d89e0af98059e5c99a9e559eb0f6805e14182be67aa935ab0ca8222444a70a584a589ec8a69a190363ed81a97bdc50a7bd5fff2139a0153dc5f217194f5751cb3aa2c55a317b95a170dcac22b18c8d6eac8466825b9b275a2796dadb6a6e69fea2119ffd6e8ca9a26b88ca2985b7329288d56dadb6a80488426ea5b6b20f884e6e851336da91326dc45771b3a80a1b6451b1469c3615d9c261429c8d41cd73e1c7975d13ac4ea41c9d456d9c296168513320f9b6513ac4ea44c6157323a1828555c37146857613e850270d6aaf017837e64b80fda98cf6e30f4aab2aa841d414cbf6118a676414841931fc0b611d812e31f6a073d48f4e3818ebda6bc206098694f93aa461405d0160e3693f11ba93da31d50aa6b619f23ea19d2bdcf3a2bd63eb1d9a3e99b2c05a9b250a31aa90a1a1fc9dea81684b2c7a1259f5cf2aa1f673324aa73190dc3eea986403277a435435c5124354f173c5a4019d8c082a3151d72a091d502cc70a02c4c432a28c41867c9da867643f276a43d2bdc5f22bd4d7b2a38d799d6c8f29d6672323ca7218fac9d68fa64e727da4e5221cf3a221673326da731947cf329d862bf29aa51d757cf3a757489b27688998abca6e8ab559b8af95991b8c6e2a5360f3034a0f19b9cdaa2dda65d9b0c28e9888a15436cbf204c90da43890e6413919a3ea841e30f864e05d669397da55ea6665f701a884605b65ef14ca5cb0839a79905c4c68225cbf74883ea72f632f32f8ca67da40470dc801e01181461ff63070ad9c79802cb1e99445970a985957f8c2ba17f53474d19ecf9c4a84a52353474ff93465535d2f2b2a39d4b7cf361a6a4154b5c26e014829246943030c092b13b2d11e4858ec94a5c122821528b04887f54a1cbae8cb4d772a0a6c12becbb27714af32bca8910c0d2ca0c0925a0d4923a0d2911249a4af3166a4ad2b7c9fe9aa4acf3caaaad0c0dece4c18d760c08a861c38ade27da21a33f8966085a25a7b392ca2b3a7d697d92969b985deab18de64a891d22bad07a45e4adf9a492c92b3caea2bc8afa2b78ace74b43034bd830297b890e8c19ece9f592de8028c764b5870e2e99fe24a1871e4a2600b7b3a5ee243a7d64b58ba6972a0090c0d25a35d8a8a4b2a3067b3a7d64b78aea2bc8afa2b78ace18fa5f697b92f6877a6e62a78e460c0aac24a885c65ac92919b9caf22be8ace2ba8ade4bda1de4b793163228f5231ba0258c1dece4c14d777b393062bc8afa2b38aea2b79ece4b28f569b992f68778d769f5a5f64c3a3064b966e74bd9ece4c18af22be8ace2ba8ade8779ece9f5aaca9b9a5f648e85f67d76acb2bc8afa2b38aea2b7a1de7b3a7d6243a5ee97da00d95ace362a3880695a66e72a0a6e5ab1c9221c489f69aa6ac32ba8ade324aa1daafc6caa4cc2a60cf68c31b2a17e0a9a9319d3e74e4a85d2f87792f5715dd2e71584de13ca8c144cdd46aae913241c6abb751850241c6ab7193a5757b3dece4b261772978ead7b3dece85daabaaad92f5aaec6864c5aaaa48e6ab785d923a2a88aea2bc8afa2b78aceaaaa6ae87793164a8a1b6)))) (q (q (q (ReplayFast.packedGroup 6 0x19f8e4619c89321958e5212fa1fe585468f1a3868a587468f1a3867651495222ee83524de4bbb297a3592d9c096a3e4b573948a020a5a1a22afe11a0b6493324c8abe2d54b633bd8ede7e14b573918b092d4c45e11b9ded2c2c34a55e4abf2af8e465c94abf24c8e52297a43212f8e4621286722af848e5b94abf297a43239196e63958e4638b85ae19ea25e7ae90a63bd908a7b085725958ab711d84626f6a90278d4aaf42790c124cce4653949232938a9e0a58a028d2a716952aa15244c3f6730484b18ea86520dc65a19094411d7c92a55b472f30c91fe8ce46f716b86421b9c48e7a546af62283da62343830e09ffe686466b26c89b616745ff62c9a3624d9a0915bce6a68b4543292891e28aa45247087ce22443bf9cea7610ede13652643b301a8066622438b24789ae266a44ea0c80861fe43832109ba90decb220e343673f382350d7c3e2414435b39a98050aec2e20ae426b26d899a0b841030b88269000c002630844264f843a6498a4e28a9922040994a3af8e6a0d686f2575435b00098c210e9926110993e040994a39a9922140835a5fe843e611805a0da8a4a26c89b626683e20fe98fa64ea14e2dd8b3661fa1ba04ba2522f58e1e67b83ca006839a0d7992a16786e614d866a0c698910d7ceee9c68c95040d9220d697fa00098c210f9846016843a64989b6266a7ca62482de13f831a0af93224c6853a0f883fa64798fa64e82368538fd261f8fa2040435b0738002630835e9f2994a64880820da8a522938a4a248891e24a8a2a10f843a11081566498ebe64f80521408e6a030835a63e993e611992200098c229289b226d8a2a64c8896213968a14d85a264785665b5435f61f992200098c2020836a2948a4a248891e24a89b226d989210f843a1109846055992664f812e019831a01480a603098fa0d783669e1853a168991e15981ee501924200583e63e7993a05da62e21399310d9d93e6498a4e2478a2a6528ebe39a942253683e624d83b50d6e45247087d222442bb247892a098423f021a44d040c12ea36408b2da8089000c00264840ff248892a0db80c20148a5229281da0738155022c9262488b2a93d400303f99261bc800263e808a650a6a25fe8b820db892624889ae26c899a0408bfe2bf8b2a2ce8b3e64e994a38899321fd8dd61e79739040c9ae29281020de80fe9808455040c00263e808a650a6a25fe83ee2e080fe6498a4e28a810265386f607c993e3ae8e6657541f32ff8c91040c00263e808a650a6a25fe83ee2e080fe649837a3258c923bb8bfe64a86e629489b6115958656da9a21ab94f9022c00263e808a853a0be64e8b520fc81d664d8cae07382b9022c08a31880fe649800263e8a4a26b987e23981f264e8b769b797fa0fb810107cc9ae2928c62239987e02280fe64983f2040c6f2571408b26b8a4a31881f204083825fe83ee0d983825fe83ee318800263e8a4e022993a67ba42253c94fe31d9505022c3825fe83ee017810203f9926022835a2c48b560aea93a40386f208f43830408c6203f992600098fa293a6de9b58b7664e83f20d9a4221bc94f90d9d5ea5658c76580423f2d58c62293892624a89b208f8f0e0e0962a4a095123198abe1b2960e1328366586438331889b22938f0e249892a31a8c764ae95462af86ca5ae84ca5be8367126991d0aec08a5fe805ea4e90224548b1203f837a2478bb62ee8dd61e487a21e7994a64d9932921a4b60248b0908fd6365d48c765dc41033188a4a26b810207cc8e607588d5040c0fe649810264e83f207c86f256141f3040993a31e8c720fc95e5040c00263e8b769b797fa0fb958a56440ff111808a611806a07c97fa0fb80fe64ea93a4078f8e64e97fa0ae987e0b08102075993503fc1f25fe83ee611806a03f808a00098fa853987e02a812e08f82bb0b0a6c908fc35a3df8f82404838aa268aae6528f5a14c854664781ee62441f300098fa030823e00098fa03f80c20db8a52292892224a81f2151807e01482ba85381550aed94a26c899a64e8e2237595f507cd846624a73a0c3a66503fc0fe62482ba03fa73a00098fa07c97fa030808a4d2823f0fca6ce64e41f303f989202289b626680de0fb82be0b7934903fc91e09989b6266892a09b807e0b8408b24984ce14184d6624a11a647400f3a99d45000c39e00084ce9cc83b1000c3d624783824078f8e0008b262c78b222c4993264f994a64e875e98b98465fe806a02b80fa03c87920af8a1e6244003249892a000856215984ca647400300098460038446649400f00098460e0901a42683d6247892a1bc823e17f98920ac8089000c38203f993201e901e40691c64268fd24038fe283580020f5836600381f264783be158891e1bc823e17f98920ac807ea6b43bf0f580020e0900e8358fe240780fe64c807a0d9901a3f491c600381f2150991d08fc6f27f841f30c585660e789b226d848a1689405003d0e2649800e652856e64781f262482ba07dc30e08d41f301f8546) (ReplayFast.packedGroup 6 0x4c891e91495225fb982601a816e3e78faa8318f6e42d5523073891e914800207581c6543950604c805a05b8f9e3eaa0c63e18f6e54894f28538b3262f874e95480ae1e4953762282b603d54f363787fa53c98e1548c1d6073891e42d9a1a2c0991285387fa68994f31e894f12c0c0ae0f680fa80f87922c0874d42dcb1ea1290b60e3550f000891e9148456541c132247a452913a8329dc838a00980561e482d6853808a05b8f9e3e58f86413914a4b6982a63a80ae0f680f94b6cbf61188419452d7f662382b60c393313efc1ce07589d2452981a68081c62928a2a22287ee3ef977a1e79a165e681ce07581c62928a2a22287ee4b654ff04c83da41452db075a14e64281ce60692da2daa38a63783da57852db29288d6687979231d963d3efc1ce07589d2452981a68094fe1fb8196247838221392da54197323ef963a5e0a75a11286fa66f55078288002247879e1c79a164b8a14e022990a687846259252db5e2871e5ed514b27494fe07181d62928a2a22281ce1fb94f254198161e89a06452838223b88fa5ea92ee02288d5452c1ce60587a268181c60758a4a28a888a5e6a63a5d092da5e488d606f963e022955e682869632f99e64529a11541c1d607381c62928a2a22288421e68796607979a07181d62928a2a22281ce98e97424b6979223581be58f808a55798261a58cbe603914a60c54ff07181d62928a2a22281ce1fb98625f8985e1e694f35e2973298e97823efc1be3ef9559510cd3e33e5423316823d4fbca8a22453e7016a1894ead62e5938f3a594539b27c87594dec4b633e534b58b964e4c8cf3659552bb3bb8f4d4a6cdae1b4528327c89d1490ca828ea514b3bb86d9429cb362f54fc327e87ed394cb8261e83ca035a16d372e5b60994d3b146a11a13a4c6b7e19eca1879e6d2d5c6a20e8a2852adc19222446f7957816d1b9dd321369d111a3cdca1bd8fc23948e4619c86e64298ab61a3856212f8ee2193848e7ae86a21588a5e8d6a8c51a3cc6a2ad8ee21b9868e2d596bd2adcc6a1b9868e2ad929a34e96bd2add0a631a86e6391867237286f63f0864e1a38e5215884be4528a02369828e1588a5e8d68e562938a9e3bd8ab5452c6f63f08e5215884be3918672429868e55386ce95c4d3b2a78d39244c9126a446e71b9868e297914947fcc325d846e7394856212f8dca1bd8fc23918672429868e19386e64eb4c6b1a3967a47f8c6a1a38e5229784be158914947fcc6a391867237286f63f0864e1a38a5e452848e1b99e9616e93b5471c23208793a9452d34690c96bd3bcc01e8ff4c6b4718a323918e5231aa11a27d90a619c8dca1bd8fc21a3914a1938e562978a4e2a7828e90ca35a3bd8ef22adc6e25af962e1239ec22ad9da5471d0a6391867237286f63f0864e1a38e52297968235f914a90c84be3f49ec5452d766553813e3cb9761429c68e59e501b0a3a92a8e94fd312396bd357c9f23574fc31a39701357c9323578e153a9c13e4fc46e716d86e5399e9a62f64dcb1a3948d34dc2265224b6312385ba7a649332cc8b2e88648371419cf51bdce465da868f391868e5a6868e5818dca1bd868e20d8e4619c8e663a98932297a35a0a38d362d88e562978ee20cca902a4a83c2a734ea71a39449399cf361a39691372c68e4dc868ea884d3719f868a59846f7297a4321bd868e34d944e88093e534dc68e24cc34a54746f71bd8a5e90c8dca4d146f72978ee290c8b564d146e386186e11bbd5ae12395b91a3c68e24c865639186721bb8f321778e667c046ef391867224c868e1bb8d363a98e52297a43212f947a1bd94653a9ce52297a43212f86563958e2e3a98fc28d68ef659497225b8a5e216ba25e7b08ab67664fc359a9e960d4939a12393853a9c65629f8e2e3a94e673b89f1d34dc68e24c865638b8d3629f8e663a9cf32177a855399c6ee34d8ddb0d2957534dc6ee24c94e2248e2024ff46ef24c8656391867239486ee34d94764d189222d584be87f9461248d25a49493463b889221b34d371bb94763948a5e90c84be1bb893239186721bd94611bbc932391867237683221bb8d35376c34a1bb9539372ca9e9d58d3b9ab892134dc352297a4321958a4e2a796aa4e585ae280a7be56e961e0e89db5244c91277946ef24c865639186723948a5e1bba43212f835234da1fe8d6938134dc3523948a5e90c84be1958ee234d9eca1bf9e9534dcef63b88a5e90c86563958a4e2a7848e4e09616280828e9efa1d2109a9ce3cd96dd34ce2960b546ef24c8e4619c9346499926a1bb8b563b889211bbc65639484be54a86ce87f468f297868e90c86ee4d14ce30899339319cf325f146ef1a3867624c86ee2d58c66880834a51e4c6719d868e2d586ee297a43224c93ee29f8a5e90c829636f8e523918e2e28c953e94792028c2a2ee54d8c6a846859d1bbca5e1a3a43224c865639186723948a321a08c66846a1ea31a8d7e54386ee7c64c6b27da159319c68e19da1a12eee0ce886468f19d868e)) (q (ReplayFast.packedGroup 6 0x3da57a7631975662d8296559964a5c5863e63797964448f3a5e1988a3dca52a5e997c206f86ca0cf58df5c5867e4b892e63ce95ee17c8702430a1e293e97c260a9831631c34a5d558c33918f5562fc8f2aad8c7635e91ed62dd7560d493cd62ac81e308589327f8122a0a51a32ea91a1543d50e484588b23e9785261d2124868fc6448898561fcae22bb8c9161ccda698a8c0161bca2e2958eb52abc67a18e848e1c08aae18b58671b2828e36f85aa60c833e611c1be0c0583f2a8a7569aba9f560acc5a1b2828e064a4320cf8a5a60a58331b28a1690c8116297a2e23d5a17d60ac1d64fb581f28c8a56222581b0488bd9603c0de8b856772cd8b4a38854f30f2a6de006826e0b752cf23983014adcda63c352a704894f14a1c3de6a3525f16385929354e6f38c8d9a0a086c28769212485a1d64228e6e39ea506963524b27980ee4a1524749292464ad865a4a9524b492925e18f92cd492c6421939249212c65621251c759d936d34dd1c634d93295fedb0275283f67ee57f786a8eb1568de421179be14d5d5a24dd534f4d585da16b934d4d5d5aa16d93555fbea5670f567f211913113bdc6274684ee7a655a356685da175935d4ddd59a4dd95a259f53374cd9eb6744850a7bf4bdf2b28bdd4cdd33674c84f27db518702b8b5a46157eb28b8a3605548d71c4871623583015f7d4364ff81a2530577b1239eb54e3ca6a6e6538b4e393895dcca863928d4a3ad46c75a886c654586b255f57532a3a7fd5cec91ea7e56fb009804a09b42cf0b3a8f69b856bb00c801a09b56a31b195395a2d662a42568388f8e1d216c8fa1c7885959cc14e0cc49732a1897159acbfe85143b704c83b6a6646e771686e670e5663007a5dd58dc4de63155eb1d795e958adcb658a850a1439c3958adc7e1479d31586df2e718851e74648375868836714561b13584da70a560f280a249580ca262908ead57ae5ee29855e32dda6de0a5a2e28208be1575cdbe0a985a6571ea1e998833d541ca822a882fe061881a5418a623168c4a9ea55b72b6a1093b3ce329ba8ecd25dca8a25d55b32968a3610fa8a10aac3c60f28dbe0aa438b69e80220e25597025a11a2b28399564c2ee39d459796482a60cf8596a93a0bd562cda63c05577369868e3c04ef72958ef6239556f2a089f2886553f2429537316888d548db9e0c39c99542d50a540550f89fa985542d4160d295c9541ca8292c496f1d5896d53cc9fe8eb547b2418c91513ce463cf8eb94f5e45a86753c393585a14e1d386194863a51e5387513863e59c533713584de76346ef1bb959d4a2d34627189a64a2532f4ffaa2a537514b099a9ae15450b727389a607982e1409d50aa3190261a886ba54c50275a8952539cc05680b8e713efd3d60d494e139cc5ee16f9385233c8ce0d04c4f31388951bdc5d61c046af30c8f3639c43b3280a34d0e2c53a9e142bb327987103ccb1a01b8729015c0564d5a02e4d7405701595aa17495d1015c5c280b95b1003c9d2292891e28a81d60718fbe003805660fa452022c442224405707181ce5f881d6292891e24a8a2a015808a40a95061e487fa224844a8539852610826202b83da60e82b6144aaad022c1c607397e20758026026983a0ad80f2022986a0ae97e261887fa6198cba1e893c10aecb1e853984202b99ea613408b022838903cc1c607397e2026983a0ad8a2a00981d66188a4a224873a02298661e893bd022e0a2000805e853808a610986e02b83da11880f2409a675015c1ce0b8400f3ef89d20738056003809a0ae400f07581ce0718a4a28a889211082d628a81c60758a4a224a0a2000813220b81ce0ec86ae853800e548988a62b86f62c0cb120fda03d003c3b204c97ee5fa981e05b8f9e831a88a13385121479806003982d1abc3b228a81c60758a4a224a0a2000813220b81ce1ab97ee5fa97f60c3816e3e78f96831904e4b6982a2c0981e2c483de80f4b0349480891abca2a07181d6292889282880020738b021ab902a1fe8b6a07c81be4d146af828800220b80261ce808a42d80ae54883b204c98aa1ab98ae1e8816e90ea8e942dd88e642990e0ad830e1e8932d2c0c82e8f18b02645988e53c82b64524b0302b83b204c816e3e78f963e1904e4b698ea62d83da0ad80f1015cfbe27481d607181ce5418026015809a0b590b6247a45207381d6543800204c93360e2a14e02294f2059933a3e78f968318f864138b020ad982a4b697f52c0c91e91497ea6228b0262354f353c830e5fa98b653f988d4cdc1ce0759335543c1ce075a0a24cdd33654395230ad99f1543d8b221198a94cdd81a2119825452d33e4c78c764cd50b72748fbe07181d60739506026805642d914a3e7817a0c3831610b989d53cc30e622514b42da0a207181d6073950602682d6015891e914a0c63e1950e548874e2b08b3282f914a2c094f1548c91e91487921fea14e45280ae2c09535543d7ee60997ea435842e6015507247a72e40a50b707581ce0009506071950e) (ReplayFast.packedGroup 6 0x4e186727f3969634a97d111fc47e53c804a3768c670a586ca57194411b8cc665f44623315a66d11fc04a37694f201296b25b897d25c8863e594847e3c4866e57daa3e0e897c697a9de62b48bae110978e73081220fd9a9111fc04a53c96525c8863e0bb96b25f48e4659c96e20a38a7219b95f616f83a21c090c243190624208bc615ca2f2188847e60697c5188ea3e77c447f5f196e259483a219b828e8748622102916a109843611f9dea2b18ad63278bd677946235e797c619b96525c896e24bf828e2a7892e18883c2a8e987a0f199ee0f380ca006a92a3ba8ac283d8a5229686e223989fe5d497ae5e3890e940575319ba04e078a6f1188c3a27659d923bb86222d497526f281be5eb581b2a28c5a93181923af97ae33fa9c624e81961c6a2b60cc56b30128c6601294f25b895f616f95f63978f565f191125e38be22eb9f5d59cd6e219e9721319cf3631954f30128fbd510cdbe1b2a6a54dacdbe1b292d33c298c23c3526782d8c4689b52630d2926545ecc9a99a967141dd37216b9381394d35a16f9381086cada086470788da45d14ac5be16b959d02ec63e1969725012c04a02e87061a396923948f3e14a83b1394c2325c7863e4bb92f629c97ca0d28d2a55c983257c96de17589811c1c04a02e849328092f64bba2da0ecc34a55c404b02e8a023698a9e24b84920ec868e55da45ea6a804a1c186ce8d2960e86c8d5260682de14f85a2394892a53c4e772948331260c48e45ea56241d898225fa56d1c1c68e14ac52a35487052b4dde632d9de91c1ca023698e26444a46514acda6a3744b728d8331012c0ba12483b263786720128f365a682322c2969a5c996562809866a9095fa5e9848e0e89da68549c41012c0ba12483b219c98de55da9aa1a3a45e3698a9e24b99de01286ce8d2960e4198b2e39485a1012d576a6a8a029be892e01243b312480ba36984ce0ec8ad212d852a02e849236983b22b48b0a02e84922808da63878d6233f8e260ec8ad229c834a545926649a953a93f82ee19f8e76a6a86ce12286ff57885a114ac34a62d449302e8f123cf86fe637834a1248296619a1ea8a7951e54e957a085955a38da1cd124c34a3cf98de3c4852a12497265a696e619f848e16ba97a57e44933c48f3e14a98de29c8706547926254a82321244707280892eaaa804b0a3a44a0b6811609b804a8f8452b6378a72595961658798ea581848e0bba9b9124cd2a1a285ae1c0a75e43090c630c8c2e30a908241e8bc6149852a250aa4a251849201ea2f20eb87051bfcf3e02e8ad21bf80ba3cf8ad23c48a023698a9e29c892e0d28b0aa709516499926a54e867e38d95022b882968b8a1ea8a7810a556a5f29d18bae24f955e4b485a29b795e28618e2215199c54b4ce36122a98642791ee39e8c262e5c1e62234ae3540951654e867e1b3952a16f83a2660a7be76e4ad3280aaaa619a2da4448ad22b8836e4a3929e49c92d22f685be0e88bae77147730d2951512dc63e19684b51bfc65a2c244b759b83b25c942a318f86524da40bb4d180ba0d48f126318e46918a17e1bf82a24e0939624b82664dc82321239c4a12e84be0a682fa2b68ae697683310a8cda63c483524e5863e631a462391923248e8a7224b8d5a063866e9bb93c63ad8c262ff8c5228b8a361dc830e2e581bea53a22e0cc944212d93bea0c82a29d1871e6df4b9731893d236993ca32488f2201a1b22178e1644089fa445a4824ef47733568e463c48eb628da4622ff93c61dc81be8ba83311dcd3d23c48da64f28c928faa1b24ef822f27e8e15086cae6324418f316a2e502ed3460d4818e4f480ba4f68f3e4d993824d6aa3e16fa5e502ed3824e5867a18f82ee48d922e29c891638d93661dc93c602e8192086822e4d685be0e88b56aac849a43090c6875a86a39e8d263098b964f281be240881281e81ea223a59e8ed4b97427863210384124188a8ea7190ea06788a23da8b965ac520706f8e9d1dcc67a18fa33a4818287434aab24d640bb4e0939619e936638d863e0bb923648b8a724f181924d685be0e88b56aac849643090c6420909e3fa8bc6875a2f218c831e8cc8e7a103871a01b8c2605b888e3e7890224280164f293be0a1877206780e602e4e5706fa05516acbae335418f0d486ca48e8da60a9990e4f185aa87baa1e0cf8a1606f818e63e8c920758e55643c3521b2a2320a98a7224593da4f4939619682ee95a93ca642c1be0cf4e5739588169088bfe224524b23d924963ecb8216951871e891854e7c63e196939d63ad60634a9655637c6521969699631d3d23cd93d962dd57a3cd95715e9d6de3cd96e55e1d7865ed498720188f229e8c722a482ee93e8e3a26157875e197b9347ca0e15c862638f8e4209f8286904822a0eb840e34757875d597a659298b63ce96da0d295661a285c6365971618f8702432915689591125e1588b0e8a2f29e34a0f18f82ee1a2848e817a25e148917a15c862609f82862838e3e3908b220eb840e0c7806a))) (q (q (ReplayFast.packedGroup 6 0x1154b570a3a1d2aaa92ae469452706fa0750b5d7b655992e64b89722a7d96da5a386520b597c24be96490b5d2e64b8a9f65a3865257b852a5b6828e8748a021a3971659282ee19e848e0e88b5615c8e36421908e5ef907a8b38f3e9188c6212181960cc82fa8a582d608596b233f8525196c35241993464f3923a48c8aa224789f21968dae0a993964d982ee18f867e3a793de3ca8e3a93e921289f930a18b4e9f0a9a1d236b891e2a886caa87a1ee0cf98fa06d81be5e78c92905a995196d0660d4938219693de4d69396189c6923ca8625196c3524e089f224793462a89066394935a53c93da3a7865a4d9a7be0e8867276d4e9f4d9868a0e88d664f698c6196aab243090c6433908287591b615c848a36c983e48c923a475a2224ef8bae5eb93ca06fa4ea3a7583f4f1a33a4e5559329f959160cdf2e74684f27a6582b1f58e65606e47e81d578f1769665594ca023598256a9b9e1a0b4a3965e34e535948e515f5ddb610e9dd15ebcc76a1e57a31de8fc15e7c9f2359a9fd5d4c9f235982565d49e195e3e6123885753a9ba6155c8d2e64b885224f3570b31eaa7a99056fb9d5a6ae46956e35e68f365e856975b7964e0e895f159cc8da0c0565317085ee56b54f327c8d568c7538736ba19524fc90a94c462718f86ed012e1e28f5402b00a804aa46802a59497c600a94f224f96965c886864e1a4fa18992213d2ca36297970924fc02a24f863e5c8493f00a804aa46802a376802a59c94f201282a63efa29e57d893e5e38f525f18be22eb866e7ee493f8a792fe4c1a2da268972238e8f4a5f4978e57d96525f18be231c8bae24fa0265e78e56325567300a804a4c192fe3ef8dda0a3a1d21b4a89553cc02a01297d54f0c6fe169539f1a6869e545452b14a95ae17596654c3c69a1a496154c2c48a0a847735ba95fe0e89659124df9a74d83de77842871a68686587402b0a1804a00a87720ec92ee4bd892e14884925a486525f396de16b971e0bb8e3a2b8c48e2d595f11dcc02a4194287593802b01282862b8802a1dc9a42280892e0d2951e19492fa54a8dae0a5a98e87aa29e24a8206540955a16885d62eb95e266686fd4bec69a3ca92f91dcc77200acae20a1804a2a8892e00a93039d5a6ae148402b24b86d29648029148c28e2a88a029bf85220bea5394bee03a16ba36d3d8c69a3caa03a14aa36d2b8c28611e8a02012834aa708f1e3ca8f62545869a1b6953a0bb863e38ea4fa484a27e18b848a2b8917336ba9913d8e9c2280834a3c791721a68a02912828e3caa9c260f8f6287486d218f99b60cf86ee4a792f945cd28e45c52fb611a9f545cd292a7d42870a193450a8c6fe168428701282860d482a24f793664dc93963ca869a93e922243486f64d642870a1804a24b8d5a0d493de4d98f2a1a68c724e582ee18f8e3a93e9212486922289fa2ce434862e1c0848a19b8e52155855236b82a616883920e7826212182fa93650af2a2a499419c3524f446e318f865259b402b0a38a021b882da00a826d3d8d2ae4aca9f53c7d3124c5a6fe55f4d2f0938d2d35fc29204282e134bc66e0e4855d342ca8a8874b0b16895e23884983188888e224873690346ff274a18642b46efa5baab11b8c28e280a1fa5bea3e118ac67aaac45230a38a0236b983e87aa98e444892a08193c10a1c286012892e3d383aa34b85222c2930e5c9930a1bba9f65b9a57e5a6452334b804a0ea8f4e0a1834a18a85221b8462b196892e34282ee1a1898218a86ef0a38dae8d2983e41986fd18ac62a4a8929ea7d966518ac68638c862a484922289f90d218baab249d9272a7d86ed342d2b24ab95baa7d8672342966d34bc04a5f6804a0ea8f4e0a1865a0d293164c4957ea7d86725a795fe342c5d67c742870128f4e0ea83524d1939e4f693d24f793960a1938236b93664b78c72484921a87591b645ca57633f93c63868e1e2e489a227e8cd639593be23d93c90a1c6860d4862a0a19221283cb322f64993387a09238945230a5a1ea8a7821629c8f4e0ea957a55f955a583865a2758cfe14849833c7865a29c8d2a86f91351b8c65a54a862a1a49222434aab254045238e3894111fcb2a89443ab9a597ca3c797cd012c04a3768d7e11f868e1488f1285f804a5b885ae59496721b883aa5f146e397896e23f9908215c83a257d43ab012847e1a386e21488f1253c8a7235f865285f96e216b82325c8898233f818e5e78d2e34282ee978967259492fa4c089160c7816205796b206581be81197ae9bd8806446911e3f1907a89f908a3908a0e15c899236783aa3d856b30a3833228d912b3ad8e3f1128ead148c04a5f1804a53c96525c8867e35f86520a386e214886ca0cf819606f97ae60a979e9bd912a189d0d21bd95f5148c04a5c8867e0bb92fa4c0865208c847e29c96e297885ae1c08aae26090c24318e4238f8d2e420909e3fa907a15c8a0e189831e14883ae0ea8992103806a3d8cf623da4d7f11f804a5a546e301286e23d5892e11f8d7e) (ReplayFast.packedGroup 6 0x2e806255e806254a95160189502419806200a8d963cc85c61a28702432915692b956609589f643090820e8a47215f955a09da35502ec34a018951655e951e54e802a3cc85de45e867e8b1406300a80623c9906612a84ae1008286444a3769e480ba587963a5638e3a2ec85f23fc40bb00a91129e4828e8748ec60b580ba17c927649c95ba66d95ee18fa70a0b48a728a49212085824e57e8bc6250805219b86e102ec02a0a3a1d23648f263b182d62be863618f80ba4ac92ae5c5a29629c82d20c4824e36d80521b8ccfe3d2a92912bc02a3c9930e1b8961612b961d1b8cec61b4828e0cf80ca00aa8364c38afa18f96aa6a795b912bc5c618f84ad12ac02a3648f260a386e24a4928e58185de12a46e300a86e2177aa251b8c6e20a1802a2becd923c9968e8dba70a5c7477317784af8dba70912ad722874aa91100c24212ba2fd0ece62243f40634198062575828e00a82d657f85f2a4597ce3d48baa8a7a6d9018c3b2018877200aa8360a3a1d20bb863e0b58ae25e189da29c840258595ae5b7867e3ce8baa2bd870233f8d1243190ca43396e63fa8bc6455a36246d8e4619b8df225d898a5b4a3165b2a216085831e8cc884e2108cd9100c9daa0d8d9619e8af2100866e12a8f123ceaa3e5a59db512acd96276870243190ca2f1915637c8b922be927257c84aa7334afb27697b691c92ee5e284ab27fa216048821609382428cca12291144035f297b657e406358796aa1a2802a1718d964aa877213395ba0e8971e3ce8baa2b897162768a725eda78e0c491ce47491de90f90822f190463468d0212aa33210184023f88062a2047731dc8f1200a8f3a3cc828e00a922e0b5a29e57c97ca5e296962f8aa3e2be47730a3a1d21dc802a34796164a49231347e29e00a922e1b8867e1c090c243190ca420909e3fa907a2f1915634792a24a79666469a2ee5b64d1f19f802a3658d1e622a256577477300a87723ce971d1dcc28e87496aa00a8d9659b92ae4ac922e5c891a65c543b300aa52e5ba972a4b886d2171863e0ec97c29608af25a797da19b877249a9dd947acf3a3cc97c9373d1ea373a48148cd28e58191a69609649347d2f24ba8d1e5a44e430e88571104ce42104863148bc5de171966545eca7e8ac506745e906600a8d923c993964d9863e5a385f24d6517b48e92324d193de00a90663ce82d64d9922e48daa1e0a986caa60917a285833e3d5818a0e4819606f866e11593ca3098c5a9d693c548dd3964d9867e419863e00a8f3a80b93821c090c24329082455988a4d6522f4e5936619f906618f922e48d93464f7802a3ce82d64dc85de1c090c243190ca420909e3fa907a4558d1e4e08dbea8786ca5f54d1f00a85de19f863e365848e8168d1e89757d70a997be4d6859e81a8baa8459d2e7c957bf99885a55eec71a40e57b73cea78e827aab137ac5c68dc8de95c8ca7208ca9c95a3e7d61a6a36d2bcca6e2bc56879d5a1794bdce3a4bd5657235a5a90aecb060ae55d71b295d5313ca8a313553f064953d567c12e9a452cf29b92cd423ccae42343ab0eaa961498d262494559714ba1514f6c5365654b030178b0103cc84e03c503b29ca87d203c09240e42d737182d51c2c70a20353cf1a9a28d4efc9fe9f353172b6a9894c4cac2a69530b67f99f94c1cd56a5d4af33cc8af14bfc70e97452f71aaa7294b9c12e97d52e30a1aa9d4b3cf32a24526b0dbaa39423c46e6394f733ce8f713efc0de7324f63016a12d3c7c9dea014ddb86385468884b572e989e21ea4ae30a3a2a5041cc6e041a01900ac2d63768b5600a82d62b897b93a7ca9a370a2d534cc28e8748d312d5c2d63ef4ae34c192fe2abc28e927465b1c487164b3465319ba0620e9452b7c59e4211b9be10ecd3121b493169b042d700a834a0d4865a28082d6247965214a83b2498926a54786522ab8dae0a5a1ea8b8a29e037950255685d62eb953a0bb8ae255f8a9e85ea6aa0a886728469f0e2b2a9d92b8cf2a38e86861c090c2432909e410862ea1084052abc34a594852a54786520ec952a2ab957e4be95152abc52a0ec834a540965253c98b655e8a9e547952a16b86522478a02545a7be1a283a21bd90c242085721229dba5f59dd633f8e063bba75e7718c9e773452b2808aa214aa7569ab896f87a8627091a6fd14ac52a3b1828e280a622189a74e4a7aa7d189c52a594828e87486264bd92ee46946271b88f625878f2a189a57e567452b2a8891e280834a14a8dae9d5a6ae87aa2e209482464798f1e01482fe90c452b0a3852a4c59312927452b594852a0a38aa22478a0236994f227498de19c83ce988896e2ab96de5b996165aa97a629f8e360bb867e1c090c2431909e87586328ce8e7a1028e9e5b44aaf0a3a62259494f219c98de2d582ee4238e362ab964e2b89691423d6565a6a91257e496f5948a0212fa8f2a43a1522b2812288a896d2abc67a0bb8a7e3cd8e361c08aae43090c6427a1d618ca33a39e840a5a18e9f30991d6064839a)) (q (ReplayFast.packedGroup 6 0x43fc05e9ae8b0141ed07a7ee50cf2c6975942ec7ce698507b0fe9f1d3b3dc063d08f9e8318ecea6650777528ece6c050672daa3893fccb06213a9b13fac3e27c74e9f04c812e3a79e6d3f4dab20594fc70fc9f1d3d2d4fe77c4f1f415a0c63c74f4304b81653c7e00a3b3c3ee7c74ecb5af962e0e895c9170d076170978d3a7e0a27014de35d097561c797311b0d5425db86c25af468b378868a50a867a5094de351a942e1a8945534ae9267ee468b19f868a5144d1f3478c6e31c94311b1c6c652d94765379436523867e7e1941634a82a61b294ea378a4fa06f9212488833287590d228d8a5e95da8261bd94e6538a30251246ef1bb946139be63a5e088fa5e44de33788c967f28df337c8c723d04df35ec8c765964de35ea97ce32590ba7f24db704f9495364cfd25c04d2b518943650583a277c987a032916a7f29c0611b9e6d1b1c6c64d14d1f53b943e31d94c9340e6a277c46c734086c651d93fe52386827e186d634794e2280a3525129f1e1759415347c13e4ff4d031b18d0288ca9aa1b3a6fa5a14d0331e93fd2bdc43679b46c74ff93461b189327f18af631ec13e5384afb1b897692bdca0261c4a7729da4c925fca0a83f496f7c79d4aa6783ee9a89b0124cd4e6a1194b51b8d1fe5d046c71b686c67e143530888a723faa8d60d446ab53e85ce549459f86d86aa54342d7081a5d5012c04a0d182d5148e7ca0b444034f58c1d0b5c04a0c8802a4eb967a5db84020b5970295f96be36b8296a63a1ea081a6710b5ca020b5802a5db967a247a24698c8d56091970295f96be36b8296388a29e2cc8bda95284f79a0aa4d100c02a012834b04f97650b5c02a5da8f4e00a976e59e813e5d9834a5af960e33f82d647ba1e238c976287d962d0d2ca7e00a92ca4b082ea0a086c2366a27639b9212485921e3098fea875908a40082d60ca8cfe34a81965d5834a0c7815a5d88c325d0a3f22a0a22a5cc824610088ea240974e31ba51658b440322481ea206a2950d2c4f614385790b9d2fe1fb404b00a967a00a82e6012834a553435329c89162f18fc640e880292f434b00a840200a976e0d297560d497660ac8266087989a5c0976287c96be0a98dae148a4c65d0859e8e49731167c02a307912e878a4fa58b452300a97625db974e31b8c9671d434b00a834a100c5e2572434b2a1891e2a882b210082a60d289f2891a6323558dae96e89d238885a216787ba24c925e931a07d0d2c02a5db8a925d98d920d2974229e97020bb8e3a14897321b8962e94492123f18f5266a46e3200880688b974d148c9ea00a962ea2a9b950d2ca8600a8c5a064a4c65d397020d297321cc953d0d2cd9227a82a600a85221b88802296962e0cc86b20d246e34fb88965d888ea1c68eca2e9a815100c02a100463f35582650d4cd92a6f42e7012802a0b9976a59e954e5db8e323c797560d497421b8863e5af82a636ba77658b97025d389865d846e300a83525d0967a5da976e38c8f1e5d589f22478aa24b292c25cc863e5af82a636ba1d2274962e5c086721ac970a5d381be3a7878a0cc8a360bea7460148f4e5d8a5ce31ca1567f2463f00a962e1afa456485908a189e492572435300a976e5d88f4e59e976a38c8f1e5d589f22478aa24b292c206483525af82a636b89d258b867231c9fca325a5562df95b618892410d4c02a0d445231d88766395974d0d2c1961b842e7012802a5da967a5db91f25d9404b0b9804a18f802a4b0954e4b2834a5af85224b292c22808626891434b00a976e0d29679233c5ce62244af5dc84be7b242e718f804a00a967a553976e5d98d925c082e65d5a2ee44ba1e2944962d0b9c02a59e8a8627d891e00a976e5c0a57e5af8e3a0bb9766364828e2a892ca4b0962e1aca512484921689f91560b9863210297623d484ae5cc873ea0ea36a2339742261974e9dda7c23ab8cfea3448cf1cfa36a2a1a2a22478c5a063a18e1cc8d4a09195062bfa92e9ad88fe32548b723189d11b8cc7a22d44af278a2562e984de37842d729fa199012c4ae18f802a5da962e59e92c255392ca5db97021ac804a0b597565d989f225b463f00a93ad012d1368ab897e01291ed12bc02a59e84035af83535db834b95f97010b5cd1629f8ecd0a1c5ba5c8402b0d4802902ecaa2233406336585c637c402b0d2806202e939e00a8f26540953a18fa70a869a82509dcd9245da2729e340bb0d280ba18f806254e40bb0d2827602e806255f8062419829600a82d654085f20a195722ea840212ae29e2f8440319b9f0d0a1c062545950200a85f2419829654795723ce8baa43d956624789f69aa876254e867e2bd86f633f90caaa6a3621c6a29e0b8955a0378b5509dc34a02e806255f806254a95161a2802a17195020e882763c4aa3e1b39db909dc06254a9516540868a00a85c61c090c24329082455988a55c40bb02e82760d2806200a957a545953a3cc867e0a1a826540428738d802a3cc90660a580624318bc6875a2628a9956509dc34a) (ReplayFast.packedGroup 6 0x24481e64a053234c8962d4e5d5ca3cd95f94c3cb820f2802e326518746992b2079a612461930d2b4d3962b4539f63f997a15999594dcd3724e753b3ab299794e7dfae3289fb14e5e9d632d9e661179bfd4dcccaa32d9fbd4d9d30e32f9d3e77a935b0f59f114c3e7b67c252af48c8cbe4ab4c132da8c963239c36304a3fa83a523348c9af13e4cf925d98f365f44f933ce8f914bcdde279784627e852ef1179e654bac50a7e952b34acaa4676d52b34ac83da9f79d154acda720f59ac54abdd3e77a83da6be52ab77b9d420f69afd4a0d2827e78cb67e6528332f8cc27eb522f48b9fa23289f9d48bccb232f9fbd469d1a648b9f0e0f59d3948cdd360f69de11e6c79a7e387a26bb51874619f92461923149ad28249a479b1e5879a6bd52a35689db54a7d2a28b7929e0f7884674f52a37eb88466e1529f6ce83de6e152937e69d360fd9af14a3da561179aad4a0d2826f2845a6f3528311c846676444db49d9cf21369c2549dc4d61419c4d49adbf2776845e796522f48b91a548ed23a74e9a720fe9d1548ed23a0fb83f26bd525f566935617893b548edf0e0fd9ac548ddfb2798846e6fe522f0f983de7454ff347a922e3fc9de9463d1867e7918e6e252332109b8948bd1ea1b183ea7eb884e6e14913244922e0f783ea69c522f74e9af60f69de547fc91e4a051eb7e39aee0fa9ddd3c2c8fe2a7a79a3c289a69ef51a77799cc20fc9db5463c8427e45187a04884620f9b7d2d4cb5277b9d9211b9bc92d4d1862d48462700518779a84766f3517b5b8974545dd6e25d04bb72d68bb5453d48e44dd4e23c994e9439cc16616a2ba10950e3356a78541ec02e007812540cda6249091c13fcc84e6d24f3352394e23cc94e52decb6a2de8e253f1d74622093b13e4cf2e5da4f1f2cda0e5220c8829bc4d032a8aa192fdd76247a97c52c3d1ba1684b0721393a1283e0ce2a28eb23aea7e2909417b2a2914d05cc08e0278895001c172001817923fc9b22938efd230c2824f3488321e82be1b1487b7229b2e2139c811cae5eaa4646c76929afa2139aed11fd9da66e893662743bb1e487550aec3ba11082ba25b9d4a0ee82ba1b1882e11f9b022309e6e1139b9201a8bee3e7a0c680f83862c49f967ee87de883447f75283ba1b1882e017847e77c887a7ea88c279b872a6e48bee3e78f8640c9f1d1cac0ae017882e2209f962c9879a1ca90e63e480f921edd4a0ee86c620b887221e9f966e48b262309e6e2fba55e99448c310d83b911fc0de0ae83ba1b18b8207c881211fa64e0f2447f0ee82ba2e081f21b1887a23088fe6e49c0611f8bf50eec2ba2839fba2c183ba2c18a0e41e4b0734082ba7f18a0e7ee8b066c0a6a277c8b5a10a9e6e2fca10e3f14b071b182ba7f18a0e7ee8b0e6e48b060168f1e77c8ff27ea8cba4614ff32839fba3c79df22d686c60ae9fc62c39b920168d0220b81d6701812e05a8f9e3d9a0b210a9e6d3c7c6c60ae9fc62839fba2c39b920168d022c1882e998987a10a9c0679b81363d08bf23fc91763ea9f961e48f6e83391c230e93862e995f5340ca0e7ee82ba7528f1e5fe83de3404f1f1b182ba7f18a0e7ee8b0e6e4806a20ba99a4078fa62fb817679b812a32643bb6c0a6a20ee4b0f2c38ecf10f9d492c3c43279b8bf22c39b029a89df20f7a6a277c8b5a10c9e6e2fca10e0719c052c3cb0620b8b0240790224388f6e2c38c3a7e58cba21d9fa9283c2ba1b18b6a3c79df22838ece44da38a3fa917944dcece25b82b93b3c6c60ae8f1e77c8a0e6e48b6a3b39d4a8e2842a79b913645edb0245e87de22351371b1882e02b805a44d8f9e84751371e48f86a3a4ecf1b182ba3c79df22839b927f1882e01a8ecea664a0f7f1843e25b843e752843279b8b6a0719c062ac900e80283866c09f961f78a0d3c7c2ba2da86c667799e261e83ca03580d285b8ac6324841b204890299342bb0ae84421064bf77ee86c620b9b025fe91761e8a92621c9fa92d7cbee957a649106dd4a0ae9fca1b1882e11384366e49e6e3a78bf62fb8f9e3e5a0c6413841a838a9ce701a14e44d43bb47c9df10aedfca7f186c620b83ba7ee82ba463904e2d78f1e4699b0147cc3e67c751a710a9e6e8388fc70739c053c7cb5e7f286c620b82ba4668fa61b1882e10a9e6e10f9b9204c805a05d4b5f7f286c620b82ba4668fa6463904e7528b5e79ba0e27018bee0719b912fbc06a8474b5f3278bee75286c620b84326e48fc683243bb7f19fca1b1882e0ee843e6e48b5e6c0842a79b81329b49df24b6905a3e981712d7c43e6e49fca1b1882e016842a79b813205d8f96413a0e25269c06853a9cd0eedd4a1b19fc60ee9b020769b9201a882e9b481ce701812e05d8f9e831a99ea6643bb7528b1e0ee9b923c78b5e77c4f1f01786c620b83da9948ecf4078fa605e4b5f752805e8538ecd0eecb1e7f2843279b8f1e77ca9ce02b83da2d7a1320ee4f1f8539c063c7a0e145ec7e64195177016812ea3ba43a05a51377ee8b123f1a649))))) (q (q (q (ReplayFast.packedGroup 6 0x59c4cb332c94c925bc0c210d896d42fc02a5d3502b1f780862f6902a9829311429cda23fca23d41dc02a3ca94e925bc0c2110896d3f1c02a4b04cb33308cb27ec4f0b2cea4f125bd42a0cb81d607392f225b9431289cc52499496f4aa8cb253248ff86aa3f50cbd64e4ea932291881df58b8f2a59640c3077842a0cb81de4c380c27f2832e07782ba00a9fc625b958623f8c9e31c9fba576a6ce67b802ea1448ff0ae802a57341df07788fe0309fc60cb8a267f28dd367799e23779fba9a89b020ae802a10f9b920c39c929f29f1e38683fa37495d1289d9e26778c9e3779fb925bc0c27528a260cb41df03082ba00a95ca0308456077896e7f241df0309fc623f8ca67ea81de41d4ddf2cd8b8705e99ed289df1e0fb83f26c0a6d27ee48ff23f80c20cb8b862e0a6a20f283c603580d27c79b020ae802a67899de573933e2894b870309e6e0309fca0ae802a0cb9f1e573963211b9c06073a14e6c08a270fe9fb923fc0c275284567c780c20ae802a57383ee0769b011b1c6b25db4543404a93a1339d8213585067afa14a722417b2dda6ce03593d5030c32e05e930e2899372506832e05e843210a854248e80c29b781e62b08b861b18a9e3c288fea14a0b616386fe007a65a3e446c70eaa91a3ac8d561b1a50a4614a270cb817a0db8b76853a6d29b399ee196801a00b80d6034a85251483aa36b8eb2946a54247c8d56383a2522898a2a1f0a72d150c32e45a817b0cb90be115854242992ae9a8a66261e9afa47a832e2e083ca034803a006987a7eb99ca673836e3ac8fc69f28b4a9e1a822a469c8a8da817a7c48c8236f91da37783fa0af86fe461935e27f890d429c54267299ce0cb90be1158b76429a38a27e929e61ea6ce36ba0f145ec3fa7c445430cb90be11592ae2e0a66261e83ca03580d245ea67e150936e47acf920eaa34a47a536f42f84560cb92ae2e0a66261e83ca03580d245ea67e150803a006836e3ac8fc62d2a786a46a36a05e8d4e93aa8c24768eba4618a2a2438c7f2b79345150e38a4cf8792150988261499ba03c812e016884e31f517b0cb90be11592ae2e083ca03480d661ea6a2692980a601933e6bd8cb645ea7ca697830e537533f2cda16d4abd2ae4dc94c94abd0be115832e4a7c36e2dd8b3686ea6ce67b801a03580d2a3e847a85b528f0fc9f1149ecdbea8f51f32a2a54142fd1f20789505423d0be423522f48e943147cc32e2dda6de0cba14e532945247c81e248b51f361e81e2304a2e247ae8c24d151db9838eb9463ca620538c9945eceb23868f91438ce469614feb6fd845e79740bf02f91d93c7c0829e14c7f834816d0cbcc7e0cb942e0ae4ecf02ba8e931fcece0cb9b9277c9fc60ae8f1e3fa9b0245e81ce0799c067ea830e31f9c927f2a7ca07981ce38690669688c113c7cece0cb9b9277c9fc63fa9b0245e90e29f18f1e2f8842a7ea9fca1f79e6ea738ca64679f9545ec32ea6750e347c9fb93fce1de49e4fc74388eb12fdcad61094b530f89f11220c7e23ae487b8338d7291446c72b4a5850cbcece2fd887a0ea8f9236986c6220842a3b08e2653293222d48b4e0da870e3698ec2389a4fe1508a9e48ba0ea1f587dea6a81ea0cb93452d4c90a07590662d44ec327c89fa4704ad328c8ec1220c6c621e8f920ea93962fd8ece22387e224281e6075a45e10a906647a88822b49321220d4de593802a5cda9d64a3879e6a447e328ca4251b1c87a0ea8f9236993962fd8ece46381e60758fc61f8936645d802a3fc8b3610a93222d4a0ea27ea31a1b1a7ca0b4a6f222083e24ee8c3277a47e32fd887a3e483aa369918e3f181d607993963b3917a1f8842a2d4964d3f1d0ba9149a6227b8e251f8cff22cda0ea1f8a31a9f28fc5463c87a3e493962fd8ece4ab9176463a0ce91493864c893ce0e8929d4abcece2fd887a3e4917a463a0ce91493865a5929f8b79de121ecbf63b38eb22d2a7ca4a78d5a3558a0e833839a02082d24cf802a4ab887a2208d364db533f52d88824ce4fc70b488823f1802a4cf52afaa393a14a7cbf63b3a91a5148e463ae8a862a2a45246181e607593aa10a8ad2537802a5d18ff257352830b49345461d28246397992fdd1862fd81e64a752332da98592fdd23246183aa2fd8da64e58ece115888e4f192ae541d28253252af2cca0ea1f792ad4f1cefe2828a32224523346193963b3950648c53675238f36539529f4ac939548cd2324a084924a7917948cd36648c91792fdd1864e594524f18bf5461cece50c91862a28eba29593ee541c1e64ac51874ac918607993665e654ff28da48953ec1ce4ac5233463a61248ca2de53e83da74f88466ce54fb6be884669254ef00a97014a3c3ea4a34ecf10c94ee77c9e6e0719c0611782ba00a81da6c08ece0f6958553bc1da078843e4ab9431506d5ce00a94194abd2ae532d76200a94dd4e5d39657c5453a46a5ea3e4cf922fd5433505942f00a95c950acb52509d4364f7c02a58b53d7034a16d4f3d7a65af53c7) (ReplayFast.packedGroup 6 0xa7d456b4d195d615a459b24789f21bf456b4d197025da841216689fa52397625af93ae57285ca369962e3b286a215a97561eaaa4211288a21b89dc9228c9de08885ca09e890a0648ad2223a45e1c6903a44b91424188f760b180de07a8c62065a8e11eac7aa5d3877a241a22e06f88e22968eee0ce47ab3c496be245962e1a88eca29f92ca4b08a8e49c8c765d0890a06487aa112888e1c6903a44b90623fa88a2a7147ab064890a2a7844a223873a2858eee687a7be783456b27e82ee29f8e364b292c22478dda45b97421ea974e49c8c7623c8f1235e856a46a8b9233347ab88ba2ba28b979d166d48e4eb97325d895ca2eb80ee27996be172827a58b8eca1a8840640f904a4208fde43e857e0b1898a08582221ea97561c6aa7115acd66156c9f238544b335989f247d44130389765103cd4612c40eb15a9145038c0ea1038dc6038802a3cc863650d94e6505947617c867e1c090c687592ce8dd94cd103c0e2a0d80ea371802a3cc863650d94e6518941651d868a365a8262bc90c253390826c58ae24ff40eb37180e200a8f3203a933a0d395d64ff40eb80b802a18d94364ce9462505868a09e8d96a0983a28bd40e337180e2575954e3e4813d038cdc65c0976a0388f9218d96be57285ce365813e166954e2b89755038cdc63e496be5c08d9658b86a25da8e3618d91f252382ee4eb827a8a2849a125848a27a92be4b1916233f8d0e3b295ca1c3855a4219092420821689f8fde47382c610486323de80ea038840e2e652730bb8e3629f98bd2e6cb9a3da455b10e855948bd15e5da5163943a1e5457c02a5394923248948d44dc02a442c13e55342873658285429cac29564ff33489489373c71e27587663734feb38d82ee43a44933c684913d2c2168918d353a7c3de6a94dd336b9b651ddc2f251a459b3448a6e92b859a1dd471754b871532ccf2a87c4c0338e86312c0cba65164af7552802a4fe4a778cd888d25bc2b245885ca5b048ff2eb910a49248d30ba95311e6c6b61ac95111c5c71658896c51c5e06e1c5472b2a3a86d1c5e6b2549470f365a3991a7e372018465b441a1d6215449330c8a75114cad62b68e590aed1b2336422f458805506ac69e4f8417b29ba7f9030c7a26518b0100ec02606a9fca05e9fba030803a0ae802a11097fa5738cae0759fa906ac02605e9fba00e9b020ae802a9989df20fa95c905ec02600ea14e77c9b020ae802a030844275283da572403b0099b0200e9faa05e9fba1e89c0602a80c21109d4a5fe8b0264b822d05ec02605e9fca6c08026030844e114417b00e8b6a030a20e9c38bfe2ca87120099c060ae802a67899de10d9e6e3048b863248da677ca71a81e8c02117927e05e403b0099c0603081aa00e9fca10d9e6e11b80260ae802a03084425fe958500ec02606a9fba0ae802a00e9df237497fa57241ab0099b0206a9fca07884536e480c22ca802667899de10d844279b8b863d29d4906ad30e030403b0099c0603081e26e48e9e00e80266c083ea02b80c245793e640d8792a498fb621c81aa227890d08bc026030a8ea03e9b920178452752403b1178af5009c03a0738492009803a853a662075822e50c449311080c1106c79a3fc432f00a94ad08bccb24a4417b86a986d00ec03a00980c2106832e05e8436110822e3e49396917865a0db852a9c58f0a0fca25248d441b00e865a00980c2a4683aa50c8f0a0cb84361108c4614a841a48d83f208bc22e750441b0db8b762f689fa429422f6f0846e738417b49ea0b500ec0262e080c207c83ca10680c200984429a88bfe00e9396a74923900ec0c200984422e083ca00e987a99fa6a20db8c52818892605e922d077c02a44d402707780264e580c210d844224481e6073935d077c0264e580c225b8bfe2daa9d2883844207c94fa81e40270308442009872a50c891207381e612484364aa4027030844208b81ce4c481ce07580c20778c523168e4625b8bfe2daa20e2348c9227e870e009a82a983aa091c3c70e25b80c288389fa2da81de2ffa1aa8c6422f030844210d933e23f822e4d7927108bc8fe4cf80c20778c52316844210d896e2ff929e2df8c861c5822e3fa935f4aa849108bc9fa08b87ea35594211c5c96e07780c22ff8c524a78c86316844210d89121c58feb506941639b802a3fa95854a7c712324a35e86a929d23fd33e1c480c2314896e2ff8b6a8838c929c68a2e23f8fc73f192514cfc0c211081e625b930e4c4c91250c530f2ff8b6a51ea20d4abd36653752ab5328cc2a7594254a7d86e7d64f3b00a8f3a53852675e2979a23b97a947cd3ae17496bd47ad766476c02a5384feb3fa9de1234cbfe2daa20e32488d23f0422f369822d472c3721b487fd461c20a12e50a786a96813fcdf9a6bc879e7e247172ff89fa472a9de2df871533ee36a33ea0611c5d0a63858d3e3fca1a9077c0c21c581de07394321108911077c716030844250c8912079849210d94ca330a9d60774717030966a25b47131c48716)) (q (ReplayFast.packedGroup 4 0x5d58b760d48a3682f83310ffc0e287a85463d3960d03ac5fa25840e3038915e03a412b00a9475038c0ea00a947610483fe0388da603a802a4ce92ae280852e0a5812914bc02a50593fe1a08a0218d946218a85be431a1d659494cea1a8cfe38886ce50d99eeaa244130ac93460ffc3fe03880ea00a933a494925aa7d43ff38d80e203a802a18d94ca4ab941617b95d6518867a09e862a43090c643290822f1a1d64108fda8ce94b606484125338a6ea1a8e7a3418d2630a943630989de09e925649383a215f8d9e45f902210194aa242888e1c6a3320ada94a0ff44072eb80ee1014413a808dda08594aa279a7a5038c0ea00a80e253840eb03a856a0389766280829636f812b87a854614b8b0903ac0e25d98da615a92ca4b0976a1048a9e52380ea3c4a65ea3786ce22840eb5949756245a9c255396be5c086a638d82ea29f8a960a08a0257297624af92ca4b086361b88e2233f854687995920b4a73a47b92021269776048a2964278fea8c2a7465cc812a18c8bfa2eb89d64e3aa4a24e830e1c89b6e1c280e91b8d6be55397021a995ca1b38eca67b844610e844a1ea9dfa98b81e622386e1228cd62381a4fd1eaddba73183ee6a5441315a8412aaa92c2) (ReplayFast.packedGroup 3 0xa94ce05e94e1151d48e5d5a3da5d94493124852f53b9475124c4120a380e23d384925098c723c686b21b49fde325828e64244935838dae151853285a85a29b9a6dd104c41251d841203883aa523933a532868618d943693e9222434870217b9415104c02a5c080e20ea8f4e00a93ae29f94ca38c863658b841293e86b25d99212485a3da27aa1d68d89756124a4ca5d08c260648dda2a09732a238ba6a9d974e0b0a8b9104c2ee00a8a7e38c8a9218d962e93e86b2484921689fa1d6422862e124a1e6932848a5d08cfe309841218996bd104c02a18d82a636b938638685a2))) (q (ReplayFast.packedGroup 2 0xa834909cc272523817a03883aa12485461ad86360ff86ee542427300a849205e80e23d383aa15186b60ff86d65af9f32366859e15982727808cfea378e1a5319391151d54e00a93fd124d34605ec17a532441328da2b505ec412124852e5098f1a93e86b2484a1d62b88e3218d8546) (ReplayFast.packedGroup 1 0x15ad6be00a9461124df324c283d6756417b1a18799038d22e038817a0ffd76e00a94e909cc02a44d976505ec52e05e80e20ea854609c8c7a))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(1,35990288397),(2,979480920168980043301),(3,8670640300698767),(5,7154040715702963204),(9,34409087548),(10,33309),(14,34409091132),(17,25546276491),(18,17478939867165),(21,17066897732136),(24,6777925768231027255),(34,7754883078376076),(40,15146926024837),(44,261916201989457224854777549564937),(46,1182799977204654135915670),(47,8670640303837831),(48,1894364531382291460),(49,15833180768905),(50,47795855),(51,32130567823),(54,6977933679333511),(56,66157237),(58,3470297994299720094233),(60,22279759104525),(63,14522670453380),(64,1996073755959576039556),(65,1182883432319745301065),(74,33338),(79,33616415),(92,8318657665518213),(94,21239725627),(99,17626208790733),(106,5567866904271900),(116,16383071587465),(119,34156380737),(124,32140283086),(125,4973807083885697540),(126,15238272583739411),(132,8811239547181722),(134,63823566),(139,17066897764921),(141,4973807084423358980),(142,14311925762056),(143,16315023723145),(146,3843905110712587398),(153,28501422229),(154,55390856),(156,33327480861),(157,605636461780104487132713),(161,4511926107007517),(167,8672011196655782),(168,4439367835577050262),(170,17554386543783),(171,12528190827145),(174,14786247565299792),(179,2272955696431133692548),(180,40183944),(181,14592735259277),(185,1996002440537633526920),(192,105667),(202,10066995192540174),(203,26872942657),(204,21381065870),(205,25543128214),(206,25543128206),(207,25543126158),(208,13078081645710),(210,33319583775),(212,516792650182480248278921524249),(214,3807662110110177800),(215,3909388093625353),(217,7153549304070679044),(222,20081804331524),(223,20073077033476),(224,8318039591262733),(225,39209685029),(226,32930621093),(227,20079522630148),(230,30648912516),(233,8918857738975413),(234,66713729),(236,1968078747563433988230),(237,3838263435479565),(238,15695472822345),(239,7437668863781001),(240,47795846),(241,60386471),(242,60378758),(243,52260007),(244,30917873286),(255,130174),(256,3141860606780909066825),(257,5336242816901467161),(259,17213353193141),(260,16245362603660),(261,20492646374443),(262,4186672297880359484),(263,20492646372874),(265,61429386),(276,34157491943),(286,114357),(287,4402950633113561660),(292,2365081049072557653033),(295,10770410850248210),(296,10774259678341171),(297,14661857915528),(298,33347154582),(299,1211263176434029042890802),(300,17142344150709),(301,29703875726),(302,24474904210),(303,32528492723),(304,16654588274322),(305,31588443803),(306,32528492178),(310,3392981027888591413),(314,16792832002101),(315,3429009824908079157),(317,8142939004939410),(326,16792828323893),(328,32926675592),(329,31998186143),(330,4294053208595132463),(331,58),(335,64317077),(336,487081937745493600072223443460),(337,80926),(342,9024343486091477),(346,93238),(347,4403690527253647421),(348,10911423485731878),(349,17625802964638),(357,25549432991),(358,8777843493654166),(362,6633810031202570793),(368,12531143836217),(383,4403831274281687125),(392,8530935485400226),(399,8918790218789013),(404,2338025255403793246882),(406,3848456387856627435580),(410,28369841842),(418,47742492),(419,66975412),(423,605580814421918848413751),(426,6414429654643230),(427,6849877466760380988),(432,34139045407),(433,17463353570863),(439,1071787896534285455880),(441,9019453372170293),(445,5769115597764848169),(447,8670640303853206),(449,2365785690349556040866),(451,5588725115100351513),(452,54625934),(453,34139094079),(458,605581067504483958026262),(459,1182847403522725806651),(463,34017225417),(467,15696548434117),(468,14595962014340),(469,15695473642116),(470,15696547383940),(471,55404723),(476,1182883711112241509941),(477,8598075419),(483,15833181032070),(492,1182775522469694706201),(496,4439755275993715350),(501,4439755275991616150),(504,17280317884556),(508,15970888681608),(511,6838846670838916),(515,31327619725),(521,4295746529001019531),(522,1182753896725525078029450),(525,3429009824908079669),(530,33839938101),(533,1797563733255189152696380),(534,5984763572326273548),(536,8670639898832007),(538,33885099717),(542,17418964535973),(544,2365749202915385505932),(545,6633563740597944873),(547,16245767637132),(550,13238136261078581),(554,11759150178276422),(555,11759150178277902),(556,11759150178274318),(557,2273262788112291829398),(560,1127379202644706617887),(563,1778471352998503454105129),(564,10866282478107),(565,62496963),(566,14321487285390),(567,16383207117966),(568,16383207115918),(569,16383071587470),(575,1182631123538093036057),(580,4185966545633048617),(582,15097535095384083),(584,21239231004),(588,33876400668),(591,8776811894117060),(592,11970670340647444),(593,11970670339852308),(601,15147331848340),(602,17418832654996),(603,8738239827694105),(604,17418832677012),(605,17419646114492),(607,8283612747749018),(608,1144938034923066742097036),(609,1182883430601350471197),(612,9024343482413256),(613,7588219999861902358),(642,104107),(643,4620603909926381733),(644,41756302),(645,13357122403972),(647,32935873173),(648,7786519121491432474),(649,4620675451343701154),(669,2180470021879075775622),(682,20491975284234),(683,14663329332889),(684,26737658318351),(685,16247379040970),(687,8529485658665622),(691,13449172698825275),(692,17280318675596),(695,8986473002528409),(696,28635905689),(698,7516090040315570708),(701,28495620126),(702,33876400704),(704,3609291587867405340),(705,3680292820192604173),(707,2272450765371596149892),(724,4258020139957767689),(725,5912987795249989640),(727,1804116823542872077),(728,3429006858427067957),(729,31320001173),(734,17625669029592),(737,16042298025127),(741,16245362595977),(749,6489413298764664871),(750,8600134121515173),(752,6489307539484996105),(753,213845),(756,4620675246526417096),(759,33349817032),(760,65131208),(761,217929),(763,9434640181114893),(765,60642954),(768,5660993815908733978),(772,17486886314126),(775,23376050819604),(781,12815647716460587),(784,612899310999034576588597922),(787,8917410466334860),(793,34273574553),(794,2364612604068494342203),(799,8986473002528414),(805,66707150),(806,62740106),(812,2291808919449528857),(824,10456782878741),(828,9024748270479539),(830,1197032073554855144809634),(832,1163698193149439382459524),(834,17413864523916),(839,17482425622044),(842,2365369490963500667452),(843,17418824266373),(844,3897947000169375890),(845,14588946967061),(846,8601642183247925),(851,34020880053),(855,9024343482153173),(861,17139791923348),(863,56701575),(866,6020790444393520654),(867,16383207119502),(868,24444430899),(876,34289608370),(877,17059626892828),(882,4403268665779235474),(883,1191998611106756860489),(884,17135758298265),(887,16041489551013),(888,14595961948736),(889,13238136269230136),(890,1182775450380275316791),(892,34145362543),(893,1995550385876078205513),(902,34425137384),(906,32936921749),(911,9024618900863165),(912,5586648824694726185),(916,24467505721),(917,27836910751),(921,2153160792835913755780),(923,14183645110865),(924,17066897736249),(925,28361698446),(927,27971652747),(935,2364178425472197347848),(937,10874888945692),(940,17626207213756),(944,33477200549),(946,47743015),(947,9293627412716041),(948,6886012572810378299),(949,13449243307596862),(950,13449173917031486),(956,24199113355),(957,8989291306385038),(959,17626477227246),(960,17626477227198),(961,9024754719489166),(962,34425133797),(963,17557085609150),(965,26267918594670),(967,32930613897),(974,33319871041),(976,18420581800452),(977,17694793522879),(978,8918777706080789),(982,7009925527627107332),(983,17333967155740),(984,18425010459657),(985,203559),(986,276136600307031751799606276),(987,208749),(988,2183723492885955119),(993,203529),(995,207625),(996,66187393),(998,201485),(1001,207629),(1003,199439),(1005,207631),(1006,1108825958294313782799),(1007,4186670233060135433),(1008,8775229331048584),(1009,163),(1011,203541),(1012,20550885053444),(1013,6146009968129091592),(1015,219929),(1016,199475),(1020,7467417659795996),(1022,3396511017660887113801),(1023,10105482265775118),(1024,219935),(1026,204577),(1028,201509),(1029,1145501828419631200260),(1030,3500504126224409732),(1033,47791167),(1034,2153160792698059561097),(1035,34558303977),(1036,4258730649459182220),(1038,23376048437785),(1041,217897),(1043,199467),(1044,3908425618297865),(1049,32139219109),(1050,171823),(1051,17414668774036),(1052,4547101271830858304),(1053,34125177409),(1054,26883462793),(1055,2182736953254110237),(1056,211767),(1058,215863),(1059,10527769230595599),(1061,222007),(1062,204601),(1063,211771),(1064,4475982331013661),(1065,17075374237876),(1067,1211263736783643927217314),(1068,162603),(1069,64856729),(1070,16039743163045),(1071,54041629),(1075,3840053628377610),(1076,222017),(1077,20080732949013),(1078,2999563005083423349252),(1079,203589),(1080,17626477992636),(1081,32138433195),(1082,7444245549811274778),(1084,189257),(1085,2310107476485237277),(1086,219977),(1087,3696905451475977),(1089,213837),(1090,21240017472),(1091,174925),(1092,52772505),(1093,211791),(1096,217935),(1097,7118946850904203),(1098,17626208790748),(1100,4258729885460361228),(1103,2273154701721233337481),(1106,4402985264509692548),(1107,34156380700),(1108,208745),(1109,215929),(1110,201581),(1113,20492642438671),(1114,47797927),(1116,17136699139225),(1117,33876410956),(1118,4258020146002547209),(1120,203625),(1121,24474904215),(1122,5588935808879710742),(1123,4512023977606616235),(1124,1792762621681473227908),(1127,3948149370017293),(1128,2292093695781527081),(1129,8175715909400617),(1133,217969),(1134,6838365632402564),(1136,28506688165),(1137,3825396124950215189),(1138,4582495519531408516),(1141,33480354509),(1142,65073217),(1145,4439367835577029255),(1146,127096),(1148,12527377612857),(1149,17143959761079),(1150,3970782161138690180),(1151,8777843493670038),(1153,31998188191),(1154,17480424174231),(1155,13449174318341663),(1163,129148),(1164,32139222187),(1165,2199348511588986419247),(1166,8175715633625129),(1168,8318177033165452),(1169,66143805),(1170,11548249968366105),(1175,8738114199906857),(1176,42810433),(1177,14183645110353),(1178,3429362083382720559),(1180,1182847401804331507229),(1181,3392979916565015077),(1184,41494664),(1185,2995182450250107400),(1186,17004902058142),(1187,4258020146002547237),(1189,27017948308),(1190,34156703423),(1192,3392699689545527343),(1193,31192879769),(1196,6626091433228329),(1197,17557086395582),(1198,34560138943),(1204,17556817173694),(1205,1792582477283928380548),(1206,20493313527306),(1207,13449174318350895),(1208,66617919),(1209,9436913024114189),(1210,2254256392050116422181),(1211,2180108496390533697039),(1212,2198916166027973785647),(1213,2310315555570870810),(1214,2291808919583746607),(1215,13839098262154),(1216,8776192876166809),(1217,2365749660863051692194),(1221,2328784009775044192423),(1224,33856741934),(1225,3283971788611794968),(1227,21238153756),(1229,9023990740877365),(1233,81048),(1234,66126382),(1235,12527360829992),(1237,17066629300793),(1238,4258020139957767717),(1241,33856741916),(1242,17556815048351),(1245,17066629296692),(1246,8813030826404499),(1250,3826243860230861848),(1251,23380213668425),(1252,64828040),(1254,8776605868591748),(1255,7436845706672183),(1258,65077806),(1260,7436841672275993),(1263,4439755275991593622),(1264,4439367835578887830),(1270,47008405),(1271,23581),(1275,8917891906114700),(1286,57384),(1289,46),(1292,40),(1296,34273578143),(1299,8989434392459452),(1318,20493045880330),(1330,112),(1340,34291970773),(1341,6414429654905374),(1343,16245767616140),(1352,4186668992894640157),(1357,17413998741644),(1359,34010927812),(1370,21381067406),(1371,17143954774724),(1373,17626476936372),(1376,1966246616686926340),(1378,17626477228734),(1381,25414952597),(1382,24199098937),(1383,3840668213714445),(1388,16245358414491),(1389,66709231),(1391,13760165368384),(1393,8985096188935830),(1397,66940575),(1400,31320788633),(1402,2310264362924567259315),(1408,17626207213791),(1410,14592731589266),(1411,17625670315673),(1414,4402209556885172277),(1418,9023988857634869),(1421,3807312189445138980),(1429,4294759441364491396),(1431,26746785910282),(1432,28501420683),(1437,17144227410085),(1439,2180469701360006502968),(1441,8989434381430425),(1442,14592729757333),(1448,34132753978),(1452,4620604877225931406),(1454,28501420679),(1470,4493410821315308682),(1475,4547101556921633338),(1478,4547101556921633308),(1486,8918855859934362),(1492,8777842277298838),(1500,17626206939836),(1501,4439367835569164935),(1502,4617957640685776437),(1505,33341614109),(1512,8775230137141384),(1515,6633810030397002287),(1517,1118066744190846397993),(1518,23391085279769),(1519,8671805038210191),(1527,27690285071),(1530,15209858668683),(1531,3212414830327654950),(1532,15972892217385),(1533,1211263826644805385549986),(1539,33468264969),(1540,31320526470),(1542,4294723848974705796),(1543,17276559788172),(1544,20417887773),(1546,2273154913239781682308),(1548,4402210521105330229),(1557,3522015595076106),(1558,32138435755),(1563,17626207196860),(1566,62745767),(1567,62758051),(1569,3522015595077133),(1572,7473339247702660),(1576,67500255),(1578,8812479994764970),(1600,17693716627132),(1602,27832958614),(1611,150281),(1659,61172903),(1683,34559090367),(1688,27432946341),(1694,32930621074),(1695,8174203805159465),(1698,4185614698131509797),(1702,1921456566119264700936),(1708,153357),(1710,9059252440496820),(1711,17626203261628),(1730,8883537139820723),(1731,2143575159334322085929),(1732,9024618758498456),(1733,10915477798539807),(1734,4295601049061874729),(1753,16929599868057),(1754,4620003850234953805),(1756,16383610035910),(1768,8811239142405263),(1804,4185966406041653301),(1805,66707173),(1813,16791486146613),(1825,4620287392188786801),(1839,4185192337487710217),(1865,4259572110838493225),(1867,65136361),(1876,4294124130061024309),(1879,13237654560997929),(1882,4258727687518986293),(1885,17626205091995),(1888,8601229862164533),(1899,3429009824099616799),(1908,4401787484004968998),(1919,2253931786957059811878),(1926,17139789556377),(1938,4258024965102663224),(1951,2198915532426882080271),(1962,4259573071972954162),(1971,77855),(1981,4403828994703911461),(1994,17557489019545),(2004,4620005501105905720),(2006,14940098106510),(2008,12599598592648),(2050,20080727443977),(2058,2365587074143080468541),(2059,12527377613369),(2062,13449243306257967),(2063,20079519484420),(2064,16654588274325),(2066,33327493240),(2067,4295746327954907708),(2068,13238136269205017),(2072,8918308121838754),(2073,17075374771400),(2074,25543124622),(2076,33460399240),(2077,31998186126),(2078,27836912270),(2079,15695473642133),(2080,27017948296),(2081,13833189533832),(2082,8425243860378778),(2083,34559094463),(2085,11759150178277958),(2086,33214536895),(2089,4511425704489727115),(2090,17075369240229),(2091,9024618896928981),(2093,17626478013678),(2094,3363148210608413108749),(2095,60378767),(2096,2310108304884669001),(2097,203557),(2099,51734693),(2101,199463),(2102,187149),(2103,586580704477758832776196),(2104,40026002959),(2105,33348768484),(2106,32139233480),(2109,15696548432516),(2113,17693045019327),(2116,8670639898856598),(2117,32527967890),(2118,32527967893),(2119,9434640178747908),(2120,7085755747341444),(2121,12815647311435819),(2122,8178677569393288),(2126,14595017222802),(2127,32128198311),(2128,17626478013630),(2130,32930621077),(2131,61165199),(2132,24474904213),(2133,8953285384947852),(2135,33350341350),(2136,17556950864025),(2137,33191962760),(2140,33348244198),(2141,9024618093459611),(2143,17626477194911),(2144,34154073259),(2147,28642218644),(2148,17625670871253),(2152,17549015999641),(2154,4566420599288202402),(2155,29039080084),(2156,17626477220583),(2157,26268053304887),(2158,4295746193206367394),(2160,215893),(2161,170825),(2162,1876493624525727752),(2164,41757835),(2165,213885),(2168,211839),(2169,13378874294433309),(2170,33468265108),(2171,34283548319),(2174,33460399252),(2177,4494221511301360290),(2178,31870799048),(2180,16039743163012),(2182,16797136956100),(2184,32805067465),(2185,16797136956052),(2186,17143954774676),(2187,27836125855),(2188,34291970750),(2189,8989294401258658),(2190,7444102608460735510),(2191,8777913827689634),(2192,9024618089248923),(2193,34022468244),(2195,9024618095294652),(2196,31332602023),(2198,34013014681),(2201,9024618892720309),(2202,26751087758),(2203,8989020060222626),(2206,1025255083605281739782),(2207,213819),(2208,4472477100292633),(2213,6836921314120841),(2214,7224499296082059),(2215,52769430),(2217,28635902614),(2218,28636426900),(2222,54366859),(2223,1948551218563944980),(2224,2291601657314299973782),(2225,13414050599303224),(2226,16797136153241),(2227,217903),(2228,196399),(2230,7613180285632153),(2232,33468265096),(2233,9024618900871373),(2235,23380884744733),(2238,17626477198519),(2239,23932512403),(2241,8595172856181257),(2242,219989),(2243,26749511816),(2244,2364142396675182580260),(2245,3027305320353377849926),(2246,17626476964056),(2247,17557489051864),(2248,2365677497923269665942),(2249,20080190573060),(2250,605581067506067865378872),(2251,9023569685422648),(2252,11969020535539732),(2253,7226149638314630),(2254,13378666515169851),(2255,6777925768231022121),(2256,8670640300698771),(2257,11056628142729757),(2258,17625667169945),(2265,17418838702235),(2266,8918925657080994),(2267,13484419343480888),(2270,4476205872890349704),(2271,20075361880580),(2272,1118157804029904973844),(2273,1876493624525753364),(2274,31333126309),(2276,8777841881485974),(2277,64828052),(2279,33349817060),(2280,7613938893686920),(2284,4439684908055106198),(2286,28628559496),(2287,32527967883),(2289,16383207119558),(2290,4620463719910828722),(2291,16863704746628),(2292,17479216475278),(2295,6836922120737924),(2296,7613177734705813),(2297,261619953289292855430646852),(2304,23380213643801),(2305,577126495305366597022732),(2306,3898618669983928453),(2309,4313724856513947827),(2310,612804715951486085588665498),(2311,1043666891110413513750),(2312,17557083483807),(2314,34273584287),(2315,15696143915593),(2316,34273574554),(2317,20081805642249),(2320,17144349288627),(2322,29032788616),(2324,28507736741),(2327,17626477228782),(2328,34291970798),(2330,17557489045720),(2331,8918441256908940),(2333,30917873295),(2335,7296518382493316),(2337,16864778488452),(2339,17213353486002),(2340,10915890115400217),(2341,3885349735820743971396),(2344,29039080072),(2345,16383207118025),(2346,15902170780814),(2348,8318657663932555),(2350,17350658477748),(2353,66428621),(2354,6849983777409644604),(2355,27971656327),(2356,2093475991198667276),(2359,6777679134029016629),(2360,16313948932745),(2361,2365749697146938036377),(2362,4602202692574348450),(2363,3523669570906149),(2365,4367909821669803170),(2366,13449243306260015),(2374,17626204326588),(2376,9024343482675401),(2377,8883330574543013),(2378,2292093695784419887),(2381,3898442266671648901),(2382,27824829590),(2383,548792224456107534854156),(2385,2039292057778137096),(2386,8213862748890262),(2387,11970669802986004),(2388,15696548432533),(2389,34154062535),(2391,150285),(2393,17556546639550),(2398,8811378326978195),(2401,17626208770748),(2402,4475784073818229398),(2404,49888915),(2405,17075375286452),(2406,25543126031),(2407,27971654791),(2409,8847524773337796),(2411,1922197201079376878724),(2412,1922197203003926977668),(2414,4403268670215775896),(2415,1211263844870033907480738),(2416,4619157495250710548),(2417,32138447566),(2418,32930621083),(2419,15147331832453),(2424,17066905104435),(2426,9024756743525052),(2427,32932980379),(2430,28494080647),(2431,28494080651),(2433,8601642183781028),(2434,26883205769),(2435,17416687291012),(2436,31326309001),(2438,17139786148505),(2441,3500503850672786564),(2443,31328406153),(2444,34022468292),(2445,17349448419532),(2447,16860746704530),(2449,6626916070092853),(2450,20079519484429),(2453,1804118820297644554),(2455,17625670865049),(2456,62738063),(2461,10351839440555529),(2462,9292596612697092),(2463,122591),(2464,114367),(2465,20218434833935),(2466,10351222039006729),(2467,17475970563631),(2470,20492647683599),(2471,62738054),(2472,62738057),(2474,8986886527348377),(2478,20138568193028),(2479,15146913442949),(2481,28105611337),(2482,9291426235685385),(2483,61165190),(2484,61165193),(2485,47795849),(2487,60378761),(2491,17626208524469),(2493,11759356201950734),(2495,7613177734705810),(2496,13237654558633497),(2497,29173310630),(2500,39861789),(2502,27836125838),(2503,14867740567176),(2504,2309826416381565454),(2505,7516303142908367898),(2509,33065617046),(2511,28360124552),(2512,4620003018081868344),(2513,13353360104070),(2514,17557479561867),(2516,2256064898357547549),(2519,1182847509348702779448),(2520,13766353039497),(2521,4602555018545043646),(2522,4602555019621144766),(2523,4620463864878575817),(2525,16933634019990),(2526,9024756740372668),(2527,16383071558791),(2529,32930613892),(2530,6147208857128571930),(2531,6777925769438981673),(2533,17209454072986),(2535,16040145816205),(2539,21380013195),(2540,33885114060),(2542,16794286620),(2543,15284770008231),(2544,8918651709779618),(2546,64309909),(2548,4620602260527876796),(2550,7297070828166278),(2552,32930613901),(2553,8606479903),(2554,11407241090701833),(2555,3680292820183166989),(2556,11759356201950751),(2557,16039743163029),(2560,17074301029576),(2562,17626477223095),(2563,8354461990884038),(2566,17479216476814),(2567,4618590962878550584),(2568,4566279105339288226),(2571,9024756340321438),(2574,4169151857939541654),(2575,6777925769848187433),(2578,12815647305127461),(2579,2273262788112289967247),(2582,1043666891249865733142),(2583,2273262788112292355734),(2584,1182631125187496283150),(2588,39879199),(2589,17557083487415),(2593,29043274376),(2594,20080193718788),(2595,16247378778764),(2598,10281883818543625),(2599,8211797789710472),(2601,10066998415078414),(2602,16267907648),(2603,8945497771111967),(2604,17350251357876),(2605,12390349482628),(2607,9024756742478037),(2608,17626459618958),(2610,2309826000707673631),(2611,18427024251396),(2614,18425012558346),(2615,17625670871193),(2616,5444222898795205134),(2617,3212407602299556390),(2619,9293627406424585),(2620,32931145907),(2621,28367202948),(2623,31320001161),(2625,17350656381644),(2626,21247109770),(2627,7612355522146952),(2630,66711681),(2631,20493050336783),(2632,16386830994574),(2636,25549422222),(2639,7638342180358),(2641,12814753958240844),(2644,4439755276799274151),(2645,20493049026058),(2646,20493049026061),(2649,34556714175),(2650,8318657665536652),(2652,52769415),(2655,5784807208299028009),(2656,34426678943),(2659,8775501788295826),(2662,20080727443981),(2664,21381065869),(2666,50147991),(2667,14592593963652),(2669,3842111726177807),(2672,33467740819),(2673,5444329621082098702),(2676,17349179200204),(2677,2143215012239865051183),(2679,8776879538801800),(2680,27567404677),(2681,33460398227),(2682,4205392174315573398),(2683,17140733536921),(2684,8918790502188194),(2685,8774264564563609),(2688,17139791915668),(2689,4638654459053193404),(2691,14818745019035174),(2692,13449243305475131),(2695,34288004767),(2699,67498207),(2700,16797136160921),(2701,960764735757178124825),(2703,17626477980839),(2708,15834514535048),(2710,4493411031109430934),(2711,17479216477337),(2712,14328575312840780),(2713,17625670339269),(2714,9024338912186565),(2715,17139791915673),(2720,8918854247750298),(2721,27835858079),(2723,12939161532441),(2725,67497655),(2726,17418833472196),(2728,2310249450926533145),(2729,17557489020575),(2733,6849983638351935005),(2734,8597929985077813),(2735,34273574542),(2736,8318177032639628),(2737,17552106155673)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32241,get4 s32241 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32241 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f1c59e8184aff1678afd014c59e01453bb0b09f11228d16222886bf1af93ba0fc83f66b953bb8c49d312e5c1da2e54a771678a754dfceee70d48c32309475097c25e099809aaa6534f27289aa8e852eb16c85e65b044fb13e92ea74d44fb13e850275b4afb4d385b217585e24df493324c802a2be53971e48bd947bc4ce47b538705ea8ae55553735cc974e23d97614d5d59a4d595d14dbd36e50385b2515536f17585ae501535f4cf98ce66884f2654533f4cf963663b533f135850a65b532f66b98f613599754c5c2964d152cf2808e214aad2aa6dd84f26d552ab135850a6d6529b864a8de09951fb47e9e521359e3947ec50a13c9e3147cd73200a94a9458d1f247e83e245851fb6b983da74c4f2773f9d6e1379d1d376c59e376a1a937ac07e94d4bfb36992991dcc6863c9863a1dc44db2fe84d928ccac2971478b28ca5a5036c78a06e80d900dc03604288260b44ccf14fa11a33d8ebd2eddaa277383ee7344a6f59e88bf00a9449209c59e00b8a6d1edc6768be90251bec6fa00947475bf96f21c796f519ec63a3488de9052cbaea3240cf0f98bb5031c0c636f8679031c4f62a1891e27da6aa36f8296033a7761d186ca05280c6a42931625940c724789f69aa80ce2a1aac613d8cce052814e1d18eee050a74a209aa321ed8dbe0a5a77603181e9052ccce1d18eee36f8296033a77627daac613d8e464aa8a86247a6aa2a7973a28288be848a74a0528826a8c80c692851e732488f2352d0be5304c935d0802a52d48bf13d8a860a589f6091896603182dd1d1cdbe03382969dd8e46a1d84f68968a862a78c921c2a1a1033ccce3cf89f6ab18e464aaa25a2a1891e9aa8a9e0a591e61e280ce3528eee22f88c6298a1a21d1820e4cb47472a7891e3918a86298a25a091a90a9d29a7a846aa322b2a07e2a188921d192cd35ad7029f9954d352ca86ab184f633391e624789f69aa92aa1e291fa8aa8246014a74a2a78e462088a620538826a8c96563528aca240a07d352c91e27d829636fa2aa2a7a25a84682a1209cd6a3528e962098afd47ed2aa24789f69aa878a3918a86ab19ba2989a4c647e40cf4da86ca03391914cbda7a25a51e724789f69aa84f61e38a9e36f91e6928531359e926f17995c9333ce462a18dbe82daac624789f69aa84f682b926e2a7931233382960a8531703182d149bcc921de926d4c4ca863ae977293d526f27da0ae2bf8d4a063a4e548fd26e00a923d4c3cca232a9fd94c2db220f69e214c0d67a4b5c6465c044f78aaa25a0a5891e27d824613d52cf2a18e963168756a8c44f72b6a11a37084f60a852cb060881a4fb52af63d9a320fd98353efd58600a940108ecfbe6c39a9a08e52ab2a182969af529f17585de5075293355960d230c8c253a493f0648a8224f527f23e8baea8d527b359956d235c2eaa294303606830224188d549de8f289384bd2fee6462fe84fe1349c1d499dab61389a6d496ca4e290a54a8da52538daa5bd2eec9f62ee40eb27a80e947cddd66a983ee735497f25f842547bc4ea854851945fc55e0818551376c9fa376516f36a89fa94851630f59a851afdd7e7d783ee6c8427717383a280e86be09daa0e48546b71af8c721ad506b9bd906aa714f1b3c6a9e9457d3be2f84b9b18d8b992eecfda2ee5147268a88544fcb7e8445137311a06288fa76d442c0267ee48c338e8d9a230509327a94e1421ded61839e71192d4e651d864a512506341897261919699418c65e193966d412d3ea0e893e1410dbae0c69cb140fc8da23787868604d4350d8c7253744c327789410f1c3c60f08ada00c84c1260c026012493f1cca22224f890a35089813fae8dea7c8eb13f6e7ca3c782d12c3cbaa1739f5d0b9c77a8ae82e5013c03e008804e0818b0e1e683c91adc6b680e4f7b0958d66786aa6e698855d3ddc6723d580393d0d5bea2a97353ccc91e355a6321f58e213c6ce0244f4e7b3698a024448e2686c899122cc28e8748aa222c930129bc01a00c8a6d39dc3166eb4e6f2a880ca39da7bd390ca0a2984ddb36aa3b1084ca8a39589ae0844dcf24197a1367c02a5d2864e5bd4d7b2cc9829358ca368904d470c59b4d29ac26215746df29a86dd349c8ee37346ab53d86a9343e02e47c4d07275a315333c0e29054c7b038a6051c4c71296b4c431c4a5b11c3c5d21c3496f17b896d30ace6e4994bfb13e92752e6c0e20124b0b0168f4124fc9fa24f46a71b286a50e9c0e20e94af3038a2652a3c0e26ae45570388555157c0e215745530388551153c0e21534673038867129bd2d6097496300a932d24ec0e2310410723c810522cc2965be42cf01f82cd14cc53257a48a357899ed1cbcf361cb47ab36aa3211e6cdaa4c54723038a3c91c2c75e90546ef11095b11b8c5ce39042771af82751ade2d2a3840273c480251a9c2a6571469f1ac8c0119bc9cea6a8f01038c66e038467b0a5a73518cc5c61a74483120906a22c462b2048902a23a59e8cd46274429765167d25a00a92c9) (ReplayFast.packedGroup 6 0x1bb84d676a83d650c46ef1bb9a760f8943113bc83613b544b657998213598d5505c67234f8d563a6a34a36b80e287aa11a5aea6ce6d953879f28f1e0b7536727daa3281fa2254d3c2a646143c716083c54b2c792049529f6cd84de6cf4f0f4f58f0d464d00e99251372a8951d418c4d61429eed05ed6a24e1817a19f812a546503f9aea03d406c68e85f500754b93d13cec8fa5cc4f2b1d7935d3a3c9fa44d4e773ce94c9390ca9aa17451f038820e12e450f1479c2e75b850e747451f1479ca21429c69147c5061479f4d32cc56a14b869a32c802a4eba2825db4cb30388cb25234e33540812a572478b4dc802a1e24ddb4dc812a5328d7623d955935dd56204a974d2add55e04a9741258d5264fc8286554434b04a8349230de3e13c9e911a0c02a4a742f31d78a0269ea1162ada8dd04ac96204a82f21a088c20c8802a18d856a5098d7653a86da38ea87245c848a18b94ca89f8f2a484a4f935dc96219c88c215a802a0d394524ce496325891d92add2ce2b28f191bdc69a16b86361bd48c32ad869a16b802a18d88c134cc2460144c0f0488a020b9c9060b94ab700a832225894e22ad86712b3cbae7884ab71588a771b3a231258c32225846ef63598da9ef9cc51a6c0e229b466727c8e2225787f5198d3e23c0464b3b88e41188c05e0df45c3199802a19844878368c3d084c5c24ca944616d9455060c43a023821208681821218f3e3bb808e3918a8a0da8c5a25d862219295560cf8b4a0da89aa51e83929738d81192caa23268a0a00b801e0bf8a6226d9191121c08e4388183121818212d81ce00e44b712d94e69ee948d060c08e12194caa30987a060462306d836a285a59202781d629d44870238eee084821a0da8486025809e0e480823b98f5635da52618889aa4d3906638846231bb8335121ceee28543434188649084c08e24081be2048e5696789ca08486223b78eee0d08a36121462353281bea30a7da060c182009936612dc02a5c0864e5da418315a942606094e652394761909df20e89415060c02a55081825c042132048902967808e2a28e4608484870bf9539060c02a1938eca77c408f023818224081be2048e5696789ca1e1903e323955630384b654e4183325808f02394ca121802a5db862206083aa2e69fca0648e75188cc6231b92065d3448753284863189206347448753a948e2ad808e060836a12183aa19c947619081921889fc9121d4ca0ea832228d8a82523943653392de1a6921a8b38ace0ac828e0cc819606f848632594c20d581c607381d64019bae6c9a0163e1805a02b88f603d4acf5238e320ea933aaa8944a2b389ca0a98e563948c967da4acf038948e0ea8ace94e8c952b3e7ba7f24ab7060922d188cc9656d8e56a2387861884a0f2c6a125060c08e28380e20604a0f023843a3168a0d072cc5a3ac418331681929618eb22958a8a3a38d72225a96a470408f0da818200880963d48ace0728f4e027808e3428f125328ab600a93724eb976e5cc974e31b88fe5724acf2808d312add4ca2ad81ca52a8bae5054ab73d38182027808e34281ca5328ab61e28f4e5328d0a3c48d1e3354ab746aa1e252394ea5308ace51d478b53088f652a41cb3d38182027953d060cf4e0608f522428a8a0da8aa231681922ad92ca2b48a4a205947a376843a25d4183406836a2a28f52316819206087e210ea7863af41832a280e23568ebe8d9878a1f881ca06091cb51e8331406c36a2a891c23d38f523558ec288a956600f818206b82fe8a6901a09784b247255674708f523d3836a51e956631681922b483a683355673558ec22a08b4e0da887283380e20e991d61678e2132cd33a53a94625128cb251d498300a930226054072b588165015557060954b0bfa299550c02a5da553b2a8a57a0da805253d809e222553306b97e954bc5e257351d73688daa4ff93c63af493b28092ce47da44112cd1d635989f224782a612c859e952893954ace4a3a39135547c2a6a0e55170099f1d544dc063bb9bf144dcc5244d46f7a5f86f5543e4221b2828e964833e06f821a845a1a119ec9da19e54d79eb8051534d4c638854a75e194d25358ba65294ce33389449542df123759fad541c9a227289c60a851fb47e9cda73984de7374597964859612e54fb0f8a675496c0267f14c173058afd167c59e4965253167925124fc59e24f51371679135406c59e4064feb1678fe918ac59e18a4cfb1678cf9472c59e4724d031678d011c1c59e1c143b316783b1194c59e1944d331678d312abc59e2ab46231678621289c59e28954f7167a33553bc59e5fd54c7167a23d42bc59e42b54af167a47d522c59ea08547b167a3dd516c59ea7d545316796854c1c59e4c1542f167a3e124ec59e24e542b167a7c1508c59e9d151bb16791b9507c59e9bf5407167a419285c59e28547ff16787fd500c59e93a53ff167a3694fec59e88153eb167a2954f9c59e86a424b16782494f8c59e89b53d7167a2354f3c59e8b651931679191)) (q (ReplayFast.packedGroup 6 0x4aa996e497c60e51b507324799ca4e4996a17f860e51c4fcb2478366470925e00a974a5d7970641c8fc9497c91e0d991c2536971a51f8fcb11f860e65943670d9891e9148a4a28a844210fa9690e5d74a00a94bd0d6c35a60b43674a283960d985361528096038925e1e4836a29389b226d8a2a10f842a11080023af8fca50185a24c399ca667996a61a991218385665a995a60e083e21f99825501c91e24a899a2dda1ba9a899ee92882614c3c9b226d85a24c399ba65e995a61498fe2c681322138566995933f00a96b54c3c9b226d85a24a7930e39a93c2436984a4cf98414f0d966641933f18385665ab530f68390da61d529f61390da6634fcb26b899a1fa81e61fd4dd726c89b6168899a3889a0e66399666419a0639a856637596ed0d9c4420d94937183831a00443674b687924a280e224d929e14e843e13387920d9984a613983a617860e01d8312004436713381323f298a6682998e659831a0198bf2183841e51a940a41585ee0d94fcb03884ce01b90da4e498b2667996a08dc60e004d46a50285ee16f82360048fc9436c06e2c6884e43680f14a7d89e66e99ca10f842a2c69852000884e04c830e995493710f929e110928a038925e293891e28a8ebe4c3802a4aa93924ed975e5d2933e24d53b7247937639a847e5e5539361a99ca0c698b14c3d28a49780e22938a2a3af891e4c3979653693764cf98694ddd34221393576838e6a66e53436148e6a61d530f4a2879217f930e24d8a4e28a928a0388ebe497847e17f87924c38e6a52f933f07983814c3c0e211f9a0e61d806e03c8b1a21390da4b6c42a000493760e893661752ab62e98760c699d94a2c91e24a960a4a2929f294899a26b87ee26da73e4d181d60cc528b26b899aa3f81e61fa525f2928a2a4978442225525f0da892a53da9722948a4e29289b628a9346242a1d20cc81b654e517f323917e08184ea29b519773b98ca0334df337c94c9323c55e1468a6d1e1c8da237878632351837c483e677a515b0a593bd443c8be511500746ea3420144fe3307910e2164fbb3cf90e13edcfc62ab4b7b3cfa4628c78b7a32093e53d9c9ba5414f27391950d3c8cfc653448273f1882534ec4ce34e45df1778f2509dcf2209d4d8b23d8d8939cc07a8df4bc30dc8bc1036c10a03643770dd8cee2bf48ff23d88fd33ecc5233e48ef1c788ed25bc8029c9422f9e2a331015c22e39c896e0154c170f79a9525bc96e4ed4abb52c802a5cf456f644991a39a98fd128ca4e2928c1615b99c5127c5f217b934106ac02a9a381aa50f44671199375004d04e3f8849e12880122ae841d3c9c02a16b946530dd7e25f98a61305da2a6898a612f0cb6a30548ef23b9fe926fc29636b8a024f0483736b92cd1bbc5de16e96bd199c02a17785da4d04467133925e4d540cfaae80ce11186ed033c466aae844a741883674080ce7428c9e53240cf1199d0e20d9d02375aaba1129d0630d91fa2fc8b1619989be6ee81d63c9884630e91964608bc20339a6a9a89cb926fc44a7418fba72ea6a269a83fa3d9a6ca3e0915a26f4f670ac85da401466711988367408c3647e8132aae844a7419c5632e8cb63c99d123d9882e21381d673e9bba19990564168f863ed928a079890e81f9a6a227937e02a9dae069528b1e487d269a83faa3b466702681d66ee8bf2459a69a72e9cf69a88eee4df9a4e955875683d8bfa1994f67aae84661128c3647e88367409d0632e8f263d98bf27438b164a28dd93d9c05a0799a69376c13205b4837aae844a30d91fa1199d067439c564cf883653292aa3769d0a4a792d9376c1322fc8b163288dda74490564178f664378f6e30fa0ba3979cfa3d58b321f38e128949cba11894fa69aa60a3c652db04c92da73e806e05b52db2cc87ce83a52ab119aaba1129d0620d8c3647e81320569c564a7816e016806e69a9cfa40acb3240a529f119aaba1129d0620d8c3647e8bf27438b164a2cfaa418cf6e2318c3d3f6e08a2bf4837715882e2138835376e0e24b69bba8539cb930dc42eaae48372119cfa9fd8f25119eaba14284d620d94ca119842e78e44671bbaaba1129ef6135850a71584666b081ce6f781e67b8959e32983d67bea6a276c446704c844a7bd83ee802901e3e983b601a84d6142816605b882e21388467b79ee2026a2124188cb63279efe7be81d66f784667b48eee2e649bf30d88c7397867120dc446aae47ab1ea850a13599711ead8f213798c91bbd2aa4a744ef66984f263442cb0b286ee0388fda19c8d523a48e9a3aa8d56505a8f2280844a3f1869a997a46a26c89be8e594c61b587165a2a08a5018a627548e2a207928a07994ca376930e7f542cb1bb80e23f686723a48e9a3aa8d56505a8f2280844a1a68dfe1b3902651284ee0b2968a8a788365dd87a920dd8da65884d666147ab0b28a023f182ce1ea8a621e393e628288c662a46ef0388fda19c8e9a505a8f228093920b8a65e0a498121b390261bb9d1a6b29dba0f694311bbc69a) (ReplayFast.packedGroup 6 0xea802aa4683461708c925db93ae19a8cfe356967a08c87465d3826a5cc88fa307912e42782ce15b85690b3c02a5cc8cfe3c4a34a2e4980e1b7426b2a6802a59e82321de86c20a58dae87aa3920b382691b0ca7224b86c215a88323fd8bc604889461c68dcd1d1c02a19a83464eb85c232482ea1d186c215a8282a164747a4683aa00a8d5a59e94164b5802519ac02a0d193ae5db85c232483aaa46866a25e883e5d38c6e23ca0961d1911920fc02a0d193ae19a89d65cc85c23c4a91a583856a1b083aa24b976e20c8ff61d1e27e1d14833235819604889066248dce02481e919ac02a5db83464eba91a0ea866a44b909e1d1cf12583856a3f1802a1c9856e59e47270388fe919ac02a0d193ae3f183aaa468f1219a869a3fa466b3c4a91a1708c9200a83464eb976e583856a29c8232307a3325cc871a0488dce5d38c6e17fd0a25c045df0c58025170c3aaa4685de0d1802a3c4976e4eb85c25af8fc6280a34a3548296167941696145c3356802a59e85c208c8cfe29c802a44b894225189d61c6953e5cc45df0ea834629c82ea00aa91a3c481ca18d869a3f182325db93ae58386c215a828236685de0c7815a17f912e15989162a583225cc89d68cc871a342878a35d876631b8996447921622a8a1a3b645ff072869a00a83464eb8f12a46960e15a85c25db45df00a976e3c4a91a583856a072869a3f985c3427856f8d19701072c3aa3c481c9159d16e27e8e1a3878bce36890ad152e58631687e1136c02a3d291c5128c85a8718d050d7cd26328a3e5035cbda882835d034c0d6034aa5a9ef435f2b18426115435b0d7835911fd49252088f2521441f4f493a623c93a10fec83240e43bf846a1f90e5ce8239643834f88efd0d7c35e77d83da6c1435f0fd8c150d6dd4e73183ea69d42371548a6d055c5de4ba95d216e95a9040dd7e73583ea6a140770f983fa699400f136a645000c43e29489b626689ae26c8a3a0d9891e47084420008a4a28a88965e580760038332079826a4d140770e0985e61a883e61840135e194cd000c442247892a0048076040801224783664708a4e2928a2a055823614e8ebe11f843e225842a000835a39a835e61798a6663831a3d7435f2ae971a1c78d9d0d6d8764aa835a68342371d78011055c012038875d040c0122478366470892a04085fe14e9a79040c91e24a8077025853609b401310e801210f92da672996a667891e0d991c26828a4a28a889618386f21d140132928a2a2478366470843e225836a2948a4e28e892a26b89b226d899a01d842a000843a004a7ca3af810204c835e08da76200381564fa435f2fc99ba659998e4d5860e134841e0afd0b217042379f2842a000806e21389366018396676836634482362dda38908dc9b22668e22671879e5df4103247836647084a1004c42a000843a2928a2a2478366470889604082be08d801261742bf0d983bd08dc91e0d991c29cf82be08d99ba4eca7ed08dc35a6299966663806608d435b2fc8b1a01b884e847948251b8faa190aa610afc91e0d991c200a82be0c698a6625860e1d142bf9cf99ba4ec8b05040c42a000843a3f28b4a28a8a52293891e0d991c228e892626b89b226d899a1338f1ea2c8d824e18eba5138e0641c8afa19a86da003833101dc91e24a89b626682be02580760d680e2040435b01d82be2928a2a2478366470843e2258a4e10a80020d78ebe0d684a361798526129342183970d0d7c096247892a26d899a15281010d6ca4e10a800226c89b61688a4a28a891e0d991c22258ebe0d6835e66e93c2663435f26c89b6168806e21389364e796d50d6ca4e10a891e0d991c20008a4a28a88963af930e04c937615b835a016935624d84a20d79979128c05a2938a2a3af8a5210a80020d9879e24d84a241999d101dc2be2928a2a2478366470843e2258a4e10ea7ca3af843a159a7ca2478366470842a000930e1c9871e01d89366129342183971101dc9b226d85a201d493704c8d9e8478f963ea904e3dba956283860e39a996d159e7ca037821626c89b6168891e0d991c261799ba6599a0e641998e3758e6a1598b920e596ce211a1c90afca4a28a891e0d991c210f88960af843a3f28f1e10a84ce0008c3661799ba6299966663806624d4c3726c89b616880122138c3601dd97a65698fe01d85664cf4c3726c89b61688c3662699520c6925d30dc07600a831a5ad988e159989501dd41252085be5174013247984e614983a6128076183874600a80110afca4a28a891e0d991c210f88962948a4e9cf842a10e8002436985e613985260e984a30d860e0af9389436c43e2928a2a2478366470889610e842a00089b226d85a24a293b243698a660582be66350db10a800221390da0c59412520945e03b85be5ff528b28aa73e292891e0d991c2225928a213933200a93a14a2d9ba6599816641998e18383e24d4507366397fe65e99961e7929d3f2ca2a24783664708a4e29288963af842a0008fca41c93764ed99da))) (q (q (ReplayFast.packedGroup 6 0x2f58be20558b722b741431a684aa71593460388be20ab814217742d70978e9a1a6843a12a935e04982d62e185310b5c13a3d4825e1a6843a3a69c5608584aa4d78ea204982d60a3831ea8c89f68b087d63ba983215986890abc0e22f58be205082ad0b5c25e3a6843a1a686ce4099831097c13a3d5414327f89ee099413b3848e0610e869a03886723a88f3e04e825e27081fe1778dca0a5814212e83be1c583aa03384d6755425f10e8e060b7813a19c8e0238481261a680e20b584aa09782ae3c6a0822f642d711f843a38182de04e86723cf8e8a3a8844a04980e20b5869a1b6817a636998614299f50b5e11a2b68bda2b98e023848f1a3cc87d61f096625a282d6170447f10e8e060b7813a0498e1238086720388aa209782ae4ef8bd90b7c69a0388f290abc69a0388ada952a11a4d7425f0978266008892a98c8f32399413b3c4812610e8e063848e0219c8ea23a28f3e04e94ca1a680e218da246715875e0ab84c62a8804a3c6a54a0b78bda8e487d61f0850e54f933a5338d1e0899c76176847d131c43a38182ae87e93450abc69a71580e2161413b1a680e22daa0ea04e9c561d782ae131859e461934e13b44c71a69c560388ae61c284be2a884ed0abc0e21a69c561d7851e13184ee322934e8e4413b83a8b6a03885ea2948a460808dca17f813a4ef81430a3920904ec6720389172199828e0aba90a5a2813a050a89e98c46672918a524ef45ff29480e214784c60a5a39232245eb03885fe08185ea37245ff3f1869a4d7a48e12a8fd917ac75e846a1522b9829616745df0a6828e37245c32238fc226e877a20a45a7199949617a9329167cc8a2a688b62984587461934e4c5456f1619185159c02a1a697665af852e58b86a22d845330a5aa9616844f301b8b1a213a0dd12ac7aa12a44ef87a9345137c69a00a90f65d9426b1a6834a09a802a25844ab13b9955101dbee13c9bd50f4c34a54043bf1b5871660c41270f48b2e0498b320ef8f563a8aa322cd8aca0a782160c743d32cb81262cc83be3d58ea2a8c80e23d484062b0aa961a3a8760a585a69b7a69e2f896ba82143bf10181262cc8b2e2cd8aca2b080e238486723cf83d20a583be45c43d319caa9a1a680e212f9c565ae83d21a69c563f1942e05e84de77f4407049840614c829612a453319c812610185323cf86d914cc6ca22c8f51101c4062cb8b362b2829e08586720c78f3e1b4431f3c4869a0c0948e53394e2348831d137ce323b2802a04a9049049cb2e2cd8aca03881260a78406099429f1a680e212f9c55049c29e03893462a88b2e2cd8aca2b0869aaa582a61b286723d484461018ea23a28e122f38266715a1161d78032008820e2748a62049878e22e88ca07a429f038934610182662cb8b362b2869a0389c5612fa116aa5829e853a069101cb3219c873e98c8be10fee04a04f95010eac50a13791950e7c14e829431f518869a22691d22ba852d0c0c69a00a97865d982865af426b151812a36d422f41d948e072c3aaa46818e35681ca1128981072c3aaa46818e356898200aa91a0ea818e355975633f81ca4eba40244e904644b909e356967a29c89165db8a9209a85462a88fc63c486363aa8e925c08cb20bb8e3a36b82a643a880214c962e1a7840a08b8e2616889fa0e7973250c85e2101422f0a98dae35485a22dd93e63088c9688b8bd9072e91a09a854622ca91a00a83aa063976e15a802a35681c9063cfc600a976e0eaa91a3c4818e583872615a81cb59e970207290a1063c18e00a8fc609a85460eaa91a3c483025d5831e08b844a177422f00a8f12a4683aa09a85463f1818e0c097560c793ae27782223248a7a159976e2a4a6ee09997020bb8e3a08b83fa378aa6a725422f245884e20e822d0c0c91e27ca6322a1a2460c0809a1d5856e1128cb23ab91364ff456f3ac952a3ad431f00a93ae0638c921598fc65db826a15183aaa468f1224b822215b89fa0c783fa3118c525318e1d0fec9fa2a88eb29bb826632c98b27278dae0a987c2385431f088891629e8a9200a8c263ac86365c082ee38e831e3f98fee43aa1c20fe456f00a93ae0638c925cc835349f9431072cc7258b418fa46802a0d4973227e81ca3f1976e09a85460ea8f12063856e2938cb236b91363858bce4ff435307286360ea8a8a00a976e2a4826a151a91a3c4844a063970238b82ee15b93ae32c859e27c97560d490ee931974e4929431167cdae3c48e1d15bcf120638e4a295802a5c0844a1a680e23f18a02583828e15a84be428848e32a8ca27b9859e1118b32313456700a83aaa46856e159a4c64dc45673f18f12159456f09a85460ea802a3c48c9223e88f25cc974e88b82cf28b8a5638f986d09ac26a0ea802aa468f125db97562a182ce5d38c6e9c4a9ee4a4967a17f85690c0ca8698c8d5e6af8dae32c42cf00a9822a4683aa00a826a5d5a632891809a3f182460b389064a9830252b8c110b3cf120ea802a09a9756a46a4c62a1a632355aa664d9426b) (ReplayFast.packedGroup 6 0x8ec69a00493364ea943277483a2117823a0739f6213d946108ec4066ef420710e813a111844a03883be1a380121a683c615b8672a2fa2e63ab8a2e0f4943239d8206119826634d83b670f420708192961438c2a0b481ce7d682d9081cfc608196624faa13a08e9a7e1598cc25e643d303883c63f180121a6962a5658206099966240693ea45883d10efc0e23f180121a68636a4694ca112844610b843a04e962a4cd820684586721b68aca39295b6012a2e63ab9c862a19532124826695493ea1a088a20ef45778e48a4a9c6456701d823a59f9d2514cc2ca14c801210e8dae063869a0388aa20a9901a168859a099822e1b94533004843a063869a03882ca0a9901a16586721609b1208b826658aa5ee0cc81ce45894310b2c18e4d142032d6a9b5063c2ca038818e080828e2808cee2af451f004a82d13dc02a3b2825e6a29cb9080c20203880121a38e7a0b242032808fc613d82caa97941e080a2fd13dd41606342cb0b2818d08bc22e53244ef28da175063c0125838a02038869a8c6a8de3868da28e58b6681093365329076063948d137c4b600942df1098c9a95942870f69e1d09cd132210967e7cf407769f83f201d425f364869904acee6a13412700a96be15193de3b281a21ae8ffe23540cf3bb987a77d401319c80e218d8f1209780123cf804a52340133d4812a00482a63a28dbe1b2a4225ef833d004c25e5238012038825e5af93ae5d980ce049869a087852e532848e09c84de7a94013097976603381261a680e23c482de5af84ee0a1852e5328012123a1525728baa7a944ef097948d137e15271b42df097948e097976603380e218d8f1201280c6532975613782732ea95c9033c25e1a680ce49b9765033c25e04a843a3a681261a680e218d8f123cf804a51a80ce4ca85e250340cf2a8883624e96be12380cd09ac52e19f9425097c25e04a828e00a8ea20388f1214b84ee5098f3e3c9827219f94e29af8269097c02a04a81261a686363c4852e4ce85da50c94ca509867e1c090c2432a1e2455a4fa53a8f3e42494e29e38baa15a86ca097412b04a8e9a049869a18d8f120b7851e3cf934620d853213d946914cc51e3cf8f122e6451f3c4862509ccfc609c8a1513dd49e4bd945513bc02a3a681261a686363c4852e53a868613b94e220d856a16ba36e86d44ef00a94ea14b87721a6423308c9785004ce9a25a8011124c69a3fc976509ccf3e09c447f4b8962e1b19701118c0e23f19346a2d8ef247243fb81294ca2ea83f90edc3b620b84610edc42e71184466ca844a71c843a7088b1e2fc83b61179bb611fa99a418902111fc3da0739a590edc42e71184466ca813210e9c221129c722c78bf20ed949a0f7905e71b8f6e0498c3e30e9c7e3979321118c4466ca843a708842e711844a71c8462718845a0ed83da0f79a5a71b8126079a61271f9c6a7198cbe467446310b9c461119b2a10e9c2201a844a71c8b1e1188e5e50981322fc845e6ed81d671a8846121816d118c44a71c842e71184466ca847e118845e71d9bb60759c6a21191764ae9c7d11fc4466ca843a708842e711844a71c934a0ed9c7e0f7812671b434b08994cd09cc2723ed8f120c7c12a189430304f854509cc30209c812b04a854509ccf120c082723c497663a983033d48f121b283025238f521b28f120c086760d2831e14b434b3c480e2978946650e86f657d431f3c486763d486ca0c0826b1a6856a19e94cd097c67e7c9417b1a68126097831e04e853e11f817a4d1932e2cb80e23f188260d282522bd8d8209a8926339915a2f7417b19c813a3a48126097831e0389662254847e4d18b2e857a0e686c84f615d817a1248e3111fc44610b813a11f8b76857447f18d80e21a6812619c825e0c7813a14f84c6397844a13b84aa1a0847d13bdd327d99e566de8b1e04c8bf213c9f4238a8a1e1f7882e4588b5d131c02a012976690a852e15a86ee5de413b09786720c7844a049869a038933685482068468cf63ab8a86099826e0a5807e04e44ab1a68682572425f0978e765d942df0b782ee23442df1dd93f1097c25e1128672049a91aa2f82de0eac3aa5d542df19c844a049825e038a91a1a3a2e6324831ea2f826658082de085869a2e48d22276a54e2f191d2937856a36f8296457447f1799765097c672097a9190efdf6e74c9e566dea7422c88b5d094c25234c431f19c81261a682ae58a8e760c743ab00a94cd0c7c2ae11281260c7a8be5d5976652382ae1a68d2208c9c7a17994310c7c2ae049869aa4696290b5c69a03897664c4907d0abc0e22cb82ae0b58ceea3c9a7a360820a8aaa91a04980e285784662f88b722db99ae84442d7049869a0aba91a1b942af2cb81261a680e20979b0a3e486e5097c1262cb8e9286c8bd5050c3da6b7413b82082d22f7a119049c1420498cee2a34127050825e038813a049a39e12f425f10e82de04e81263d4aa2e2f58be22e194422dc8c7d050c25e1a6843a3a6935e3a8813a0498f5205082d6)) (q (ReplayFast.packedGroup 6 0x8139419055c0120239d3e0739afa0719b8a016a14e77a80ae0f6816e1e48ece3df8f8283590120dfa03e2a98b229a29fc21588e060559f1105bc0122f88e067c49fc299e992e90d408f10a80120719b8a799813211581d67e781ce6be99ca673808e1e487a27eb8dde4199dea7ef8b52414408f00481c66e29e6604c84560739afa01681d67e799ca67381de0239f921fc88423779dea08080ae03d8f823e6816d023c0120739afa0718456080809e075836a7e7808e91482064d1a3ba52b91e6532420706d81be06b947a0ec933a00a841d080c0124ee408f00481d607181de6e29e6604c84560739afa016882e080816a3e78f86081934602394dd081c0126be82b2a5c89fe03d80ae77aa4a20f0420300480260718456073802a532808e4d1854604f976635aa2e21b39f7d023c012496809e0da81d667299ce023818206b947a285a04e3ba87d5077c0121159f9e0779f9240c878a0cb9371077c0126e29f9e1c6884222394a200a972d063c0121e4879e1d59f9105ec012496413b00484dd038c01232340c700484ea08d40a71be801310e801100ddb1e0a19d79004c0a608b818e00d844a0298012038868e031813a50c8f92a2f82665ae866e135817a36f82ae8508202168417b00d817a1a6418f029822e00d81de4d1818e04e86721a69c5600480e250c82028508dbe33c420300d80e208183c60798075077c67200d869a715848a11280e200482022b28ae63928eae2a181de4068566a8f8232386a31a27e823908cc03604e943201d81e608141df0298492077914e5c082d65d54203029801203884be406822d05ec15614740c700480e2369929900dc0a60808f923a4822e05e844a004869a038943200d80c6055a8f209787b61b3829d01dc07608c40c700d8202029822e5108dbe3e48e92004934619b85a214f80c500dc2020298f92004822e038aa3e36f901a0ab80364d1425f00480e240680a61a68e765af976616e825e7aa94c90a7dd1a76e83de7c9423369f82324a19a6d08cc3f672f42136d19dbe2139dc9080c67234f8d560a7801203884921a3a45e14c818e1a693461b2987a2be943212f97ee0ed84da0d293264c740a710e80a608582ca004869a0388202124901a13d86e5080c69a0848202111421302982ca3f1869a00a821e08c8aae4eb4203029821608040a70b2801203883fa029818e124901a19c82120c740a70fe84c610b80a6004843a22884a9135c01213b956a0cd81d608144c70fe869a111c5a610bc0a610b80126b99e56111843a6de817a74c813243f9f5d118c1320168fd2a5643fb1a682ca00480e218d804a406802a0fe97661bb9c7e85484c50fec02a0b280120388636012901a5af869a06393ae19c85b60c7d4f297042cb0b2831d080c2d2029c44610e80a60049b7a1a680e26d0850a14184d66ec9b328529b5d03cda7a1b940a700480f208083fa11281e6073a012705846280c88a6a4f80a602da6ce7894463112801203c843a0569a3a68f83fa1a68b6a118a15e383818e37f89927d9850e2be44630049d861a6a0361429f650fec20203c843a004844a0799d8680781ce8048b12705822a80ca6a278983de2ac919108ad08e838420310b801203c844a7a240f310e842e00481ce07980f273a9bd27a08b1e56788464b98faa3dba9467a3a6a276783d679540f303c808610e801207981ce08a882e211a61275ca00e6889c0e0809e129b5a6de2b08dc21d5a0f627b812244d8e260fe42030f7820108acbf204c843a00481ce08a8f963ea904e3db8462231a849118dbc68389166762a6a2735422b03c808610e815a00481e6073869a001816e00a806a08a98f670e902a1189d7e06381223d0976503cc43a10b815a30981e607380122e59b6a161806e03ca8ce05b81326f440f32c6842e004869a0388f9e3ea90de3db80f21e4859673a9e821e5a9467a19e8e83a8c122cb8ab608188c2a308cf1165cfaa3db88c62834587004843a10b9e767589c0a2fc806aa338f96413a0e2459a0029a89e0515bc06a40f45670388fc6004868e198453300480e255d8491147c69a03886ce40998328549619143c44a00487de1f987c62239b6a27482a62ad44f7a3c9629124c0e206384f6124867113dc22e13d80e218d804a063826600485320849c7d13dc0e218d804a063869a34d834a0388636012818e53a85324e0931e1a686364be94c90d2c34a1a644930049b11101cada2b293fe25d40c301780c10f4e55e0e343bf2c096dd031ce920048f0214780c616842af9a7a0b5031c0e269e802215b844a00486da19c92824d181e606380c68a78e320aba4862e584463249b6a39d94ca11280121a68f3a7d49d6a1798cb654894950a7c18e038863e19c4207081801210e8e1a0388bfa38789fa08e83be4a6829d0efc532081423b2b28ada2f6420703883be1a380121a6844a10b843a04e82064cd9c5647e8f92a2f82665ae823a0f0a69ea02423ba6a869a4d783be2a7823a0558dbe9c182a1) (ReplayFast.packedGroup 6 0x8b97425328026523930252394f25d59f2a0d493ad209d3fe44a47e73f18b7a04e47d77cd9f4a2139131130d3faa3744073f584c1004c012101441b00484191f1c01222047c300495151edc01244247ab00489111e8c01245f40d700480d5152c0121524797004a7791e3c0123ee478b004a5851ddc01254447730048d291d1c012260472700491d51c5c01291b470b00489751bec01248e46f70048ccd13ec01213e46ef00492751b9c01234e46df00492511b1c0124ac46c300491ed12bc01212b46a300492f11a7c012358403b00480391a6c0124a84683004926914ac01214a467b004923519cc012438466f004a36519ac0125dc466700494ed198c012452463f004a15513ac01213a46370048c6918ac012a8146270049d75188c012aa34603004a9d517fc0124c145fb004a04d003c01200345eb004a7d1178c01297a45df0049e49176c01264045c30049abd16ec01294645b70049c3116bc0126e145a300499c5167c012779459b0049f79165c01277645870049f05159c0127dc45430049f8d14cc0123af451f0048eb1146c0123ae450f00499d1142c0127e845070049afd13dc0127ec44ef0049b8d137c0127f244db0049c01135c0127e044c70049f15115c01211544bf0049c8d12ac012670449f00499bd124c0127dd44770049c5d11cc012724446f0049e95112c01266c4447004997d10ec0126ba442f0049f99107c0126bd43fb0049fb50fbc0127c343df0049f190f1c01277843b70049b810ecc01274d43870049da50dfc01276d434b0049f090cbc0126fe43270049e5d0c7c01279842db0049be10b5c0126d842cb0049ac50b0c0127c042af0049b910aac0127ea429f0049fb90a1c01277c425f0049f1d08ec78a532423727e8bca84a4233204a4a908ac28a01442070048519080c20252585fa4ca420300a849d077cca66b641cb0048c5a0648455063c7de98ba612a808be105ec68a00a96be50986a214b416f0049d4a0f7910903ec01246940c300480567c740af2e994c9023c28a0b6405f1e48a1d00cc012023805e03e9afa03080ae7eb9b8a00c9d3e01a9bfe7c482c29b285423e04027004802503ec0120799f9e030805e00c84560239bfe6e2812e03e9dea08a9fbe05ba18205e925905bc0120178032115808e6ff9b8a04b80c20799f9e03e9dea08a9fbe02b9fae2d680b674f816e325817a7f18cc2506417b00480c20239bfe3bb9f7e11c8fbd05bcb7e2b68ac22c4837201a812e227940223688128c9856e532900e408802a0728fae45495c206988fa04f8bbd03ec0120799f9e03080ae0239bfe9a8a6de7efa04e2e288a623895e5030c01202b9fae00c928e74f40af00480ae2b080c277a805e00c84562b183ca00b8425030c01203e9afa02b8b2e7f0803274f80c2404a4367c440c3004808e6ff805e6e2803274f80fa6be83da3e080c103ec01200c9d3e0239bfe0179b8a04b81e69b49f9e77a816e03e9fbd05bc0120239bfe9b49dea0799f9e02b8b322e59f920179b8a05b84727df937e496416f210963d03ed35a08a40af00499ce6728b8677a803274f935a00480ae6be81e67e799ce6728b8677a805e00c84560239bfe6e2812e08a9fbe2da90e683a40af004808e6ff99ce6728b8677a803274f805e6e283da02b9fbe9a190363e380c34eea6c902bc01200c9d3e67399ca2e19dea0f6805e6e2808e6ffa0ea1e4925aa3b902e3e09fc27609012a26403300499ca6738032377820500cc01208c80ae08d805e6e2816e6be805a0239bfe02a81de7228096030836a7eb820205e9dea9a7987a9f2839a00c85627f084ce7c4950a0979f9208e80fa1e4818e40c886e18a423b04b8239097c05a02a812e1e7a8ee08ecf7e3e08f8a3eb8f9a42681a605983461804203004823208d808e6ff816e6be80aa030805e6e2812e2d39c367e4879ea3b8f7e3eb8202069423722780ae08cc0127ef80c20239bfe10a9e6611b8fbd02bc0120779c8a0258a32325817a77a8b820e6853602b82a905bc01205b820508ac0b611da27905bc0120799f9e0239bfe10a816e9a89e667eb822a7ef41df00480c208c816e08d81e69a881dd08dc0c20049afa085805e6e2830e0ad82d24c64233004820777a817b00480c20239bfe3ef842a4bb40c3004808e6ff805e6e2812e0309afa10a9e6605e9c8a019830e0598f96413a0e27efa6a277a845e509417b004842a79980c26be81e67e7805e6e2808e6ff99ce05ea8fe05b902a14d9dea7e48b967c4845e210962617b85be17c93625848dd2590417b004842a79980c26be81e67e7808e6ff9fae08a9fbe9a89181030c0120309fae05b8b5277a416f0048b3667299ce2e140c30049179017c43e0049d3e0769afa7c4805e0789f9e0239bfe02a83ee99e8f82404a4367f0817a48f817e03083861889fae7e484ce05b8e064bf8465080c32602b9f7d055cb2e0dd40af3bb9259023c01249680120239d3e0759f9e0739afa0559fae0fd80c202b9dea99881df)))) (q (q (q (ReplayFast.packedGroup 6 0x263816a29b92068968c92341975502bc0d63cf936a018976647c94ca2e980a602b823a05a876631886ca0a9833e065a86102bc6ca0a99909018d1f200a801602b94ce058806215a812a319933904ac0d63cf91f2005802a02b94ce058806215a936a0a982b22818a9e0cf812a0cd4063532802a0298d9617180624ce827a1ca94c293187b23244063509828e0cf94ca2e989e2029806247791b600a97ae06f94c1058c01647c94ca2e9802a02b94ce27880d602986ca3bb856a5098d9601891d24778bc62f991b65eb94c2067933a1008161067c7b2058d20632440af05880ae47c801627880a609a819e1b2863215a419f02b816209a80d63cf8be2166416353280ae00580a6391852e47c863a22f8d721c28c9223ea25a00a933a17d8fc639183a63098d722788cda8ca91be2628d9643e87a615a871a1b289720968a1502bc01602b91f1035c0a6391852e47ca17e03594f22a18af20588a6e1bb827e00a801618e87b606784ad09fc0a65af94ca5d9848e2e99ef1035c0d6391a17e02991f2371827e00a82ae2e983be52985c619c85eaa0794b90abc02a371816247c80a619c85ea7fd8c921c794cd09fcdc605880a639191f25328ba61e285ea3789ff5058ce4616e8bd1035ce4639781625d98fc6917878e09f8c8232186661108e4639781625d9a45e1e3827e3208fc6321866606f8da64f98cfa1a7a17e0358c9a007803e5ac8a6a12e40d706f82ce035818a47240d75328e4685f80a647c9432a8f8eca0358acd09fc16a02991f217a8c9224388ee5d5419f12383bd066c5c6097416b42f948502dc07650c4017532942602d8162397802a12d947609a94c238d8c760058a3205a882e30ca63600c416b0588e5e12d80a609a802a02d947638d94c231d801647c876608e94b6060816a06581d6071a86212083b20ed8bae2e88b5d05ac0b628c91da0588e5e12d802a530aabe3f180a600a91f205a933a280828e874943239ba0ea28493ea1ea416b23f9431005d4c2495924e08e8322135850a1b2890e07581e2079946220b84da13b8506066819e016816a3e78fa2005900a0bd827e125835618b82b624690a902dd1da058802a47c94ca02d920651d8c9223e872e069cbae50c40b750981be02d8eee0c58c8236994ca029802a2a781a61128fc651d82ae1248c4223e801e52d8426395868226889ca1bf42af06f89020cf8c920a9828e394815d069c1be00aa9321a240b702981be227802a0c8a8c21a282e60c283161dd82aa00e81da9a882ae0a1812e02d81a63ec8f9a532802a23e80050c5ce5e12d430b39781e60c1c4b600e42e706f8f069178a5e89a8ef50b3c1be05f8822449416300a94e200a94e6029852e00aaaa6518943605894f25338f3e39191f20b38d5a44a9432a8f8a8a0e894b617a871e78142cf00a94ce22f8266338863a11c4163aa98f3e280828e7ca80a622f943239b863a058422f123838507ed3d61c180b256241f730c8031074cc2611541630e88285057c6428b1a33904aca5204a40b33698eee3208c86130406701981f5029c0b23e4a91a3c48672029413b0da837207240b304e80a61e3822d029c0a6057822e02c976627e87e605780b25d9813a08ba4625238f123f1802614b821a191967a9bb8d5a3a340b3523974229e92be532816233f8dc604e822e391815e1e480263c483120c581d285f96be365852e191967a2bc9786276962e05e894244b8bc642091d207e93ae343827a1c3a702101857a0eb8b9e3308cb612680b294f41fb444815d074c02652383065d094ca4b0815e553934627f812292896be0a0962e1aea41e0b9974d058c15e058934627f812292881624d1815e27f948e532954e5d080260c1813a3c482ce1478dc65af828258b86ba907974e1de89064a9a4a6a03a0e5058d48e532974200983160c18dc604e822e3918f1244a8a865e18916299851e30982ce057a17e14b817a44496be36593ae343827a88b974e23c8806901885e184a23a440415f029813a08b8f124b0835e057866a2a187962898c864f1415f0d794ca02983525d997322e989e25d08f3a04e822e3c485ea5d58de2074815e309851e33f938e44e8bc62f991d21e9898a37b92c25d98e460588c82321948a4c441633bfa80a7f990b6343415f07480a637897563c4813a17a835e5d083525238a7a53297665cc8ba63ce92c208b8026128898e262876e1da882a0c6830a058815e8af880a07e8a267fe41fb5d99732278a33245094ca2e992c64af92c20098f123208c8607e8cfe819948a8e09fee59e84d231483767b641fb147a8024f19ff23378db23468f6a12281f920ad7325d083123f841d302997563c4813a0d7948e53297423ce973208b8e463188ca23bf89c620aa4d23f88cfe08582220b393ae074a16520ac0a6523831600944a38e1831a128435f02997420d4948e29e94ca5d997322e989e23ce974e201876620a9756378835d20ac0a6523813a08b8e460098f122bc93010d4c0a65cc813a) (ReplayFast.packedGroup 6 0x2ea9431049c0a6335412315a802a5db80a247a827650c40a303680a615a802a028976e80e921642295ca92486b64eb8196a0640a3036801627e802a3f1856a028828e048945a39b852ea438eca29b864608b40a315a80da02880163f1812653c893e48b8d4a0298c9249c852d049c0da15a80a200581a224280da00a8d4a3248eca15a93ae57285ca049801627e80a614b927291a922d068c0da00a93ae5d5822229c856a09e80165728eca17281a207e812767b812507ec9faa7787ea037871a13b41a300a8eca0f381270299dd63cf84b60df40a300589fa369802a3f181be241877a88ba07615d8a2e5728eca61e828e1c480a24eb8dea5d585ca0889c3d036c54606884f647a8a7615a85460ba802a13d91ea0a086ba04997429078d4a06883120d1967a00a92c24d189fa8ae890604892a608d99ee2f3a71e03681fa0148e060938392157434715a85460a082ea1ae812600a97429078d4a0c4922e57292c20d1a7524eb8c0e47a4313049893248b802a3b295ca15181a22a780a615a91f21408bae33691aa46b90824418bc68759b164d191ea28083122478f7a9ef967a1978032167a7b2882431347c802a5d080a65d58de23078312215412715a85461ae81a213d91ea4d1802a5728eca0498d4a240a4ce0f0802a4b0878e48b841a59e865e16c837d106c902933a9c253d841a02ca3c636381ce451441b35185950caccfe344922e0b9ca8a316841908cca022de41a315186d6029856a00a82ea0a086ba0b9848e80e921e400832a06581a2352881281e890296788de47c82329f69c362f695ca3b28bae77d448f00a976d0b9c02a5db80a680e8c72486912246d8c924d1a7f235280a604f91ea00a92c230391f2140826f16a9431092d3fe4f1853108fe45269889ee0278b4e983836a110823e17f8d5653c872615e8e2108fc4420278b4e983887a14785323918f51070ca9e36e89d1031ea2e5ce405702180560318b4e914a60e8968bb9031c05602180c6048a3cd031c05602180c689681221d440c701580c6048a4e1031cfc6015808603181c204487a201441c302187562b286e629b40c7021803e070826e2a186f603141c30818a6d015c086173823e015a0f61d48aca2d181c2099a3be7158a6d070cfc604380520738495015cfc60158086092817e07082e68f3810e12642e73f18086123424b17380560b98a8608fa61207394ca0e9851e14c8a423938e46109824a3d489fa41e43a750c8e2a35591ea1198baa71b9f560fb9b6e6fa9d220c3cb1e0c38512621424b2a1891e19ba2263bc897d08fc056173823e02187562b1907a10982e508fc5ce021823e83d8d6e154a9ae157423f1f68056984873e0b383a63938e4617a8f51015c23e938861211e87be1f4a6123f1805650aa1120a99345015c9ee3148c4617a91ea3f1906e04394ca50c80560928baa8ae91e67d146139388086314a60e08f85ce1848e9638a8d5602984661f09d3271f851229b461327ba5ba13a8a6d17acd563c845cf1109a6291489ee0218b4e983a61221e851e14c8e4e3918f223d445c73a18ad115ec62a3d48bca4ff451b55a93ad142c87683d450709f8e210c6d42631d8319140d1f223e8c9113fd1464d141633d380a6058845d13dc0a604f44ef2778fd68cc44db0299629135c3324d144d3191852d130c9fe47c44bb8ee934512bcb722da88e1128e9c22808d7e014449b50884972849345123c66e4729345120e4a21b0445f3d38039112c7f647c441b3918531101dab23d844034ad8f4d0c0c28e0eb41db0c09432076843e1be430350c84020768302384843e1b193468b88d7e60443031008f120c091e9100c1da10f841a50c844e10089aa3d48f761b18b761a9a15e91d866e0cc440350c840611289ce10086c5112c4061068aa2113a54a857a9a219b8f75106d4323848e02076843e1b18402101c9b6294a9a1100caa2a5482a61bf43bf1fc841a47c43af28494d50dec5160de4387280a9aa2744377110888d0d9c426115435f1de91f10d5c65622f435323a88fa018431b551802a4fd42df36f86ca4da818290c8a5e0bfa17e0b781ca3d5430b13d850213484fe8089eea14f9ca50bdc45e526427309c87d50b9c1da11542cf35c851d0abc95e361427f27e939909ac36e9ef91ba1bf425b24783664704027009877108eda7a003412753293de31d8125067c12247c419b4448015058c1e60aa412b1fc91f1035ca2e2958519033c9ee046a409028cdea02840af204806392991f1005c06212d806202b80163718f56a60806202b80163718f56029819a371802a0ef8be21ed40af58b80ce02b94ca02991f250c8bae57596be3b280d6167837e0a18be238485b21728fc629b93ce4eb40d745a987a67b8679033c06212d40af06f819602994ca47c823a05a8c76362911646a85aa5724063018962e02b852e05e80d63cf97665af8d9647c89e25328ba602994323b28be2173a33e03391ce47790822f991b61c386e215f97ae4eb848e)) (q (ReplayFast.packedGroup 6 0x72411f16d83fa72a851275e41130478111172c8da237876231887ae43c8cc5044c11201445b32dd9395167c292042a071093e9c2014824e04582d115fca2e2958531033c292033457b793860e7ab457721c83b9154cb6a4e54017509801652343a350983a215a45270b78a561e2451b4e58b722daa3c5142d02a0634243183852d023c242023450302f92c913bc64214b42770d781a209b40bb05880b9015c2760158281134cdbe2a7900512fc8120e444b30649535128cc5a147449b0d781a223842df06482dd125c1be0eb448f06b83ad106cb460b140cf03389d10f5c19e130a4490f3c35e09d40bb02e82750f0c0b20d782810e5c10208889650e4c35e23643879a08385057c67e057434727c85e90cad2660b243132a287c50bcccea0e542ef02485090bac0164f742df31693ed0b3c7921d342c71e487590a7c7921d442971e48be10a0c7fa47c42771fa91f109bc7ee47c42471d091f108dc7ce47c422f1f491f1088c73247c421f1ce91f107ec90a47c41a324191f1046c11a47c419b1ef91f1065c7ba47c41831cd91f1058cbca47c414b2f391f1050c7de47c413f1f291f1048c7da47c410f04391f1044c11247c411f04791f1040c9ee47c40cf1e091f102ec77e47c40b327e91f1028cfc62bf402b48a802a489407f2a78649013e0c639c404b040930a0fd8e9d005c02a005954e02881220a5804e8a9804e00a804a5db812202e8a9a02980a236f813e03391e9013c02a5d580a2012976e36f92c2048829602e80a604f91ea2808b7a87aa2e235fa29e5328216037807e50c91f22eba5465d08902013a9c212894ae5958e7e26b80b1013e1ea280804ea6340b32a680b226f40cf0a591fe247a1ea8b882460bc8f65012cec6029802a033967a1348049033c12203680a23b180a653280ce48b8f4e483960e4848cfe875a1e614b40cf03680a20488d5a20d8b9234b802a986975628080ba93198920339741048c0164d140bb02e8d49033cdf647c401702882a602e802a0298d4a3f180ce0488dbe005aaa6532a77647a97560508a6e8bb8d222f191d2a0f9431050cdbeaa986ca4b48c863208d4e52293c619ba431048c02a5db80ce02e8d4a029a4c65d0852e048852647c94ca31ca4fa3ce921a46d826d048d4ca02880ba35281be11f80a614b802a5db8c62a84921a46d9212033a4c65d082a604891ea36b857647c8f3a09b412306f87462f1802a5db852e38e82ee93197422a48fc60a98dc63d48122309942a050a77688b896e5d5414302991f23ce8ff9048c02a189851e0b381fa33fa4025d540cf00a80a6028922e29f94ca03391ea3d581225db8c723c5921289fa1d614b84b611f82eeaad84de300a4ca32481821028c260648455048cf56a6040cf02e8d4a03388ea12d81622418015033c4b60288dae53280ba35280a60a9943206f857647c80160338bae3d38c720a78c1213740d73978c3d02ed4ca31d80a6227802a050814a48b852e02e8c965db8f5213789865d08c5a2a2878a06480d614787e2a5a8a1e41040bb14b814a48b814247a802a4b0889e0288a9e36f8e4604882a60b780161b28c664da93ae28c821a0658a6e087864602e97860998d8234884bd02ec91e2a1886284489ee02e8b7e0bf82fa61681f201494229738455065c89e0288142048936a08680160a9814a48b8e4636f8a9e00a92c2065978644f8651065c12202886ca0a9a59a00a8122052922e0288c664eb822205091ea27a889e4da821a28c92c20b79742532a6f64468bc69538cfe87b824a2e09441052c52e397814247a802a5328c76029889e028864e49c81265d082de13d954d050c02a4b094ca31d80a622780a2048852e050922e12d9272049974200586ca90ca9e2285414300a80a2048aaa65db88b24eb8aa24b094ca02989861ac8ed21d1974248484b235681922f197565ee8715049c0a63258f4e137412300a954e53280a602893460a5a29e50c814a47c40eb2ed80ea6a083e274a40eb0f58141034c0d20f240a302894c9036c4f647a40cf00a80165db40a315a80da02891ea0488016033812644480e9049c02a33f832a888975503ac02a4eb827a47a89ea343801624280a681491d24788bc63f7a4025d589ee863873288882160b180de8de40cf02891ea029856a00a80ce46a91b2420915605e88ce57240cf0368122005802a0338c6231d852605a40cf03a91d22f180da048801600a8fc60498cfe06693ae900822e5d581be1dea2ba241aa8624789ee033a0763be8d01049c0ea473911600a80da324812200580a22a8856a0498d4a47988ae82581961d881a208b93ae07e828e27f8a52274a08e0cf422f47980ea47391163248d4a825898e420856a02891ea36585d208b817a15f422f00a8ec9068c0a614b927248b81a21474127473908200591ea00a81be9c68a5a07eaa8619d8eca1c340eb0368122005856a02891ea36580a604991e606fa71a29681fa03a943107ec02a14641a33098cd1049c12602891ea) (ReplayFast.packedGroup 6 0x81c46e0b0861e14b417701c8462309840a056845601c820605d8e6a19093da8c182d24eb4177081840a04c80720f78e6209781763e5904e52682720b082ca14aa13e1a642cb39781d6532834a32992ba13142730af82da116846a0dfa6621314177016812e05d4207309840a056845604c80720168bf213a82720f7820616142bfa479ab20ab427304c80721018c26102815a11582724f680728c182d205c427304c8616186860a2fc84ea309840a056845601c805a2c582be30f81de214883a1228c26102815a115813201c8272664998a7c88a2242581d64f69be671982d20bd82b676f857216093810afc1324668fa63d842072c581df48b81372fc823e20b80d68368dd904bcc32532407b3e78f96831904e2aa838d01cc136696807a69180726aa82ca10a843669b9ada01a8b1e04b8f9e831837a0e39ae214f832904bc07a69180726aa842a69b806a10d9ada059800604b81dd04dc07a69180726aa82ca10a843604d9a6e6b6901e1448b1e3e9850200181df69488460759ad104dc0726aa82ca10a843669b90d66b6407b01c84326aa407301e81366b581de04d9ad61599ada01e840a0b29ae22c58e6a0af9a6e11585a201c8516071820648b8c121ba851e3bb9ac90afc2ca6b88e6a2da8bf210f8b36691939604c84ea6b3809e08d8486983922d04dc5666b68bf2532840a0b28cba6b481d60789a52691845604d856e9f29ae239a84ea6b3a0ce13385366ad860e0afa95515bc5666b694ca32e9ad20759a5204d81e26918cb66b9807a0b29a5a50ca8da2eb8f96068904ea59a91e6b2456701e82ca2ff844e1109a4669b813201a81663e7a0c60de9ae22ce81de6b5a326a2280762e085a5077d02e15b407b6b781de6b494ca3298cae6b69ad61108079077dade10281d607894ca694856669181364168fa6059800601a806e20b9a6e6b3844242e9ada3279ad501ec07210298025ff81de691845604c8b2a0598b863e5965e6a3407369b807a01c806a6b39a5a691880e0649ad29e78e2a25684866b781df11381de53245a32da85a207884562ca939606845a769b82ca145832a0288cee6b845a32da81f214cc1e211544876b89ad21689ada2c582ca39a853269b843e10a9a466aa88462fc848600145335329ad26b885a26b68cbe6b982ca39a8532691884601a8006957837914cc1c63048ede14c922d168c2ca10d9aaa11384426919a6e04c8b2214582e915bc0a66b945676949aaa8389add152c43a1e78565031c0c618d42eb0ba9855140c2ea62144630ba846113cc2ea15b42030ba820113ac2ea13c44e70ba97dd130c2ea56044b30ba936d100c2ea42443fb0ba8d410e6c2ea24843130ba90cd0abc2ea2c2420f0ba8bed081c2ea40541670ba816505dc2ea05d40070ba800505cc2ea4ce40c7031852d055c4023d540c7421860a1819e3d02fdf668cb9f51003c2ea064888e833910e0318206031800e0838daa50c8012064888e8338ada2b08fc6a2c8d862528a821d282222248a3e206826a01d80be140a9e601440c7064888e2b68ac200482ae064888e026820e2b0827e0038ad63c8400f0ba820e4438192223a0ce2b08fc6058800e055809a017827e0b1a8f62a0889228fa54a46e86c1003c2ea2dc820e36a910e064888e8338ada2b0801205c889228f881a0818d861d291fe031800d05ccada2b080122a08171083c0125328f560ba943248b910e92e91ea3cb8d161799f6d05ccd860814157223803e206aac284e401300484b20b7a0ce055401305c842a004820e05c8a8a31681fa064805e0c440130ba80110c4ca0a22540134438012003430b07f80510bcc4c227d82c5083c2ea443801213a842a05cca8a31681ca083857e05c420f0ba81fa07280122a28c5a9f2a7e28338896152910e50c88125328bae0bc878e3818df2325830a08342f30ba94ca50c8bae443a7ca47a8296179820f71b9ea613983ed082c2e63d4851d05cc1720e6a0ce10f8c4d055ca0a07240c73f1820a46ea63d004c1fa004a5ca0048c5a0318e4e39182f20fe80c60049a7a00f8a422938a8a8338311031c0121e2815621980c60048b4616982c5031cd56031415708380122a2815614f8965055c01214f81561d7801235485a20e685a70089a79168cc5a2a281922258a3e92c831325f81c9055c2ea44394ca1e2801233baa2e47aa596429a0aa2e98156072a3be17098ae1688512638420f0048cee23a8a8a26685d20c48e8217a8d8227d85fe083a796aa088020ba910e16991ea33f80a65328ba637991ce4458d4a532876622a8c7650945ff69e801117ac012267899a33b8b4a072a3be97285c32a2897d0c4c5d233b8c5a17a85c22d2831210c81c917acc5a360894a0fe45d33168e0a3558d5269e80220b183fb0648311004c2ea3168fc600482e6147a116008910e17483fa3d4827e1c5843e1b945d307e8a8a31686f68898fc6004a11600883fa0b185d10fec03e0fe8b4e174c1921c545cf2eb94c90fec70a3938426))) (q (q (ReplayFast.packedGroup 6 0xb491ea1198a6e2ea86fa71b8512748402300891ea00a805a5328ba600f80360eea2122d1805d00dc03e035802200a805a21d803647a94ca2e980a607981d600e829602f403f00891ea532802a016871a010887200f8cfe50c80162e989e223a9d5e4778be61e989021d98d4900fc20a3d584da00f404300891ea5328ba600a88ea01680420758296011805f047803d011c29647a94ca029871a33f8b4602782ce24c80860248d720b483a5010c43600891ea00a80a623a805a1c68042024845630994ca0278ba633f829616d803f1578a6d008c05a008803e010c0d614c403f00a802200f805a02480861158b3e21ca6c60b381d627ca246889a63621a8a3623989ca8c384d500fc05a2d1a42e115887203582ce006808689194329ec804100bce06458402300b802a00f802224a84263268ac630683ba0b1886ea80a2460d081e600e845e12e81560be807d00fc03e021801a00b805a50c84262b18ad6010d3960f2807500fc02a016804629b803e01081a6532403f02980f2136402f00a80a6016802e007803e03594ca05f845607981d6054814e50c8bae017803a02fa6ce45840bf6e99c1272ba01e0c39d7d017c042a8b8f563d48036391973a0a740430118a6e0108b328848e0688a82c5011c0be1574043133823a04740373d58f5203282e500ac11203d805a02680d600d8876115842200b805e24081e650c802a2cca6ce4e58b6a01084b61b140430b98df203a402b02680d621d845600b811201780462b082c600a851e0b983463d4402b24794320518042029802a0398daa0e7855a1148ee21a387fe8b29345011d43261683ca6c687aa37c82e612d403704480f6010802e02680d6017805a0a783ba884891e2538ac22b18aca9b1817e2a6882206c8456079839e50c83ca00d8e4670d847e239835a27284961b6403705f81e6029943200b83ca012845639680363b88045044c09a21b895a0a74037532922e079943200a8bae03480361ea8e6a4d19e168b883a103dc1e202680d601780a60168456079837210994322b18ad62b982c64e5824a247894e00a80e603484b61ea40e762892ad035cb3e15d40cb2d1841a0ee8d7200440bf3598419027cba692582b9023c6560054067386a1623d3405b8338016016823e48b8c925328c3211084ee00c405b019934610a8192027836a016947a0bf81ae8a6405b1108192027836a031805a07981ce53f91c9016c47a019819211080be035842a50c852e016800a19b870a0cc81d62b4400b532853a35691ea0808baa177800a791405b11e8066064844202f80d60da809e03194ca50c80a62d3825a032a7ca14e808e01481b6472805a0b1aa0225291ea3d582a22c38569032c47a03280d7027825a35e40cb0278b4e141802b53280a63d5802a3dd40bf5329432029847a09689a627380ca07581be53f83362fea08e826820296280bd032c36a02789ce26994ca50c80a609687fe2fea08e47a82029628baa7d740c700b848d023e7ca14ea2fd022ce2206589d1019c43e03180ca023822e019881a02240cb2d3809e0b182f2095aa6e89680c614ba1ae2b8818e50c91ea2ec922e13d954e1aa86420fb40c714880ca031836a03589ce0a4828a53d80e600e84a212d40e72d3836a03982e61718f5208d92cd039cf563d392ce05893d5035cb4e02782f20b840cb032818601940cb031808e2d3809e0bc825a032802e01940cb11e836a9c780522068a62016c1fa01640c753280a62d3809e14b82c689684a6a9b8f563dd829650c922e47a8b0e19096bd02ac6d2031408f2a2922e2d3809e2a082c650c887e28d82f214b8066067842a8a681ae9288016032817a1b3864210e85960f882c1019cb4e02782f20238b4e02782f20da80520a482e2044a2a60b1405b11094fd00ad43248b91ea2eaa029002c02a016800a0909b55002c02a0168bf201c81e210f94320199ea2747860e0f683f62c784e20029dc27d1856267b406700a805a077802a01681e207180665328cba329840a14b860e15e9ea63bb8c11019d4ca32f82427ad405b53282d6078834a32f81da097402b309840a0d88072056805a04c845603580aa03d846e059a7ca3e78f9611d8fce07b82d21889432019802a1338f5a83380e60c4858503dcc26102815a03d845502ac0d6309840a056845602a80f714e838902ac0d601c80aa183846102acc26102815a115a7ca53280aa11881367a840ab04c805a0598f964138f9e3e19c4a1028c2605694ca655845600081d66f582b650c80aa0bd80f67688bae3779ea504dccbe3298cba7ad857a40b9ea5035c07205d813603541df14b860e1829e9904dcc26102815a11581320168bf2118860e7ac8b1639a84ea0779e9d035c176309840a0568456000813201c805a2fc84460f78b1608180d60b682ae3e78f9653290de413949a14a869a61e8dde16385920fb82a29fa8cb6161825e04d8ec23d140d701c805a05981d63ea94ca0d28f6e2118cbe32980d609784c63bb845d) (ReplayFast.packedGroup 6 0x3a4003001801a0648b9224081fa23a87e20a580021e2922e0038a32154400f53280a69178df233591aa878801650992de0ff400350c800607e8296079800e00681921f88e063848e02176870a03896763d380024e58dde9528ada4a095d60a683a215a852e132a8e61558a6d003c00600681921f8800e00880962cd800600680a607e800210a82962d9a7ca154939649e85362db8b7200b8f4e0558e12070838607f826100bc52e3bf872202a402300180a607e81e60a59432008802e2cb8e064e58b76458402f29b800607e8296079801a55b82662808481008c19250c800607e8296240845648c81e6003922e00694ca49e802e9b386c603a84ee008402f167a5f9003c006006819207e87160048d5a0a5400700b94ca01680465328006316922e0058f360038b2a2e48c26016802e0648cda46a911602484364e58b765098d4a31d9e7e362400f005805a532802e011800600b8192316922e532882e50c803e10d8bae7599e7a6e7842e01a820e04c86561908079001c192223805e00b805a003819200594ca50c8bae00f882e48b80468019b9e10b9d6630b8006195806a0f4400f064888e2cc802e4e5800e11e804200b93962dd819200f829650c803a00d80161e380a21b1405b016802e06480762238b321464077016802e2ca8519016c192016803e01d405b0648812016888a28d81ce23689ca0cc93460648812016888a28d81ce23689ca0cc8d8e9a8888e0b7922e96794ca00b811650c801610d8bae5fa8fc6509839a014860247aa9c20d5405b20482de48b802e064805a073808623689a227289c601f94fe4908332106839a38891e901fc02e532805a50c8bae204a59e02192ca0738d8e236876227189ca9a88c62037871a02982de3098b3e10d8cca0b191be43e8b5647a94265d48342180405b0168077204a59e01d819207a81be13fa3c501dd4329a78075011c8f6352402f064943200f802e073819e04684be011a6a261f8092005807e0238526028408f61f811a06781ce023407f029807e023e9661ff934501fc16e0a1404700b80a6073811a067810e064803e50c804602b9536223981e01f922e3098c4a3158436023801636992b619d84ee3f180b629b85d69d78cfe55b809d02dcafe4fe840e4de86ce5528051023c19202b953648b802e02981ce12f803e20b8df200d9d8a137a0022c9808e93b40af01180b200b80a607384be046819e043819200f8142088819a02b8df200d9d8a6eb84de70685268098b12005884a14040af00f80161e380ae312843602d8da62a7836e9b5a6de03f879a13489d297f858a15340b71e3922e36994322e38fc602780fa4fe835502bc78e48b94ca13b85f9011c02e07384be046819e064803e50c94ca47a8baa0118142060819a04880ae2a780b63d582de004813a316857e292881a20593e2522826a2e340b750c82020299f5d02bc0a637c8f528094047029819254d888e607922e3d58c4a315804637c9d8a6eb8126706a0020058b261958501011c382a029246030403f016837500bd432029802e04a805a1af802e04a805a50c80362a7803e3168f5602c8da60a089ca26b86fe01d403f005802e04a803e53285fa01180a313b922d011c19201740373d38f520b780123168d5a15f402f029803e50c819200b80a20168182087819600d8ad200e80463d3a60e18a404700f8192028805a0609432029802e087819600d8a9e00580ae48b804603a84ee1438b8502bc192016845628282dd011d432532922e13b80321b18ca61278b8500ec5260c14037316922e00d831600e40373168c4a3d58f4e3818e0201181623f1809e0e18035028c0a602b943254d888e60780a211080ba2db8b760588f5602d40bb110922e50ca17202c826e27289c626e86fe00584ee1b140b73bf8df27629e2a0f69b2500bc91e2a081020e58222886888e09ba7ca27289c626e8b721bf802e85c403f064803e0408222223812a09d804b2da81f100fc01650c8192029803e024812a01681ea998804a1ea86eaa598359024ca320868b6a2f081f2024888d00fc01699f943212f881206ca6620b7922e02d8f563d38ee602c83c23818c8209d8b323f1805a08780461b1803e02740b713b8039028ca2a2928889027c6620384093016845501fc0b202e405f0b78c5a0168a0a1154047249816202840432cc850a050a612003939500fc27e00f82c6033822a022403f2a0a9ee004834100dd3e23c3402b19081f5008d62e31d8169006c01a008822e08d805a02d401b50c8022029823608b813e016801a00a891e1af97f29ef91f69288f52575934500ac01a00881fa08b813e01680e2026a5521988ac2a94401b00881fa08d822e0168b4600aa0f60bb801a007803650c80a61af8e960f28bf611540370f28ad69ec836500ac02207e8e2a50c94ca029823608b813e016891e091895600a80369ec86be5fc80d23d54037247943202986be5fc81e23d58f4e1158d6637e868e0e7826900ad4328918d72)) (q (ReplayFast.packedGroup 6 0x78b80fa735402b0039345007c026003800253c826629b8f3e029801e11c82260ea401f29b803214b400f0ac800305c802a14b80361518fc600780420008d4a00391ea0179425003c0263f180f6029800e50c8a6e173803201982aa3cf83fd010c0260a3800606f956a0cf8a52079804247a8a022fea2e2390a4628f44043009828e06f833e55a9432173942619d80f602989e201680420ff8c6615a8d96018806a00c8c2629b866e8968cfe01583a900dc3d6151402b509806e05c943200a832202984e6352807600d80520f983ea173819e01c406f009800606888ea0069ece01f84f647aa632509802a02983fe0ea83fa50c85ce03291aa46fa1e243e8ed6262806d01fc02613d91ea3f1823101ecd9601a40230848021009c02648b4017394801501dc0c2008406f02f8021019c0ba008406302d8015017c0220278015016c096005405701e8021014c06e008404f2138021011c5ee005404317c801500fc5f6005403b1a4801500cc63a005402b1a58015004c686005400b1c08015001c01200181be1514007008802a00281ea037943200480a605c85463f18006020811a00f85ce279803227282a623888da9b583a2296881e7829e12841833900cc02200f8a9a0cc8a362948a5a29788de03a918e074402b00281ea004811604285463f18301002c012151818a05f8a123f1805200291c9004c02250c801200f85ce00a94320c880da009801648b80a68038f3e4d181aa7f486d620d9f4635680f100ac026004922e0a5802a00c8ac62ca8b2e16e857e3cf878500ac02200580120a5803e50c832207381b285392624d1800e8b88a6e12c83a27704013009943248b8a9a0d780da02980b2015816200481ce06c81ba82f81c609d80e600e802a4588e063808fc6038808a026830900ec02648b80e618f8fc62de4013009922e0d780b2015849a0e48c1228b8f3e3f1801100cc4ae4e5402b26b9b71009c016008803a04b8e5e021831600c804600a8b922ca80920178bea3028c0601680420aa80a200983260d28e06110841646b84fa0ec905601380fd010c02201080d6591405b008812e0c58032397802a0248c063028b2a017804601d849e12a8b861a8402b00580220118e5e04b831600c807e00e80aa00a82aa10d805a0efa6de0c986a20f192ba1168491016c0220058316011802a10b812e00c84420ec8b1210d832611383b604c8e5e00e82aa3d380861c68b3e03f810e43186761c083f213c402b0088016011812e0c5803200e808600a8e5e00f804202c805a01895620d380664f2405b008801600e808600f80b201080460c5802a0ef83ce067805902ac016008804604b831600c803a0218e5e02a803e01080b203b964502ac022011812e0c580320d2842e10d844e11083260ed83b204c83f22c484f101dc0d6034404700880160118b9223a80a214b4047005802200e808600a804602c9346019c19e4518105011c0160088e5e04b831600c80760118c062bb805e00e808600a800202a93460198cfe02b92028c2938e0ea81e64a0914609481b2a4840ab06ea77d01dc016008812e0c5803200e808600a8e5e2ce8b2a0199345016d3ca0d3956100ac022005803a397808601d80aa3d392ba016802902ac022005803a04b8e5e0408f0a0174077008801601d803a14b80ce509407700586f201daa1e15a85be50c40770058e5e00e83fe3d383fa137402b008801600a852d016c0220058e5e00e8086369810e02a80762ca806638880e205c80b227c82160ea805a50c40ef01883cd016c02203b805901dcb4201d410f369a23201d405b1738059041c2820068449031c2b24d1401f007828e03140870058e5e3d5812e47a810250c808601285f27d741037d986f200c40ff04b865903ecb2204c82e903dc03e0084013004814a0588825018cb3e21a805e01840f31758a6d00ac02a5324003000a6c503ac5ca53240570008055039c00208f40d70d494c9034d4ca00091e5033c15e53240cb16a94c9030d06a53240bf34194c902ec10653240b75ed94c902bc6ae53240ab000a769028c72e532409f3dc94c9025e52a5324093000a9d1023d1a25324087000a90501fc0029ec407b83094c901dc0029d9406f9c894c901ae32a532405f000a635016e546532404b2ea94c9011c002317404323c94c900fc8fa532403b3cd94c900dcc76532402f33594c9009ccda53240230008c91004c5ba34f81621b740071c480060cc800b296a59d001c7120eb40030008006532890223a80220048c5a2a281920068412225a4b21c5881633f8d5a47a81d607994320059d5e47791b622184f60c6842655a852e00281c9008c00200194ca029890207e80223258df23d381a680940230088002001943212d81e61be402348b800200194ca07e882e50c8bae064801613b801a16b854207581e6110842a01b832e10780320c784c20af867a0098eee1528599003c59e0934003001890207e80020128b2a53281e6110943216c94263528c76) (ReplayFast.packedGroup 3 0x2983fe15a80160fe827a366803a5098ed6485908a4629431001c52e000802600680a600183fe50c801201183fa509aa12023921a48891ea46d90d200b80ca0028b9202c803229b8d5a47d401b000801a57580c5006c002009801e00a9d2e50c800600d91ea00f99ee0e8837e770801a07880221108e9614b803231e8a6d00ac002001801e10091ea00a95d6010400723a800603440430009432012803e0299f4600681e27ce9b6e15a804e01e4037000802600791ea00f80a650c85e20129f5d007c0263cf801e00aaaa69bb8d5a13380a6113844210d9432a8f83a27679b52))))) (ReplayFast.packedGroup 0 0x38002001801a))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z113:=zl 2 0 [3,6,10,18,34] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z149:=zu 3 0 [2,11,19] (by decide)
  have Z151:=zu 3 0 [2,19,35] (by decide)
  have Z155:=zu 3 0 [1,11,19] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z256:=zu 5 0 [4,13,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z316:=zu 6 0 [4,22,38] (by decide)
  have Z319:=zu 6 0 [2,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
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
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z466:=zu 9 0 [8,13,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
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
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z674:=zu 13 0 [12,15,29] (by decide)
  have Z679:=zu 13 0 [12,5,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z799:=zl 15 0 [14,13,11,7,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1364:=zu 26 0 [27,24,58] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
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
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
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
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1963:=zu 37 0 [45,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2000:=zu 38 0 [39,36,6] (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2180:=zl 41 0 [40,45,33,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2635:=zu 51 0 [50,55,19] (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2639:=zu 51 0 [49,55,59] (by decide)
  have Z2640:=zu 51 0 [49,55,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2736:=zu 53 0 [52,55,61] (by decide)
  have Z2745:=zu 53 0 [55,49,61] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2862:=zl 55 0 [54,53,51,63,23] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2949:=zu 57 0 [56,59,41] (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2960:=zu 57 0 [59,49,41] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3083:=zu 59 1 [58,63,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3188:=zu 61 1 [60,63,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3200:=zu 61 1 [63,45,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3242:=zu 62 1 [63,58,54] (by decide)
  have Z3244:=zu 62 1 [63,58,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3312:=zl 63 1 [62,61,59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3340:=zb 2 0 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3390:=zb 6 5 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3408:=zb 8 4 (by decide)
  have Z3410:=zb 8 5 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  intro h16 h22 h48 h78 h84 h87 h88 h92 h93 h96 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u86 := (R (R (R u88 (R (R (zl 23 1 [22,21,19,31,55] (by decide)) u84 84) u87 87) 88) u96 96) u120 120)
  have u72 := (R (R (R u88 (R (R (zl 23 1 [22,19,31,7,55] (by decide)) u84 84) u87 87) 88) u96 96) u120 120)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u8 := (R u72 (m.sepC 7 (by decide)) 72)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32241 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 14 4 (by decide)),(zp false [33,54,63] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R Z1011 u24 24),(R (R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84) u87 87),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1890,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1890,Z1890⟩,⟨bk113.2.2.1.1.2.2,(zp false [6,29,54] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R Z166 u8 8),(zb 37 0 (by decide)),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1320,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1320,Z1320⟩,⟨(R u72 Z2079 72),(zp false [18,30] [46] 0 1 (by decide)),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2949,(zp false [17,24,51] [] 0 0 (by decide)),Z2949,Z2949⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 61 4 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1437,(R (R (zp true [19,55,62] [] 0 0 (by decide)) u84 84) u120 120),Z1437,Z1437⟩,⟨bk107.2.2.1.1.1,(zp false [33,39] [40] 1 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨Z3083,(zp false [18,30,63] [] 0 0 (by decide)),Z3083,Z3083⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [47,59] [32] 0 0 (by decide)) u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1647 u24 24),(R (R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93) u96 96) u112 112),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨Z2522,(zp false [3,29,63] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3260,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 19 2 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R u88 (R u86 Z1134 86) 88),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R u88 (R u86 Z1134 86) 88),(R u88 (R u86 Z1134 86) 88)⟩,⟨Z1956,(zp false [5,18] [40] 1 0 (by decide)),Z1956,Z1956⟩,⟨Z2768,(zp false [9,18,29] [] 0 0 (by decide)),Z2768,Z2768⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 41 5 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1350,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1350,Z1350⟩,⟨Z2178,(zp false [20,54] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨Z2975,(zp false [17,29,54] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z488,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),Z488,Z488⟩,⟨Z1523,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z1523,Z1523⟩,⟨bk109.2.1.1.2.2.2,(zp false [54,63] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨Z776,(R (zp true [11,13,59] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1772,(R (R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u96 96) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,17,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨(R (R Z3311 u112 112) u120 120),(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 26 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1172 u24 24),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u96 96),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1988,(zp false [6,29] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨Z2827,(zp false [9,29,33] [] 0 0 (by decide)),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z277 72),(zb 51 2 (by decide)),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1397,(zp true [14,59,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2996,(zp false [17,53,57] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (zp true [22,31] [32] 0 0 (by decide)) u87 87) u96 96),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1575,(R (zp true [25,31,61] [] 0 0 (by decide)) u96 96),Z1575,Z1575⟩,⟨bk109.2.1.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3185,(zp false [20,39,63] [] 0 0 (by decide)),Z3185,Z3185⟩⟩,⟨⟨(R Z905 u22 22),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3352,(zp false [29,30,54] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 31 0 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1304,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1304,Z1304⟩,⟨Z2032,(zp false [17,20] [40] 1 0 (by decide)),Z2032,Z2032⟩,⟨Z2857,(zp false [17,18,29] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨(R u72 Z380 72),(zb 57 0 (by decide)),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1419,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1419,Z1419⟩,⟨bk107.2.1.1.1.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z582 16),(R (R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u96 96) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1591,(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),Z1591,Z1591⟩,⟨bk113.1.1.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3210,(zp false [24,29,54] [] 0 0 (by decide)),Z3210,Z3210⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (zp true [11,35,55] [] 0 0 (by decide)) u120 120),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1869,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1869,Z1869⟩,⟨Z2653,(zp false [6,17,29] [] 0 0 (by decide)),Z2653,Z2653⟩,⟨Z3408,(zp false [29,53,57] [] 0 0 (by decide)),Z3408,Z3408⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 17 1 (by decide)),(zp false [39,53,63] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1057,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),Z1057,Z1057⟩,⟨bk109.1.1.2.1.1,(zp false [3,30] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [6,51,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z176,(zb 37 4 (by decide)),Z176,Z176⟩,⟨Z1324,(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1324,Z1324⟩,⟨Z2102,(zp false [18,53] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z2958,(zp false [17,24,63] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨Z455,(zb 62 1 (by decide)),Z455,Z455⟩,⟨Z1473,(R (zp true [22,26,37] [] 0 0 (by decide)) u87 87),Z1473,Z1473⟩,⟨bk45.2.1.1.1.2.2,(zp false [33,63] [40] 1 0 (by decide)),bk45.2.1.1.1.2.2,bk45.2.1.1.1.2.2⟩,⟨Z3095,(zp false [18,39,63] [] 0 0 (by decide)),Z3095,Z3095⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [28,37,61] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3264,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 20 1 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1140 86),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1963,(zp false [5,29] [40] 1 0 (by decide)),Z1963,Z1963⟩,⟨(R u86 Z2778 86),(zp false [9,24,30] [] 0 0 (by decide)),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 42 4 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1355 u92 92),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2197,(R (zp false [24,27] [40] 1 0 (by decide)) u92 92),Z2197,Z2197⟩,⟨Z2983,(zp false [17,30,54] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨Z500,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),Z500,Z500⟩,⟨Z1531,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1531,Z1531⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [11,19,28] [] 0 0 (by decide)) u84 84) u93 93),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1779,(R (zp true [31,38,62] [] 0 0 (by decide)) u96 96),Z1779,Z1779⟩,⟨Z2575,(zp false [5,18,63] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 26 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1258,(R (R (R (zp true [13,31,55] [] 0 0 (by decide)) u78 78) u96 96) u120 120),Z1258,Z1258⟩,⟨Z1993,(zp false [9,20] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨(R (R Z2836 u87 87) u120 120),(zp false [9,29,63] [] 0 0 (by decide)),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),(zb 53 1 (by decide)),(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨Z1404,(R (R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87) u120 120),Z1404,Z1404⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [27,33] [46] 0 0 (by decide)) u92 92),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [18,20,29] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1579,(R (R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1579,Z1579⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,18,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3191,(zp false [20,57,63] [] 0 0 (by decide)),Z3191,Z3191⟩⟩,⟨⟨(R u86 Z926 86),(R (zp true [11,28,41] [] 0 0 (by decide)) u93 93),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1837,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1837,Z1837⟩,⟨Z2628,(zp false [5,29,63] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3359,(zp false [29,33,53] [] 0 0 (by decide)),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 31 5 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1308,(R (R (zp true [13,41,55] [] 0 0 (by decide)) u78 78) u120 120),Z1308,Z1308⟩,⟨Z2041,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2041,Z2041⟩,⟨(R Z2864 u24 24),(zp false [17,18,54] [] 0 0 (by decide)),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u72 Z386 72),(zb 59 1 (by decide)),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1423,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),Z1423,Z1423⟩,⟨(R u107 Z2241 107),(zp false [29,54] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3065,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),Z3065,Z3065⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [35,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3235,(zp false [24,30,57] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1876,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112),Z1876,Z1876⟩,⟨(R Z2675 u120 120),(zp false [6,20,63] [] 0 0 (by decide)),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3417,(zp false [30,39,51] [] 0 0 (by decide)),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 17 5 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u86 Z1078 86),(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨bk109.1.1.2.2.2.1,(zp false [3,51] [46] 0 1 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2731,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2731,Z2731⟩⟩,⟨⟨(R u72 Z185 72),(zb 38 3 (by decide)),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨Z1328,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1328,Z1328⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2962,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z472,(zb 62 5 (by decide)),Z472,Z472⟩,⟨Z1484,(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),Z1484,Z1484⟩,⟨(R u45 Z2312 45),(zp false [39,63] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3102 u92 92),(zp false [18,51,63] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z724,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1745,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1745,Z1745⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3269,(R (zp false [27,30,33] [] 0 0 (by decide)) u92 92),Z3269,Z3269⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 22 0 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1161,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1161,Z1161⟩,⟨Z1969,(zp false [5,39] [40] 1 0 (by decide)),Z1969,Z1969⟩,⟨Z2787,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2787,Z2787⟩⟩,⟨⟨Z265,(zb 44 4 (by decide)),Z265,Z265⟩,⟨Z1360,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1360,Z1360⟩,⟨Z2202,(zp false [24,30] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2987,(zp false [17,33,63] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [14,47] [16] 0 0 (by decide)) u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1541 u22 22),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨(R u109 Z2328 109),(zp false [3,9,39] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3169,(zp false [20,29,51] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [11,22,37] [] 0 0 (by decide)) u87 87),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1784,(R (R (R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u96 96) u112 112) u120 120),Z1784,Z1784⟩,⟨bk49.2.1.1.2.2.1,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩,⟨Z3321,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,(zb 28 1 (by decide)),Z87,Z87⟩,⟨Z1276,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z2000,(zp false [9,30] [46] 0 1 (by decide)),Z2000,Z2000⟩,⟨Z2842,(zp false [9,39,57] [] 0 0 (by decide)),Z2842,Z2842⟩⟩,⟨⟨Z320,(m.conC 3 (by decide)),Z320,Z320⟩,⟨(R Z1410 u92 92),(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1583,(R (R (zp true [26,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1583,Z1583⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,18,54] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3200,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3200,Z3200⟩⟩,⟨⟨Z941,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z941,Z941⟩,⟨Z1856,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1856,Z1856⟩,⟨Z2640,(zp false [5,39,63] [] 0 0 (by decide)),Z2640,Z2640⟩,⟨Z3376,(zp false [29,39,54] [] 0 0 (by decide)),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z149,(zb 33 4 (by decide)),Z149,Z149⟩,⟨Z1312,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1312,Z1312⟩,⟨Z2047,(zp false [17,51] [40] 1 0 (by decide)),Z2047,Z2047⟩,⟨bk49.2.2.2.1.1,(zp false [17,20,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(zb 59 4 (by decide)),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1427,(R (R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1427,Z1427⟩,⟨bk43.2.1.1.2.2.2,(zp false [29,63] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3073,(zp false [18,29,39] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.1.1.2.1.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3241,(zp false [24,39,57] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨Z997,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),Z997,Z997⟩,⟨Z1880,(zp false [3,5] [40] 1 0 (by decide)),Z1880,Z1880⟩,⟨(R (R Z2679 u84 84) u120 120),(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩,⟨Z3439,(zp false [33,39,51] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 18 3 (by decide)),(zp false [53,54,63] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u88 (R u86 Z1124 86) 88),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R u88 (R u86 Z1124 86) 88),(R u88 (R u86 Z1124 86) 88)⟩,⟨Z1949,(zp false [3,63] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨Z2748,(zp false [9,17,51] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 41 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1340,(R (R (zp true [14,28,31] [] 0 0 (by decide)) u93 93) u96 96),Z1340,Z1340⟩,⟨Z2169,(zp false [20,33] [40] 1 0 (by decide)),Z2169,Z2169⟩,⟨Z2968,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2968,Z2968⟩⟩,⟨⟨Z478,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),Z478,Z478⟩,⟨Z1490,(R (R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96) u120 120),Z1490,Z1490⟩,⟨bk109.2.1.1.1.1,(zp false [51,63] [46] 0 1 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1768,(R (R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u96 96) u112 112),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,9,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3277,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z3277,Z3277⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 24 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1165,(R (R (zp true [13,28,41] [] 0 0 (by decide)) u78 78) u93 93),Z1165,Z1165⟩,⟨Z1981,(zp false [5,54] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2796,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2796,Z2796⟩⟩,⟨⟨(R (R Z271 u8 8) u22 22),(zb 48 0 (by decide)),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,⟨Z1381,(R (R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1381,Z1381⟩,⟨Z2206,(zp false [24,57] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨Z2991,(zp false [17,39,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u84 84) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R (zp true [25,28,59] [] 0 0 (by decide)) u93 93),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,17,29] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3180,(zp false [20,30,63] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨bk43.1.1.2.2.2.1,(R (R (zp true [31,55,62] [] 0 0 (by decide)) u96 96) u120 120),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3337,(zp false [29,30,33] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 29 0 (by decide)),bk1.2.1.2.1.2.1,bk1.2.1.2.1.2.1⟩,⟨Z1284,(R (zp true [13,35,61] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z2021,(zp false [9,53] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨Z2848,(zp false [9,54,63] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨(R u72 Z330 72),(zb 55 2 (by decide)),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1415,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1415,Z1415⟩,⟨bk107.1.2.2.1.2.2,(zp false [29,30] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.1,(zp false [18,24,57] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨Z565,(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),Z565,Z565⟩,⟨Z1587,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1587,Z1587⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3206,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3206,Z3206⟩⟩,⟨⟨Z957,(R (R (zp true [11,31,55] [] 0 0 (by decide)) u96 96) u120 120),Z957,Z957⟩,⟨Z1863,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1863,Z1863⟩,⟨Z2648,(zp false [5,57,63] [] 0 0 (by decide)),Z2648,Z2648⟩,⟨Z3384,(zp false [29,51,54] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(zb 35 2 (by decide)),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1316,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1316,Z1316⟩,⟨Z2052,(zp false [17,57] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 61 1 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1431,(R (R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u84 84) u112 112) u120 120),Z1431,Z1431⟩,⟨bk107.2.1.2.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3077,(zp false [18,29,63] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [47,55] [32] 0 0 (by decide)) u48 48) u112 112) u120 120),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u16 Z1637 16),(R (R (zp true [28,31,35] [] 0 0 (by decide)) u93 93) u96 96),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3250,(zp false [24,51,63] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨Z1004,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u78 78) u96 96),Z1004,Z1004⟩,⟨Z1886,(zp false [3,17] [46] 0 1 (by decide)),Z1886,Z1886⟩,⟨bk49.2.1.2.2.2.2,(zp false [6,29,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,⟨Z3460,(zp false [33,51,57] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 15 2 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨(R Z1014 u24 24),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨bk45.1.1.2.2.1,(zp false [3,29] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.2.1,(zp false [6,29,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R Z167 u8 8),(zb 37 1 (by decide)),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1321,(R (R (zp true [14,19,55] [] 0 0 (by decide)) u84 84) u120 120),Z1321,Z1321⟩,⟨(R u72 Z2082 72),(zp false [18,33] [40] 1 0 (by decide)),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2952,(zp false [17,24,53] [] 0 0 (by decide)),Z2952,Z2952⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 61 5 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1467,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1467,Z1467⟩,⟨(R Z2294 u112 112),(zp false [33,51] [40] 1 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3089,(zp false [18,33,63] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z674 16),(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [28,31,61] [] 0 0 (by decide)) u93 93) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3261,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 19 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R u88 (R u86 Z1135 86) 88),(R (R (zp true [13,25,31] [] 0 0 (by decide)) u78 78) u96 96),(R u88 (R u86 Z1135 86) 88),(R u88 (R u86 Z1135 86) 88)⟩,⟨Z1959,(zp false [5,20] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨(R u86 Z2769 86),(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1352,(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),Z1352,Z1352⟩,⟨Z2180,(zp false [20,54] [46] 0 1 (by decide)),Z2180,Z2180⟩,⟨Z2976,(zp false [17,29,57] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨Z489,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),Z489,Z489⟩,⟨Z1525,(R (R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1525,Z1525⟩,⟨bk109.2.1.1.1.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z778 16),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1774,(R (R (zp true [31,37,55] [] 0 0 (by decide)) u96 96) u120 120),Z1774,Z1774⟩,⟨bk113.2.1.1.1.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨(R (R Z3312 u96 96) u120 120),(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 26 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1173 u24 24),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u78 78) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1990,(zp false [6,63] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2830,(zp false [9,29,51] [] 0 0 (by decide)),Z2830,Z2830⟩⟩,⟨⟨(R u86 Z283 86),(zb 51 4 (by decide)),(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1398,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87) u96 96),Z1398,Z1398⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2997,(zp false [17,53,63] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1576,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1576,Z1576⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,17,63] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3186,(zp false [20,51,63] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨(R Z906 u22 22),(zp true [11,26,59] [] 0 0 (by decide)),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3353,(zp false [29,30,63] [] 0 0 (by decide)),Z3353,Z3353⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 31 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1305 u93 93),(R (R (zp true [13,38,55] [] 0 0 (by decide)) u78 78) u120 120),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2034,(zp false [17,24] [40] 1 0 (by decide)),Z2034,Z2034⟩,⟨Z2861,(zp false [17,18,30] [] 0 0 (by decide)),Z2861,Z2861⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(zb 57 3 (by decide)),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1420,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z1420,Z1420⟩,⟨bk107.1.2.1.2.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3052,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z589,(R (R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u96 96) u112 112),Z589,Z589⟩,⟨Z1592,(R (zp true [26,31,62] [] 0 0 (by decide)) u96 96),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3211,(zp false [24,29,57] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1873,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1873,Z1873⟩,⟨Z2654,(zp false [6,17,63] [] 0 0 (by decide)),Z2654,Z2654⟩,⟨Z3410,(zp false [29,53,63] [] 0 0 (by decide)),Z3410,Z3410⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 17 2 (by decide)),(zp false [39,54,63] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z1064 u22 22),(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u84 84) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨bk109.1.1.2.2.1,(zp false [3,33] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [6,53,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R u72 Z178 72),(zb 38 0 (by decide)),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1325,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1325,Z1325⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,54] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2959,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),Z2959,Z2959⟩⟩,⟨⟨Z459,(zb 62 2 (by decide)),Z459,Z459⟩,⟨Z1474,(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1474,Z1474⟩,⟨bk45.1.2.2.1.1,(zp false [39,51] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨Z3099,(zp false [18,51,53] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3265,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3265,Z3265⟩⟩⟩,⟨⟨⟨Z35,(zb 20 2 (by decide)),Z35,Z35⟩,⟨(R u86 Z1146 86),(R (R (zp true [13,26,31] [] 0 0 (by decide)) u78 78) u96 96),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1964,(zp false [5,30] [40] 1 0 (by decide)),Z1964,Z1964⟩,⟨(R u86 Z2779 86),(zp false [9,24,57] [] 0 0 (by decide)),(R u86 Z2779 86),(R u86 Z2779 86)⟩⟩,⟨⟨Z244,(zb 44 0 (by decide)),Z244,Z244⟩,⟨(R Z1356 u92 92),(R (zp true [14,31,62] [] 0 0 (by decide)) u96 96),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2198,(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),Z2198,Z2198⟩,⟨Z2984,(zp false [17,30,57] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨Z501,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u48 48) u78 78) u112 112),Z501,Z501⟩,⟨Z1532,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1532,Z1532⟩,⟨bk109.1.2.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),(R (R u16 (R Z799 u8 8) 16) u48 48),(R (R u16 (R Z799 u8 8) 16) u48 48)⟩,⟨Z1780,(R (R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u96 96) u112 112),Z1780,Z1780⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 26 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1266,(R (R (zp true [13,31,59] [] 0 0 (by decide)) u78 78) u96 96),Z1266,Z1266⟩,⟨Z1994,(zp false [9,24] [40] 1 0 (by decide)),Z1994,Z1994⟩,⟨(R (R Z2837 u87 87) u120 120),(zp false [9,33,53] [] 0 0 (by decide)),(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨Z300,(zb 53 2 (by decide)),Z300,Z300⟩,⟨(R Z1407 u92 92),(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2225 43),(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.1.2.1,(zp false [18,20,30] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1580,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1580,Z1580⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,30] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3195,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u86 Z927 86),(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1849,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1849,Z1849⟩,⟨Z2635,(zp false [5,33,51] [] 0 0 (by decide)),Z2635,Z2635⟩,⟨Z3372,(zp false [29,33,63] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(m.conC 11 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1309,(R (zp true [13,41,59] [] 0 0 (by decide)) u78 78),Z1309,Z1309⟩,⟨Z2043,(zp false [17,30] [40] 1 0 (by decide)),Z2043,Z2043⟩,⟨(R Z2865 u24 24),(zp false [17,18,63] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(zb 59 2 (by decide)),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1424,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u96 96),Z1424,Z1424⟩,⟨bk43.2.1.2.1.2.1,(zp false [29,54] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3067,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R Z1621 u93 93) u96 96),(zp true [26,37,61] [] 0 0 (by decide)),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3236,(zp false [24,30,63] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨Z991,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z991,Z991⟩,⟨Z1877,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),Z1877,Z1877⟩,⟨(R (R Z2676 u84 84) u120 120),(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩,⟨Z3433,(zp false [30,39,63] [] 0 0 (by decide)),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 18 0 (by decide)),(zp false [51,54,63] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R (R Z1094 u87 87) u93 93),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨bk109.1.2.1.1.1,(zp false [3,53] [40] 1 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2734,(zp false [9,17,29] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z191 u84 84),(zb 38 4 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1330,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1330,Z1330⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,29] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2963,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2963,Z2963⟩⟩,⟨⟨Z475,(R (zp true [11,13] [32] 0 0 (by decide)) u78 78),Z475,Z475⟩,⟨Z1487,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),Z1487,Z1487⟩,⟨bk109.1.2.2.2.2.2,(zp false [51,53] [40] 1 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R Z3103 u92 92),(zp false [18,53,63] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1746,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1746,Z1746⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,54,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3271,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 22 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1162,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z1970,(zp false [5,51] [40] 1 0 (by decide)),Z1970,Z1970⟩,⟨Z2790,(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),Z2790,Z2790⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(zb 44 5 (by decide)),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨Z1362,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1362,Z1362⟩,⟨Z2203,(zp false [24,33] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z2988,(zp false [17,39,51] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1544 u22 22),(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1544 u22 22),(R Z1544 u22 22)⟩,⟨Z2329,(zp false [3,17,18] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨Z3173,(zp false [20,29,53] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u96 96) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.1.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩,⟨Z3322,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z88,(zb 28 2 (by decide)),Z88,Z88⟩,⟨Z1278,(R (zp true [13,35,41] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z2006,(zp false [9,33] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2843,(zp false [9,51,54] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R Z322 u8 8),(zb 54 5 (by decide)),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R Z1411 u92 92),(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u93 93),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.1.1.1,(R (zp false [27,57] [46] 0 1 (by decide)) u92 92),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [18,24,29] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [28,31] [16] 1 0 (by decide)) u93 93) u96 96),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1584,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,18,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3202,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3202,Z3202⟩⟩,⟨⟨Z945,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z945,Z945⟩,⟨Z1858,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1858,Z1858⟩,⟨Z2645,(zp false [5,51,63] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3378,(zp false [29,39,57] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z151,(zb 33 5 (by decide)),Z151,Z151⟩,⟨Z1313,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1313,Z1313⟩,⟨Z2048,(zp false [17,51] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(m.conC 0 (by decide)),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1428,(R (R (zp true [19,38,55] [] 0 0 (by decide)) u84 84) u120 120),Z1428,Z1428⟩,⟨bk43.2.1.1.2.2.1,(zp false [30,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3074,(zp false [18,29,51] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1626,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1626,Z1626⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3242,(zp false [24,51,53] [] 0 0 (by decide)),Z3242,Z3242⟩⟩,⟨⟨Z998,(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),Z998,Z998⟩,⟨Z1882,(zp false [3,5] [46] 0 1 (by decide)),Z1882,Z1882⟩,⟨(R (R Z2680 u84 84) u120 120),(R (zp false [6,27,33] [] 0 0 (by decide)) u92 92),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩,⟨Z3451,(zp false [33,39,54] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 18 4 (by decide)),(zp false [53,57,63] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u88 (R u86 Z1125 86) 88),(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u87 87) u112 112),(R u88 (R u86 Z1125 86) 88),(R u88 (R u86 Z1125 86) 88)⟩,⟨Z1950,(zp false [3,63] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨(R Z2756 u22 22),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 41 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1341,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1341,Z1341⟩,⟨Z2175,(zp false [20,39] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z2970,(zp false [17,29,39] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z480,(R (R (zp true [11,47] [32] 0 0 (by decide)) u48 48) u112 112),Z480,Z480⟩,⟨Z1519,(R (R (zp true [22,31,62] [] 0 0 (by decide)) u87 87) u96 96),Z1519,Z1519⟩,⟨bk109.1.2.2.1.2,(zp false [53,57] [40] 1 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨bk45.2.2.2.1.1,(zp false [20,24,29] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1769,(R (R (zp true [31,35,55] [] 0 0 (by decide)) u96 96) u120 120),Z1769,Z1769⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,17,24] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3279,(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z3279,Z3279⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 25 0 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1167,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u93 93) u112 112),Z1167,Z1167⟩,⟨Z1982,(zp false [5,57] [40] 1 0 (by decide)),Z1982,Z1982⟩,⟨Z2797,(R (zp false [9,27,54] [] 0 0 (by decide)) u92 92),Z2797,Z2797⟩⟩,⟨⟨(R Z272 u22 22),(zb 48 2 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1382,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1382,Z1382⟩,⟨bk43.1.2.2.2.2.1,(zp false [24,63] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z2993,(zp false [17,51,54] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z512,(R (R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u84 84) u112 112),Z512,Z512⟩,⟨Z1572,(R (zp true [25,31,41] [] 0 0 (by decide)) u96 96),Z1572,Z1572⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,17,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3181,(zp false [20,33,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,25,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1807,(R (zp true [31,59,61] [] 0 0 (by decide)) u96 96),Z1807,Z1807⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3339,(zp false [29,30,39] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 29 2 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1290,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1290,Z1290⟩,⟨Z2022,(zp false [9,54] [40] 1 0 (by decide)),Z2022,Z2022⟩,⟨Z2851,(zp false [9,57,63] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨(R u72 Z331 72),(zb 55 3 (by decide)),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1416,(R (R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u93 93) u96 96),Z1416,Z1416⟩,⟨bk107.1.2.2.1.1,(zp false [29,30] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [28,61] [16] 1 0 (by decide)) u93 93),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1588,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z1588,Z1588⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3207,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3207,Z3207⟩⟩,⟨⟨Z958,(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),Z958,Z958⟩,⟨Z1864,(R (R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1864,Z1864⟩,⟨Z2650,(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),Z2650,Z2650⟩,⟨Z3388,(zp false [29,51,57] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),(zb 35 3 (by decide)),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1317,(R (zp true [14,19,26] [] 0 0 (by decide)) u84 84),Z1317,Z1317⟩,⟨Z2055,(zp false [17,63] [46] 0 1 (by decide)),Z2055,Z2055⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(m.conC 7 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1432,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1432,Z1432⟩,⟨bk107.2.1.2.1.1,(zp false [30,57] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z3078,(zp false [18,30,51] [] 0 0 (by decide)),Z3078,Z3078⟩⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112) u120 120),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨Z1638,(R (R (zp true [28,31,37] [] 0 0 (by decide)) u93 93) u96 96),Z1638,Z1638⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3252,(zp false [24,53,57] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨Z1005,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨Z1887,(zp false [3,18] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨bk49.2.2.1.2.1,(zp false [6,29,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3462,(zp false [33,51,63] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 15 3 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk1.1.1.1.2.2.1⟩,⟨Z1042,(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84) u93 93),Z1042,Z1042⟩,⟨bk45.1.1.2.2.2.2,(zp false [3,29] [46] 0 1 (by decide)),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨bk113.2.2.1.1.1,(zp false [6,33,63] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R u72 Z172 72),(zb 37 2 (by decide)),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1322,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1322,Z1322⟩,⟨(R u72 Z2088 72),(zp false [18,39] [40] 1 0 (by decide)),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2956,(zp false [17,24,54] [] 0 0 (by decide)),Z2956,Z2956⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 62 0 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1468,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1468,Z1468⟩,⟨bk45.1.2.2.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3090,(zp false [18,39,51] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨Z679,(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112),Z679,Z679⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u93 93) u96 96),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk49.1.2.2.1.1,(zp false [3,33,39] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3262,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 19 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u88 (R u86 Z1136 86) 88),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u88 (R u86 Z1136 86) 88),(R u88 (R u86 Z1136 86) 88)⟩,⟨Z1961,(zp false [5,24] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨(R u86 Z2770 86),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 42 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1353,(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),Z1353,Z1353⟩,⟨Z2195,(zp false [20,57] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z2978,(zp false [17,29,63] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨Z495,(R (R (zp true [13,31] [16] 1 0 (by decide)) u78 78) u96 96),Z495,Z495⟩,⟨Z1526,(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1526,Z1526⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z780 16),(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1775,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.2,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨(R (R Z3313 u96 96) u112 112),(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 26 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1254,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u78 78) u96 96),Z1254,Z1254⟩,⟨Z1991,(zp false [9,17] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R Z2834 u120 120),(zp false [9,29,53] [] 0 0 (by decide)),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),(zb 51 5 (by decide)),(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1400,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1400,Z1400⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [27,33] [40] 0 0 (by decide)) u92 92),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2998,(zp false [17,54,63] [] 0 0 (by decide)),Z2998,Z2998⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1577,(zp true [25,37,61] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk109.2.1.2.1.2,(zp false [3,18,24] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3188,(zp false [20,53,63] [] 0 0 (by decide)),Z3188,Z3188⟩⟩,⟨⟨Z907,(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),Z907,Z907⟩,⟨bk107.1.1.2.2.2.1,(R (R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3355,(zp false [29,33,39] [] 0 0 (by decide)),Z3355,Z3355⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 31 2 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R Z1306 u93 93),(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2035,(zp false [17,24] [46] 0 1 (by decide)),Z2035,Z2035⟩,⟨(R Z2862 u24 24),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u72 Z383 72),(m.conC 2 (by decide)),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1421,(R (R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u84 84) u96 96) u112 112),Z1421,Z1421⟩,⟨bk107.1.2.1.2.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3056,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3056,Z3056⟩⟩,⟨⟨Z593,(R (R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u96 96) u112 112),Z593,Z593⟩,⟨Z1617,(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1617,Z1617⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3232,(zp false [24,29,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1874,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1874,Z1874⟩,⟨Z2662,(zp false [6,18,29] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3412,(zp false [29,54,63] [] 0 0 (by decide)),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 17 3 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z1065 u22 22),(R (R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84) u120 120),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨bk109.1.1.2.1.2,(zp false [3,39] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,54,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R u72 Z180 72),(zb 38 1 (by decide)),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1326,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1326,Z1326⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [18,57] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨Z2960,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2960,Z2960⟩⟩,⟨⟨Z466,(zb 62 3 (by decide)),Z466,Z466⟩,⟨Z1475,(R (R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93) u96 96),Z1475,Z1475⟩,⟨bk45.1.2.1.2.2.1,(zp false [39,53] [40] 1 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R Z3100 u92 92),(zp false [18,51,54] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z688,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z688,Z688⟩,⟨Z1731,(R (zp true [28,41,61] [] 0 0 (by decide)) u93 93),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,51,54] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3266,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3266,Z3266⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 20 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1159,(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z1966,(zp false [5,30] [46] 0 1 (by decide)),Z1966,Z1966⟩,⟨(R u86 Z2780 86),(zp false [9,24,63] [] 0 0 (by decide)),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨Z247,(zb 44 1 (by decide)),Z247,Z247⟩,⟨(R Z1357 u92 92),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2199,(zp false [24,29] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨Z2985,(zp false [17,30,63] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨Z505,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),Z505,Z505⟩,⟨Z1535,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1535,Z1535⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3153 u93 93),(zp false [20,29,30] [] 0 0 (by decide)),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1781,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),Z1781,Z1781⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,24,57] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3317,(R (zp false [27,51,54] [] 0 0 (by decide)) u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 27 3 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1267,(R (R (zp true [13,31,61] [] 0 0 (by decide)) u78 78) u96 96),Z1267,Z1267⟩,⟨Z1995,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z1995,Z1995⟩,⟨(R (R Z2838 u87 87) u120 120),(zp false [9,39,51] [] 0 0 (by decide)),(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨Z316,(zb 53 4 (by decide)),Z316,Z316⟩,⟨(R Z1408 u92 92),(R (R (zp true [19,25,31] [] 0 0 (by decide)) u84 84) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [26,31] [16] 1 0 (by decide)) u96 96),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1581,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,18,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3197,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3197,Z3197⟩⟩,⟨⟨(R Z933 u84 84),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1850,(R (R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1850,Z1850⟩,⟨Z2637,(zp false [5,33,63] [] 0 0 (by decide)),Z2637,Z2637⟩,⟨Z3373,(zp false [29,39,51] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z139,(zb 33 0 (by decide)),Z139,Z139⟩,⟨Z1310,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1310,Z1310⟩,⟨Z2044,(zp false [17,30] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨(R Z2866 u24 24),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(m.conC 8 (by decide)),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1425,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u84 84) u96 96),Z1425,Z1425⟩,⟨bk43.2.1.2.2.1.1,(zp false [29,57] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3068,(zp false [18,29,30] [] 0 0 (by decide)),Z3068,Z3068⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [37,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨bk113.1.1.2.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3237,(zp false [24,33,51] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨Z992,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z992,Z992⟩,⟨Z1878,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z1878,Z1878⟩,⟨(R (R Z2677 u84 84) u120 120),(zp false [6,24,29] [] 0 0 (by decide)),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩,⟨Z3434,(zp false [30,51,53] [] 0 0 (by decide)),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 18 1 (by decide)),(zp false [51,57,63] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u88 (R u86 Z1122 86) 88),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87) u93 93),(R u88 (R u86 Z1122 86) 88),(R u88 (R u86 Z1122 86) 88)⟩,⟨Z1939,(zp false [3,54] [40] 1 0 (by decide)),Z1939,Z1939⟩,⟨Z2736,(zp false [9,17,30] [] 0 0 (by decide)),Z2736,Z2736⟩⟩,⟨⟨Z194,(zb 38 5 (by decide)),Z194,Z194⟩,⟨Z1333,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1333,Z1333⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,30] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2965,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2965,Z2965⟩⟩,⟨⟨Z476,(R (zp true [11,31] [32] 0 0 (by decide)) u96 96),Z476,Z476⟩,⟨Z1488,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z1488,Z1488⟩,⟨bk109.1.2.2.2.2.1,(zp false [51,53] [46] 0 1 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R Z3104 u92 92),(zp false [18,54,63] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z750,(R (R (zp true [11,13,31] [] 0 0 (by decide)) u78 78) u96 96),Z750,Z750⟩,⟨Z1754,(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1754,Z1754⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3273,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z3273,Z3273⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 22 5 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1163,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93) u96 96),Z1163,Z1163⟩,⟨Z1975,(zp false [5,53] [40] 1 0 (by decide)),Z1975,Z1975⟩,⟨Z2791,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),Z2791,Z2791⟩⟩,⟨⟨(R Z269 u8 8),(m.conC 4 (by decide)),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1364,(zp true [14,41,59] [] 0 0 (by decide)),Z1364,Z1364⟩,⟨Z2204,(zp false [24,53] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨Z2989,(zp false [17,39,53] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z509,(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),Z509,Z509⟩,⟨(R Z1545 u22 22),(zp true [25,26,59] [] 0 0 (by decide)),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨bk45.2.1.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3176,(zp false [20,29,54] [] 0 0 (by decide)),Z3176,Z3176⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [11,25,28] [] 0 0 (by decide)) u93 93),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨bk43.1.1.2.2.1.2,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u96 96) u112 112),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3325,(R (zp false [27,54,63] [] 0 0 (by decide)) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 28 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1279,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1279,Z1279⟩,⟨Z2017,(zp false [9,39] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨Z2845,(zp false [9,51,57] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨(R Z323 u8 8),(zb 55 0 (by decide)),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1412,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),Z1412,Z1412⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [27,63] [40] 0 0 (by decide)) u92 92),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,24,30] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (R (zp true [28,47] [16] 0 0 (by decide)) u48 48) u93 93) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1585,(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1585,Z1585⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3203,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3203,Z3203⟩⟩,⟨⟨Z953,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z953,Z953⟩,⟨Z1861,(R (R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1861,Z1861⟩,⟨Z2646,(zp false [5,53,63] [] 0 0 (by decide)),Z2646,Z2646⟩,⟨Z3380,(zp false [29,39,63] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z155,(zb 34 4 (by decide)),Z155,Z155⟩,⟨Z1314,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1314,Z1314⟩,⟨Z2049,(zp false [17,54] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,20,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),(m.conC 1 (by decide)),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1429,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1429,Z1429⟩,⟨bk43.2.2.1.1.1,(zp false [30,51] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3075,(zp false [18,29,53] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (R (zp true [47,55] [16] 0 0 (by decide)) u48 48) u112 112) u120 120),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R u16 Z1628 16),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3244,(zp false [24,51,54] [] 0 0 (by decide)),Z3244,Z3244⟩⟩,⟨⟨Z999,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z999,Z999⟩,⟨Z1884,(zp false [3,9] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2681,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩,⟨Z3452,(zp false [33,39,63] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 18 5 (by decide)),(zp false [54,57,63] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u88 (R u86 Z1132 86) 88),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R u88 (R u86 Z1132 86) 88),(R u88 (R u86 Z1132 86) 88)⟩,⟨Z1953,(zp false [5,9] [40] 1 0 (by decide)),Z1953,Z1953⟩,⟨(R Z2757 u22 22),(zp false [9,17,63] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 41 3 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1342,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1342,Z1342⟩,⟨Z2176,(zp false [20,51] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨Z2971,(zp false [17,29,51] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z484,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),Z484,Z484⟩,⟨Z1520,(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1520,Z1520⟩,⟨bk109.2.1.1.2.2.1,(zp false [53,63] [40] 1 0 (by decide)),bk109.2.1.1.2.2.1,bk109.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,24,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R Z774 u80 80),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1770,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z1770,Z1770⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3282,(R (zp false [27,33,51] [] 0 0 (by decide)) u92 92),Z3282,Z3282⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 25 1 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1168,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1168,Z1168⟩,⟨Z1985,(zp false [5,63] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨Z2807,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),Z2807,Z2807⟩⟩,⟨⟨(R (R Z273 u8 8) u22 22),(zb 48 4 (by decide)),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,⟨Z1383,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2994,(zp false [17,51,57] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [19,55] [32] 0 1 (by decide)) u84 84) u120 120),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1573,(R (R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u96 96) u112 112),Z1573,Z1573⟩,⟨bk45.2.1.2.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3182,(zp false [20,39,51] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z883,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z883,Z883⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3340,(zp false [29,30,51] [] 0 0 (by decide)),Z3340,Z3340⟩⟩⟩,⟨⟨⟨Z113,(zb 29 4 (by decide)),Z113,Z113⟩,⟨(R Z1301 u93 93),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u120 120),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2023,(zp false [9,57] [40] 1 0 (by decide)),Z2023,Z2023⟩,⟨Z2852,(zp false [17,18,24] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u72 Z333 72),(m.conC 9 (by decide)),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1417,(R (R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u84 84) u93 93) u112 112),Z1417,Z1417⟩,⟨bk107.2.1.1.1.2.2,(zp false [29,33] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z577 16),(R (zp true [31,38] [32] 0 0 (by decide)) u96 96),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1589,(R (zp true [26,31,38] [] 0 0 (by decide)) u96 96),Z1589,Z1589⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3208,(zp false [24,29,30] [] 0 0 (by decide)),Z3208,Z3208⟩⟩,⟨⟨Z959,(R (zp true [11,31,61] [] 0 0 (by decide)) u96 96),Z959,Z959⟩,⟨Z1866,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1866,Z1866⟩,⟨Z2651,(zp false [6,17,24] [] 0 0 (by decide)),Z2651,Z2651⟩,⟨Z3390,(zp false [29,51,63] [] 0 0 (by decide)),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),(zb 35 4 (by decide)),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1318,(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1318,Z1318⟩,⟨Z2061,(zp false [18,20] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2942,(zp false [17,24,33] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z429,(zb 61 2 (by decide)),Z429,Z429⟩,⟨Z1433,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1433,Z1433⟩,⟨bk107.2.1.1.2.2.2,(zp false [30,63] [40] 1 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z3079,(zp false [18,30,53] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [47,59] [16] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u16 Z1641 16),(R (R (zp true [28,31,38] [] 0 0 (by decide)) u93 93) u96 96),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk113.1.1.1.1.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3255,(zp false [24,54,57] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨Z1009,(R (zp true [13,14,41] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨Z1888,(zp false [3,20] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨bk49.2.1.2.2.1,(zp false [6,29,51] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,⟨Z3463,(zp false [33,53,54] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 17 0 (by decide)),(zp false [39,51,63] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1056,(R (R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84) u96 96),Z1056,Z1056⟩,⟨Z1913,(zp false [3,30] [40] 1 0 (by decide)),Z1913,Z1913⟩,⟨bk113.2.2.2.1.1,(zp false [6,39,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R u72 Z174 72),(zb 37 3 (by decide)),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1323,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1323,Z1323⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [18,51] [40] 1 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2957,(zp false [17,24,57] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(m.conC 6 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1471,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z1471,Z1471⟩,⟨bk45.2.1.1.1.1,(zp false [33,57] [40] 1 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3092,(zp false [18,39,54] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R u16 Z682 16),(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [28,35,61] [] 0 0 (by decide)) u93 93),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3263,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 20 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u88 (R u86 Z1137 86) 88),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u88 (R u86 Z1137 86) 88),(R u88 (R u86 Z1137 86) 88)⟩,⟨Z1962,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1962,Z1962⟩,⟨Z2777,(zp false [9,24,29] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 42 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1354 u92 92),(R (R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u96 96) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2196,(zp false [20,63] [40] 1 0 (by decide)),Z2196,Z2196⟩,⟨Z2979,(zp false [17,30,51] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨Z499,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u48 48) u78 78) u112 112),Z499,Z499⟩,⟨Z1529,(R (R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u87 87) u112 112) u120 120),Z1529,Z1529⟩,⟨bk109.1.2.2.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨bk109.2.2.2.1.1,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1778,(R (R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u96 96) u112 112),Z1778,Z1778⟩,⟨bk113.1.2.1.2.1,(zp false [5,18,30] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 26 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1255,(R (R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u96 96) u112 112),Z1255,Z1255⟩,⟨Z1992,(zp false [9,18] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨(R (R Z2835 u87 87) u120 120),(zp false [9,29,57] [] 0 0 (by decide)),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u72 Z286 72),(zb 53 0 (by decide)),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1403,(R (R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u84 84) u87 87) u112 112),Z1403,Z1403⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z2999,(zp false [17,57,63] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u87 87) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1578,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3189,(zp false [20,54,63] [] 0 0 (by decide)),Z3189,Z3189⟩⟩,⟨⟨(R Z908 u22 22),(R (zp true [11,28,37] [] 0 0 (by decide)) u93 93),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1833,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1833,Z1833⟩,⟨Z2626,(zp false [5,29,54] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3357,(zp false [29,33,51] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 31 3 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1307,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1307,Z1307⟩,⟨Z2038,(R (zp false [17,27] [40] 1 0 (by decide)) u92 92),Z2038,Z2038⟩,⟨(R Z2863 u24 24),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(zb 59 0 (by decide)),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1422,(R (R (R (zp true [19,31,55] [] 0 0 (by decide)) u84 84) u96 96) u120 120),Z1422,Z1422⟩,⟨bk107.2.1.1.2.1.2,(zp false [29,53] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3063,(R (zp false [18,27,54] [] 0 0 (by decide)) u92 92),Z3063,Z3063⟩⟩,⟨⟨Z606,(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),Z606,Z606⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(zp true [26,35,61] [] 0 0 (by decide)),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3234,(zp false [24,30,54] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R Z986 u84 84),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1875,(R (R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112) u120 120),Z1875,Z1875⟩,⟨Z2668,(zp false [6,20,29] [] 0 0 (by decide)),Z2668,Z2668⟩,⟨Z3415,(zp false [29,57,63] [] 0 0 (by decide)),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 17 4 (by decide)),(zp false [51,53,63] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z1067 u22 22),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,51] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,17,24] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z182,(zb 38 2 (by decide)),Z182,Z182⟩,⟨Z1327,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [20,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2961,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2961,Z2961⟩⟩,⟨⟨Z471,(zb 62 4 (by decide)),Z471,Z471⟩,⟨Z1477,(R (R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87) u93 93) u112 112),Z1477,Z1477⟩,⟨bk45.2.1.1.2.2.2,(zp false [39,54] [40] 1 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R Z3101 u92 92),(zp false [18,51,57] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z696,(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),Z696,Z696⟩,⟨Z1742,(R (R (R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u93 93) u112 112) u120 120),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3268,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 20 5 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1160,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z1967,(zp false [5,33] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2781 u120 120),(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z256,(zb 44 2 (by decide)),Z256,Z256⟩,⟨(R Z1359 u92 92),(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2201,(zp false [24,30] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨Z2986,(zp false [17,33,51] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1538,(R (R (zp true [22,55,62] [] 0 0 (by decide)) u87 87) u120 120),Z1538,Z1538⟩,⟨bk109.2.1.2.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3158,(zp false [20,29,39] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1782,(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),Z1782,Z1782⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,24,63] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3318,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 28 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1275,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u78 78) u96 96),Z1275,Z1275⟩,⟨Z1996,(zp false [9,29] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2841,(zp false [9,39,53] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z319,(zb 53 5 (by decide)),Z319,Z319⟩,⟨(R Z1409 u92 92),(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.1.2.2.1,(zp false [18,20,63] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1582,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1582,Z1582⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,18,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3199,(R (zp false [24,27,33] [] 0 0 (by decide)) u92 92),Z3199,Z3199⟩⟩,⟨⟨Z936,(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),Z936,Z936⟩,⟨Z1853,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1853,Z1853⟩,⟨Z2639,(zp false [5,39,51] [] 0 0 (by decide)),Z2639,Z2639⟩,⟨Z3375,(zp false [29,39,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,(zb 33 2 (by decide)),Z141,Z141⟩,⟨Z1311,(R (R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112) u120 120),Z1311,Z1311⟩,⟨Z2046,(zp false [17,39] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2893,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R u72 Z392 72),(zb 59 3 (by decide)),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1426,(R (R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1426,Z1426⟩,⟨bk43.2.1.2.1.1,(zp false [29,63] [40] 1 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3070,(zp false [18,29,33] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z1623 u87 87) u96 96),(R (R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112) u120 120),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3239,(zp false [24,33,57] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨Z993,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z993,Z993⟩,⟨Z1879,(zp false [20] [40,46] 1 0 (by decide)),Z1879,Z1879⟩,⟨(R Z2678 u84 84),(zp false [6,24,57] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3437,(zp false [30,54,63] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 18 2 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u88 (R u86 Z1123 86) 88),(R (R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87) u96 96),(R u88 (R u86 Z1123 86) 88),(R u88 (R u86 Z1123 86) 88)⟩,⟨Z1943,(zp false [3,57] [40] 1 0 (by decide)),Z1943,Z1943⟩,⟨Z2745,(zp false [9,17,39] [] 0 0 (by decide)),Z2745,Z2745⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 41 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1339,(zp true [14,26,62] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨Z2155,(zp false [20,30] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨Z2966,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2966,Z2966⟩⟩,⟨⟨Z477,(R (R (zp true [11,47] [16] 0 0 (by decide)) u48 48) u112 112),Z477,Z477⟩,⟨Z1489,(R (R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u87 87) u96 96) u112 112),Z1489,Z1489⟩,⟨bk109.1.2.2.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3105,(zp false [18,57,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨Z767,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨Z1756,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),Z1756,Z1756⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3275,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3275,Z3275⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 24 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1164,(R (R (zp true [13,28,37] [] 0 0 (by decide)) u78 78) u93 93),Z1164,Z1164⟩,⟨Z1980,(zp false [5,54] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨Z2795,(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),Z2795,Z2795⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),(m.conC 10 (by decide)),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1365,(zp true [14,41,61] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨Z2205,(zp false [24,57] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨Z2990,(zp false [17,39,57] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [19,31] [16] 1 0 (by decide)) u84 84) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u86 Z1563 86),(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3179,(zp false [20,29,63] [] 0 0 (by decide)),Z3179,Z3179⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [11,25,31] [] 0 0 (by decide)) u96 96),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨bk43.1.1.2.2.1.1,(R (R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u96 96) u112 112),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk113.2.1.2.2.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3328,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 28 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1283,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u78 78) u120 120),Z1283,Z1283⟩,⟨Z2020,(zp false [9,51] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨Z2846,(zp false [9,51,63] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u72 Z328 72),(zb 55 1 (by decide)),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1414,(R (R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1414,Z1414⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,24,51] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z559,(R (R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u93 93) u112 112),Z559,Z559⟩,⟨Z1586,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1586,Z1586⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3205,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3205,Z3205⟩⟩,⟨⟨Z954,(R (R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u96 96) u112 112),Z954,Z954⟩,⟨Z1862,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1862,Z1862⟩,⟨Z2647,(zp false [5,54,63] [] 0 0 (by decide)),Z2647,Z2647⟩,⟨Z3382,(zp false [29,51,53] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,(zb 35 1 (by decide)),Z161,Z161⟩,⟨Z1315,(R (R (zp true [13,55,62] [] 0 0 (by decide)) u78 78) u120 120),Z1315,Z1315⟩,⟨Z2050,(zp false [17,57] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 61 0 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1430,(R (R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1430,Z1430⟩,⟨bk107.2.1.2.1.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3076,(zp false [18,29,54] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112) u120 120),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R u16 Z1631 16),(zp true [26,59,61] [] 0 0 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3246,(zp false [24,51,57] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨Z1003,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),Z1003,Z1003⟩,⟨Z1885,(zp false [3,17] [40] 1 0 (by decide)),Z1885,Z1885⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [6,27,57] [] 0 0 (by decide)) u92 92),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3454,(zp false [33,51,53] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 19 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R u88 (R u86 Z1133 86) 88),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R u88 (R u86 Z1133 86) 88),(R u88 (R u86 Z1133 86) 88)⟩,⟨Z1955,(zp false [5,17] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨(R Z2759 u22 22),(R (zp false [9,18,27] [] 0 0 (by decide)) u92 92),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 41 4 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1343,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1343,Z1343⟩,⟨Z2177,(zp false [20,53] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨Z2973,(zp false [17,29,53] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨Z485,(R (R (zp true [13,19] [16] 1 0 (by decide)) u78 78) u84 84),Z485,Z485⟩,⟨Z1522,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1522,Z1522⟩,⟨bk109.2.1.1.2.1,(zp false [53,63] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨bk45.2.2.1.2.2.2,(zp false [20,24,63] [] 0 0 (by decide)),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [11,13,55] [] 0 0 (by decide)) u78 78) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1771,(R (zp true [31,35,61] [] 0 0 (by decide)) u96 96),Z1771,Z1771⟩,⟨bk113.1.2.2.2.1,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3291,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3291,Z3291⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 25 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1170 u24 24),(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1987,(zp false [6,20] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨Z2810,(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),(zb 48 5 (by decide)),(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1385,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1385,Z1385⟩,⟨bk43.2.1.1.1.1,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2995,(zp false [17,51,63] [] 0 0 (by decide)),Z2995,Z2995⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (zp true [22,31] [16] 1 0 (by decide)) u87 87) u96 96),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1574,(R (zp true [25,31,59] [] 0 0 (by decide)) u96 96),Z1574,Z1574⟩,⟨bk45.2.2.1.2.1,(zp false [3,17,51] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3184,(zp false [20,39,54] [] 0 0 (by decide)),Z3184,Z3184⟩⟩,⟨⟨(R Z904 u22 22),(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨bk107.1.1.2.2.1.2,(zp true [35,37,59] [] 0 0 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.2.1.1.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3351,(zp false [29,30,53] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(m.conC 5 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R Z1302 u93 93),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2028,(zp false [17,18] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨Z2854,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2854,Z2854⟩⟩,⟨⟨(R u72 Z335 72),(zb 55 4 (by decide)),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1418,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z1418,Z1418⟩,⟨bk107.2.1.1.2.1.1,(zp false [29,39] [40] 1 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,27,33] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z579,(R (R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u96 96) u112 112),Z579,Z579⟩,⟨Z1590,(R (R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u96 96) u112 112),Z1590,Z1590⟩,⟨(R u49 Z2505 49),(zp false [3,24,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3209,(zp false [24,29,53] [] 0 0 (by decide)),Z3209,Z3209⟩⟩,⟨⟨Z960,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z960,Z960⟩,⟨Z1867,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1867,Z1867⟩,⟨Z2652,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),Z2652,Z2652⟩,⟨Z3403,(zp false [29,53,54] [] 0 0 (by decide)),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z165,(zb 36 2 (by decide)),Z165,Z165⟩,⟨Z1319,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1319,Z1319⟩,⟨Z2076,(zp false [18,29] [40] 1 0 (by decide)),Z2076,Z2076⟩,⟨Z2946,(zp false [17,24,39] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 61 3 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1434,(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1434,Z1434⟩,⟨bk107.2.1.1.2.2.1,(zp false [30,63] [46] 0 1 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3080,(zp false [18,30,57] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u16 Z1644 16),(R (R (zp true [28,31,41] [] 0 0 (by decide)) u93 93) u96 96),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2521 113),(zp false [3,29,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3258,(zp false [24,57,63] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R Z1010 u24 24),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1889,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1889,Z1889⟩,⟨bk113.2.2.1.2.1,(zp false [6,29,53] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3464,(zp false [33,53,63] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
