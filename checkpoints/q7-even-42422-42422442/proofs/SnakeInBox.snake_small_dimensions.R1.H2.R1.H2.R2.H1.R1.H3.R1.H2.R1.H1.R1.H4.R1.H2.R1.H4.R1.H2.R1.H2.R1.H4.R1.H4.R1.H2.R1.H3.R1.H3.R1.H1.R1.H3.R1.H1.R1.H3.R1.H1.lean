import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s23204 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 810734797835321374) (lf 57349) (lf 57349)) (node (lf 29140480991253) (lf 1153024867827712008) (lf 29140480991253) (lf 29140480991253)) (node (lf 6241820701) (lf 1044949475376562256) (lf 6241820701) (lf 6241820701)) (lf 70927023841401)) (node (node (lf 2885804043) (lf 819754091852234798) (lf 2885804043) (lf 2885804043)) (node (lf 34638576148511) (lf 1044938477173276686) (lf 34638576148511) (lf 34638576148511)) (lf 16577781927) (lf 3211577)) (node (node (lf 3691192343) (lf 109958679560250) (lf 3691192343) (lf 3691192343)) (node (lf 8560262142083443753096) (lf 7010564478907416199204) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 70926084202601) (lf 3219847)) (node (node (lf 88859811084653856798556166) (lf 950352991003951142) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 102762974726248130400632852) (lf 1098971775351849002) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528306077753) (lf 6641539518842936737816))) (node (node (node (lf 1597587) (lf 109961766567966) (lf 1597587) (lf 1597587)) (node (lf 134702859460773) (lf 9002677717688710758412) (lf 134702859460773) (lf 134702859460773)) (node (lf 106994141370981130044981282) (lf 8781713133058793504830) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3178761)) (node (node (lf 13758472325) (lf 112157702848558) (lf 13758472325) (lf 13758472325)) (node (lf 2105535) (lf 846767999343181844) (lf 2105535) (lf 2105535)) (lf 136355080093924) (lf 3342661)) (node (node (lf 3825410057) (lf 1117002666804641864) (lf 3825410057) (lf 3825410057)) (node (lf 130306155323595) (lf 1062952877159186468) (lf 130306155323595) (lf 130306155323595)) (lf 2007157) (lf 878301993096364056)) (node (node (lf 57727112224777) (lf 116011631607876) (lf 57727112224777) (lf 57727112224777)) (node (lf 1777875) (lf 103366038847538) (lf 1777875) (lf 1777875)) (lf 8389615675) (lf 810731499703140376))) (node (node (node (lf 10000375941) (lf 376872) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123407757334) (lf 846774595876175884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 8929278100447367282850) (lf 3522845)) (node (node (lf 1712271) (lf 9297978767246163886132) (lf 1712271) (lf 1712271)) (node (lf 125908377247941) (lf 1062930883168108564) (lf 125908377247941) (lf 125908377247941)) (lf 15772246187) (lf 3359063)) (node (node (lf 10478164980977407000588) (lf 16643981424) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 100949364644900102929465414) (lf 846770199574429734) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104933028069) (lf 100066497347638)) (node (node (lf 164933992218636) (lf 7674476113383164837896) (lf 164933992218636) (lf 164933992218636)) (node (lf 5973385289) (lf 8707908135768241799218) (lf 5973385289) (lf 5973385289)) (lf 139105067245805) (lf 10201464856))) (node (node (node (lf 13356032135) (lf 918844280247222312) (lf 13356032135) (lf 13356032135)) (node (lf 66524279119913) (lf 9445669791436188024844) (lf 66524279119913) (lf 66524279119913)) (lf 15906676901) (lf 3309863)) (node (node (lf 46731190509573) (lf 918834384642457654) (lf 46731190509573) (lf 46731190509573)) (node (lf 1646665) (lf 846768000416923684) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 3162479)) (node (node (lf 1351843) (lf 1004392886386851854) (lf 1351843) (lf 1351843)) (node (lf 1513271052884099144) (lf 1071960076548161574) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 2023543) (lf 1597552)) (node (node (lf 32439284441139) (lf 8781397851398063046664) (lf 32439284441139) (lf 32439284441139)) (node (lf 104576584825608356753915930) (lf 1071961172301299768) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 115457138711704186634747998) (lf 13690830876)))) (node (node (node (node (lf 1138821) (lf 10603577374) (lf 1138821) (lf 1138821)) (node (lf 64325255864357) (lf 8560226073697495678984) (lf 64325255864357) (lf 64325255864357)) (node (lf 14832804045) (lf 1062977068025610344) (lf 14832804045) (lf 14832804045)) (lf 141304359002361)) (node (node (lf 11476770955) (lf 98963563118638) (lf 11476770955) (lf 11476770955)) (node (lf 69823216705567) (lf 9445795893325266255886) (lf 69823216705567) (lf 69823216705567)) (lf 66528037642313) (lf 3391803)) (node (node (lf 10268893319) (lf 16643981370) (lf 10268893319) (lf 10268893319)) (node (lf 13893214411) (lf 9002812838871671652388) (lf 13893214411) (lf 13893214411)) (lf 62129722695761) (lf 3441021)) (node (node (lf 126456052375714) (lf 116011094589482) (lf 126456052375714) (lf 126456052375714)) (node (lf 134704470204565) (lf 1044938479052324906) (lf 134704470204565) (lf 134704470204565)) (lf 113643749955258445950812216) (lf 810731499300388888))) (node (node (node (lf 1409359877) (lf 116558836432926) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675319574692) (lf 846766899294666764) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1876163) (lf 9445795923012080205892) (lf 1876163) (lf 1876163)) (lf 3326217)) (node (node (lf 9961448981879698046982) (lf 1117009263874179118) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 614467) (lf 846770198366470164) (lf 614467) (lf 614467)) (lf 1925227) (lf 3244363)) (node (node (lf 118757524684948) (lf 136353133035596) (lf 118757524684948) (lf 118757524684948)) (node (lf 114912724033677) (lf 7674701308757696561188) (lf 114912724033677) (lf 114912724033677)) (lf 68727597867061) (lf 1597468)) (node (node (lf 7181131819) (lf 129756533588076) (lf 7181131819) (lf 7181131819)) (node (lf 1777815) (lf 1062947375842525234) (lf 1777815) (lf 1777815)) (lf 16980599019) (lf 819738698957897752))) (node (node (node (lf 13221666949) (lf 900818886352863272) (lf 13221666949) (lf 13221666949)) (node (lf 1107989974220161190) (lf 855760899175546892) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 7047258149) (lf 3490079)) (node (node (lf 1712265) (lf 109963242962996) (lf 1712265) (lf 1712265)) (node (lf 8412634141899923931268) (lf 1044938477575929876) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8389533805) (lf 3490139)) (node (node (lf 999886538786652302) (lf 139654620758136) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 131405666967695) (lf 801731996895559718) (lf 131405666967695) (lf 131405666967695)) (lf 136905641205941) (lf 1597498)) (node (node (lf 34637770743823) (lf 846758102933078024) (lf 34637770743823) (lf 34637770743823)) (node (lf 8120901657) (lf 9445795913116475555890) (lf 8120901657) (lf 8120901657)) (lf 141304224653533) (lf 1134990677303492632))) (node (node (node (lf 9740205152082650513412) (lf 112157702848552) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11511308765289750364200) (lf 846758103335731214) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1892455) (lf 3457325)) (node (node (lf 117108257235091) (lf 109963377180726) (lf 117108257235091) (lf 117108257235091)) (node (lf 57729796874249) (lf 6567806592340562624548) (lf 57729796874249) (lf 57729796874249)) (lf 69826438094895) (lf 3375473)) (node (node (lf 1351717) (lf 122608164126734) (lf 1351717) (lf 1351717)) (node (lf 14027448521) (lf 801734195918815274) (lf 14027448521) (lf 14027448521)) (lf 16712130803) (lf 16913031292)) (node (node (lf 92487031301390908245950482) (lf 7674611221371986198536) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2056413) (lf 1153049056546455608) (lf 2056413) (lf 2056413)) (lf 115457101795695841518534718) (lf 917532)))) (node (node (node (node (lf 1138823) (lf 9150395795362336374814) (lf 1138823) (lf 1138823)) (node (lf 11363716796102272647188) (lf 9445669789237164769288) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1040479) (lf 1071986466303623276) (lf 1040479) (lf 1040479)) (lf 141304291885304)) (node (node (lf 13624270987) (lf 12214255662) (lf 13624270987) (lf 13624270987)) (node (lf 69823216607263) (lf 738671706507608084) (lf 69823216607263) (lf 69823216607263)) (lf 108807751488355205487820872) (lf 3522875)) (node (node (lf 12282224791) (lf 918844282663174216) (lf 12282224791) (lf 12282224791)) (node (lf 13893197963) (lf 936838887815708708) (lf 13893197963) (lf 13893197963)) (lf 13577380161132323242088) (lf 3359103)) (node (node (lf 31338833174565) (lf 950373881993625642) (lf 31338833174565) (lf 31338833174565)) (node (lf 9002984002601856041108) (lf 1153024870109413418) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905641238745) (lf 10200875032))) (node (node (node (lf 4630618117) (lf 138549069316126) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 9445471633052583362572) (lf 1499191) (lf 1499191)) (lf 1892547) (lf 3211535)) (node (node (lf 10671480967) (lf 17046683694) (lf 10671480967) (lf 10671480967)) (node (lf 1613893) (lf 846774596413046804) (lf 1613893) (lf 1613893)) (lf 16040960235) (lf 3457359)) (node (node (lf 1269787) (lf 116562057658446) (lf 1269787) (lf 1269787)) (node (lf 8707854109071898132676) (lf 9445588739837034741796) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 112434528969722038816768052) (lf 548904)) (node (node (lf 128654337392778) (lf 140752455172224) (lf 128654337392778) (lf 128654337392778)) (node (lf 1827015) (lf 1062952878098710578) (lf 1827015) (lf 1827015)) (lf 70926889558125) (lf 10201022488))) (node (node (node (lf 1006706695) (lf 100059450884136) (lf 1006706695) (lf 1006706695)) (node (lf 9076653868811560468630) (lf 936852085981970444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7852564517) (lf 3195173)) (node (node (lf 10403094675) (lf 9298077846437966217268) (lf 10403094675) (lf 10403094675)) (node (lf 6912811079) (lf 1153024868633018388) (lf 6912811079) (lf 6912811079)) (lf 139104127639757) (lf 3228003)) (node (node (lf 8191210140077751713934) (lf 950352988990685192) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8781650092566125265038) (lf 1044926379994841126) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 139104664330421) (lf 112163273179212)) (node (node (lf 61027123585063) (lf 738665109437841416) (lf 61027123585063) (lf 61027123585063)) (node (lf 16711885001) (lf 114361826410552) (lf 16711885001) (lf 16711885001)) (lf 139104127525053) (lf 113254932480028))) (node (node (node (lf 10268778631) (lf 14227767336) (lf 10268778631) (lf 10268778631)) (node (lf 11585104751532957909034) (lf 7010501416418004992014) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 7449927719) (lf 3424565)) (node (node (lf 117110136316053) (lf 116560447045686) (lf 117110136316053) (lf 117110136316053)) (node (lf 128107132035269) (lf 7231889378995314442276) (lf 128107132035269) (lf 128107132035269)) (lf 139654017663206) (lf 3195253)) (node (node (lf 125356406513826) (lf 950352989795991572) (lf 125356406513826) (lf 125356406513826)) (node (lf 1745107) (lf 8707664936990316838954) (lf 1745107) (lf 1745107)) (lf 17114783987) (lf 83565568294936)) (node (node (lf 1089971177462849698) (lf 1044909887320424456) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728715) (lf 882809993186279486) (lf 1728715) (lf 1728715)) (lf 140204578824383) (lf 86864505929758)))) (node (node (node (node (lf 1204363) (lf 9371765731446508404766) (lf 1204363) (lf 1204363)) (node (lf 99517816152213) (lf 6051198665889813790732) (lf 99517816152213) (lf 99517816152213)) (node (lf 1826975) (lf 1153055657642950772) (lf 1826975) (lf 1826975)) (lf 3219847)) (node (node (lf 1155085) (lf 136347495383086) (lf 1155085) (lf 1155085)) (node (lf 140200551833759) (lf 8707601874500905631764) (lf 140200551833759) (lf 140200551833759)) (lf 108807751488355205353373736) (lf 3195205)) (node (node (lf 31337759301641) (lf 116561655005256) (lf 31337759301641) (lf 31337759301641)) (node (lf 44535388872717) (lf 1153011673150717988) (lf 44535388872717) (lf 44535388872717)) (lf 16443662515) (lf 3473791)) (node (node (lf 57728185999399) (lf 1098994318964588586) (lf 57728185999399) (lf 57728185999399)) (node (lf 680007) (lf 9003056036550084984874) (lf 680007) (lf 680007)) (lf 1153058410315186392) (lf 954846689523777560))) (node (node (node (lf 9463472261) (lf 100059182383144) (lf 9463472261) (lf 9463472261)) (node (lf 34638307680295) (lf 846770197829599244) (lf 34638307680295) (lf 34638307680295)) (lf 1925283) (lf 3293461)) (node (node (lf 9597722761) (lf 819754092120686644) (lf 9597722761) (lf 9597722761)) (node (lf 117111747322053) (lf 9445534687845413175316) (lf 117111747322053) (lf 117111747322053)) (lf 16846282987) (lf 3391829)) (node (node (lf 10671579283) (lf 14227996756) (lf 10671579283) (lf 10671579283)) (node (lf 8707854107422429315212) (lf 9003074047650059616292) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641320661) (lf 1597486)) (node (node (lf 7315218445) (lf 1071984262045827155) (lf 7315218445) (lf 7315218445)) (node (lf 1630359) (lf 7674701316454277955634) (lf 1630359) (lf 1630359)) (lf 14020102025499227553884) (lf 918817894384107544))) (node (node (node (lf 9597689991) (lf 475176) (lf 9597689991) (lf 9597689991)) (node (lf 31339772715033) (lf 1098981672567603212) (lf 31339772715033) (lf 31339772715033)) (lf 15638241477) (lf 3162407)) (node (node (lf 46731190509587) (lf 136351522422836) (lf 46731190509587) (lf 46731190509587)) (node (lf 13490512007) (lf 9445795896623801139220) (lf 13490512007) (lf 13490512007)) (lf 130307833233612) (lf 3260777)) (node (node (lf 303139) (lf 116011094343692) (lf 303139) (lf 303139)) (node (lf 62127843434573) (lf 882808892198256678) (lf 62127843434573) (lf 62127843434573)) (lf 9298276040563618382004) (lf 14228676692)) (node (node (lf 11142328850567594852390) (lf 9445471630853560107016) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1007709) (lf 134153036005432) (lf 1007709) (lf 1007709)) (lf 9445872513899808129212) (lf 12080021532))) (node (node (node (lf 13490135177) (lf 16912449576) (lf 13490135177) (lf 13490135177)) (node (lf 16980091061) (lf 801718802756026382) (lf 16980091061) (lf 16980091061)) (lf 15638257831) (lf 3408183)) (node (node (lf 954862087250813074) (lf 138550679928886) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7969930299079227113608) (lf 9002776810074652622884) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1144045712696983758) (lf 3408249)) (node (node (lf 1368103) (lf 116009483042852) (lf 1368103) (lf 1368103)) (node (lf 1744981) (lf 103365501976618) (lf 1744981) (lf 1744981)) (lf 16577781943) (lf 10200776728)) (node (node (lf 1482805) (lf 936852085713534984) (lf 1482805) (lf 1482805)) (node (lf 1663131) (lf 1153025970829000766) (lf 1663131) (lf 1663131)) (lf 9445881521099197104318) (lf 10603528222))))) (node (node (node (node (node (lf 155655) (lf 819741997224280094) (lf 155655) (lf 155655)) (node (lf 64324987412517) (lf 7674701293364533772296) (lf 64324987412517) (lf 64324987412517)) (node (lf 8389369933) (lf 1062963873886077008) (lf 8389369933) (lf 8389369933)) (lf 70927023841393)) (node (node (lf 5033287691) (lf 98959939239982) (lf 5033287691) (lf 5033287691)) (node (lf 69823216705591) (lf 1062952875682791438) (lf 69823216705591) (lf 69823216705591)) (lf 15503777959) (lf 3277113)) (node (node (lf 3691241495) (lf 13690830906) (lf 3691241495) (lf 3691241495)) (node (lf 1663051) (lf 7674647265562168016932) (lf 1663051) (lf 1663051)) (lf 62129856913489) (lf 3375485)) (node (node (lf 88859811120682653817520134) (lf 116011094556710) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 102762974726246480931749908) (lf 855787294702420010) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 70926621024313) (lf 86871619387416))) (node (node (node (lf 7158066364012550996100) (lf 900806794409476126) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702859460757) (lf 6272631652368769122316) (lf 134702859460757) (lf 134702859460757)) (node (lf 1892581) (lf 9445795919713545322558) (lf 1892581) (lf 1892581)) (lf 3211529)) (node (node (lf 112159649513604) (lf 13825065006) (lf 112159649513604) (lf 112159649513604)) (node (lf 2105533) (lf 9445480644649884631060) (lf 2105533) (lf 2105533)) (lf 128108541542600) (lf 3424585)) (node (node (lf 5973155865) (lf 113263388508236) (lf 5973155865) (lf 5973155865)) (node (lf 130305886871749) (lf 1071960076413943844) (lf 130305886871749) (lf 130305886871749)) (lf 68727597867123) (lf 10939990040)) (node (node (lf 57728185999369) (lf 122609506680912) (lf 57728185999369) (lf 57728185999369)) (node (lf 1827033) (lf 855781789896474674) (lf 1827033) (lf 1827033)) (lf 8523833403) (lf 98966247473176))) (node (node (node (lf 11074117765) (lf 7516569640) (lf 11074117765) (lf 11074117765)) (node (lf 105015642841255) (lf 7010564465713276665868) (lf 105015642841255) (lf 105015642841255)) (lf 1876069) (lf 3359007)) (node (node (lf 1155209) (lf 12080070708) (lf 1155209) (lf 1155209)) (node (lf 117111747289221) (lf 1098959680723943444) (lf 117111747289221) (lf 117111747289221)) (lf 9224444023324234301610) (lf 3424599)) (node (node (lf 1302559) (lf 16912449648) (lf 1302559) (lf 1302559)) (node (lf 100949364644900102929465358) (lf 7010528451209908797478) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104933028053) (lf 12215148598)) (node (node (lf 34637770743847) (lf 846754804398145544) (lf 34637770743847) (lf 34637770743847)) (node (lf 8120901717) (lf 9003056040948131495986) (lf 8120901717) (lf 8120901717)) (lf 139105067245757) (lf 136349643374616))) (node (node (node (lf 1122313) (lf 13422362664) (lf 1122313) (lf 1122313)) (node (lf 66524279119897) (lf 8781713105571002810380) (lf 66524279119897) (lf 66524279119897)) (lf 16443547845) (lf 3326247)) (node (node (lf 46732801187861) (lf 12214288438) (lf 46732801187861) (lf 46732801187861)) (node (lf 57729796874309) (lf 7674593222366639472676) (lf 57729796874309) (lf 57729796874309)) (lf 69826572574799) (lf 3244399)) (node (node (lf 1368227) (lf 950352989393338382) (lf 1368227) (lf 1368227)) (node (lf 1513271052884082760) (lf 1098981674312433702) (lf 1513271052884082760) (lf 1513271052884082760)) (lf 8523817079) (lf 16644333688)) (node (node (lf 63225878470707) (lf 9445480638052814864392) (lf 63225878470707) (lf 63225878470707)) (node (lf 1827037) (lf 1098982770468175928) (lf 1827037) (lf 1827037)) (lf 115457138711704186634616894) (lf 13825064988)))) (node (node (node (node (lf 1204357) (lf 1116979577059917854) (lf 1204357) (lf 1204357)) (node (lf 64325255864341) (lf 8707800026287440527368) (lf 64325255864341) (lf 64325255864341)) (node (lf 16980353237) (lf 1071984267280367720) (lf 16980353237) (lf 16980353237)) (lf 17249067261)) (node (node (lf 13624254603) (lf 1116991671687872558) (lf 13624254603) (lf 13624254603)) (node (lf 34638307647519) (lf 9445804900524521013262) (lf 34638307647519) (lf 34638307647519)) (lf 66528037642281) (lf 3440955)) (node (node (lf 12282175639) (lf 16912449594) (lf 12282175639) (lf 12282175639)) (node (lf 15772262603) (lf 9445534696641506197540) (lf 15772262603) (lf 15772262603)) (lf 70926084186193) (lf 3473789)) (node (node (lf 126455045701766) (lf 122608164356138) (lf 126455045701766) (lf 126455045701766)) (node (lf 9003002018649834406084) (lf 1062952877561839658) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 113643749955258445145505848) (lf 900803493189976088))) (node (node (node (lf 2483101701) (lf 9298113863140357341214) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675319574676) (lf 7010501415318493364236) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1876131) (lf 9003074071839315427408) (lf 1876131) (lf 1876131)) (lf 3195149)) (node (node (lf 9961593105863866925062) (lf 917550) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1614019) (lf 7010528441314304147476) (lf 1614019) (lf 1614019)) (lf 7449976939) (lf 3375437)) (node (node (lf 972861642219094152) (lf 138552156323916) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 130306155323533) (lf 8560145024297365651492) (lf 130306155323533) (lf 130306155323533)) (lf 66528305913909) (lf 13087522846)) (node (node (lf 11476942986) (lf 129757338894444) (lf 11476942986) (lf 11476942986)) (node (lf 1728711) (lf 1098976173398360114) (lf 1728711) (lf 1728711)) (lf 17114816755) (lf 7822239225953552613400))) (node (node (node (lf 13221798021) (lf 12080021544) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220161174) (lf 1062926485121597452) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 7315693637) (lf 3244321)) (node (node (lf 114358739894408) (lf 900818889037381684) (lf 114358739894408) (lf 114358739894408)) (node (lf 8412670170696942895236) (lf 1062952876085444628) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7584194637) (lf 3318163)) (node (node (lf 999903581552459926) (lf 139654889193596) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8781650092566125297862) (lf 846774597621006374) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 136905641074869) (lf 13423370312)) (node (node (lf 61027123585067) (lf 7674512142180183867400) (lf 61027123585067) (lf 61027123585067)) (node (lf 14564368585) (lf 9445831941913494585394) (lf 14564368585) (lf 14564368585)) (lf 139104664527069) (lf 10603446300))) (node (node (node (lf 79791760605869319544422404) (lf 13825065000) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11511308765289750364184) (lf 6125057700878335901710) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 7449944167) (lf 3506477)) (node (node (lf 117110136283283) (lf 112162400469046) (lf 117110136283283) (lf 117110136283283)) (node (lf 99135754527527676485877768) (lf 765702100364902436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 110621361578709332567834670) (lf 3457393)) (node (node (lf 3557105701) (lf 950363984509779982) (lf 3557105701) (lf 3557105701)) (node (lf 14027432137) (lf 846774597889441834) (lf 14027432137) (lf 14027432137)) (lf 17114800375) (lf 17046986878)) (node (node (lf 133602945179827) (lf 7674647250169005228040) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810587) (lf 1099008059235991608) (lf 1810587) (lf 1810587)) (lf 141304358985975) (lf 16643981340)))) (node (node (node (node (lf 1204359) (lf 819741997492781086) (lf 1204359) (lf 1204359)) (node (lf 103915996995749) (lf 8707908112678497615880) (lf 103915996995749) (lf 103915996995749)) (node (lf 778271) (lf 1099008064067895404) (lf 778271) (lf 778271)) (lf 3162371)) (node (node (lf 11476885643) (lf 1116992771199516718) (lf 11476885643) (lf 11476885643)) (node (lf 12819292319) (lf 846766899831537684) (lf 12819292319) (lf 12819292319)) (lf 108807751488355205487820840) (lf 3350935)) (node (node (lf 12282159239) (lf 9150503904843137646664) (lf 12282159239) (lf 12282159239)) (node (lf 8634004080183119200394) (lf 1044925280483213348) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 13577380161132323209296) (lf 3383707)) (node (node (lf 22542605918217) (lf 1044951123436044330) (lf 22542605918217) (lf 22542605918217)) (node (lf 9003002017000365523092) (lf 7674701312056231444522) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1153058410315284712) (lf 1116976278524985368))) (node (node (node (lf 2483200005) (lf 139648580960286) (lf 2483200005) (lf 2483200005)) (node (lf 34638441930803) (lf 846767998806310924) (lf 34638441930803) (lf 34638441930803)) (lf 1892515) (lf 3293455)) (node (node (lf 13892706439) (lf 136347495825454) (lf 13892706439) (lf 13892706439)) (node (lf 97926681079912863791333380) (lf 7674647256766074994708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16846266603) (lf 3244369)) (node (node (lf 2080612379) (lf 13825343566) (lf 2080612379) (lf 2080612379)) (node (lf 8117504253868195217548) (lf 8560226089090658467876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 112434676543674628493180980) (lf 1597480)) (node (node (lf 128654337392778) (lf 1062972120357503038) (lf 128654337392778) (lf 128654337392778)) (node (lf 2023647) (lf 1071960077353467954) (lf 2023647) (lf 2023647)) (lf 114852675792889672658419804) (lf 1116976278525132824))) (node (node (node (lf 2617319431) (lf 954863182198259752) (lf 2617319431) (lf 2617319431)) (node (lf 31339772813353) (lf 1044938477039058956) (lf 31339772813353) (lf 31339772813353)) (lf 6778560549) (lf 3227941)) (node (node (lf 12013707411) (lf 113261777895476) (lf 12013707411) (lf 12013707411)) (node (lf 4899528711) (lf 8781505944386189901844) (lf 4899528711) (lf 4899528711)) (lf 139104127590605) (lf 3309923)) (node (node (lf 2080612377) (lf 116011094310920) (lf 2080612377) (lf 2080612377)) (node (lf 8781650092016033906830) (lf 1071947978161717286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 134705544077493) (lf 1135019269370642508)) (node (node (lf 61026049777679) (lf 846766899026231304) (lf 61026049777679) (lf 61026049777679)) (node (lf 14564270233) (lf 127555966140472) (lf 14564270233) (lf 14564270233)) (lf 9445872513900345131228) (lf 327708))) (node (node (node (lf 110511187370119) (lf 1117009263874179112) (lf 110511187370119) (lf 110511187370119)) (node (lf 11585104751532957909018) (lf 9445471634152094990350) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16040927463) (lf 3506485)) (node (node (lf 117110136283269) (lf 9371900852629469298742) (lf 117110136283269) (lf 117110136283269)) (node (lf 128107668906181) (lf 8560054952304818077732) (lf 128107668906181) (lf 128107668906181)) (lf 131407344877774) (lf 3277173)) (node (node (lf 125355399856260) (lf 1062965520469164052) (lf 125355399856260) (lf 125355399856260)) (node (lf 1728707) (lf 8781451913285289263146) (lf 1728707) (lf 1728707)) (lf 16577880247) (lf 83565970948120)) (node (node (lf 8929043885775664726162) (lf 1062924286098341896) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 2056403) (lf 1062953978281427006) (lf 2056403) (lf 2056403)) (lf 140204310388927) (lf 810734797835272222)))) (node (node (node (node (lf 1335435) (lf 954849988058759198) (lf 1335435) (lf 1335435)) (node (lf 134702322573477) (lf 6567707499954620760076) (lf 134702322573477) (lf 134702322573477)) (node (lf 843877) (lf 8560226103384309628990) (lf 843877) (lf 843877)) (lf 3252619)) (node (node (lf 5167620109) (lf 139646432919598) (lf 5167620109) (lf 5167620109)) (node (lf 139650796011678) (lf 9002749779680795328532) (lf 139650796011678) (lf 139650796011678)) (lf 136904835915977) (lf 3227973)) (node (node (lf 1677893641) (lf 13422690376) (lf 1677893641) (lf 1677893641)) (node (lf 59928820162573) (lf 855787294299766820) (lf 59928820162573) (lf 59928820162573)) (lf 16577880243) (lf 3506559)) (node (node (lf 57727112241161) (lf 1153037514493132842) (lf 57727112241161) (lf 57727112241161)) (node (lf 974919) (lf 9445777894319919530026) (lf 974919) (lf 974919)) (lf 1153058410180968664) (lf 10200924184))) (node (node (node (lf 10000343173) (lf 3892690984) (lf 10000343173) (lf 10000343173)) (node (lf 93694038668630720082395158) (lf 7010528436916257636364) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1990851) (lf 3391773)) (node (node (lf 1171597) (lf 100067638165556) (lf 1171597) (lf 1171597)) (node (lf 112713432342661) (lf 103364025581588) (lf 112713432342661) (lf 112713432342661)) (lf 16040943819) (lf 3424597)) (node (node (lf 10671579275) (lf 136353669906516) (lf 10671579275) (lf 10671579275)) (node (lf 8707854109071898083468) (lf 9445795905419894161444) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 136905641320629) (lf 819754099167117364)) (node (node (lf 7315169293) (lf 1071984269629177960) (lf 7315169293) (lf 7315169293)) (node (lf 2023575) (lf 8707718984583891894322) (lf 2023575) (lf 2023575)) (lf 14020088513050675347548) (lf 9298077831044803428376))) (node (node (node (lf 11208302727) (lf 7516667944) (lf 11208302727) (lf 11208302727)) (node (lf 66524279136297) (lf 1153024868096147468) (lf 66524279136297) (lf 66524279136297)) (lf 15638241445) (lf 3211559)) (node (node (lf 29139004497941) (lf 138550545711156) (lf 29139004497941) (lf 29139004497941)) (node (lf 15503843527) (lf 9445831925420820168724) (lf 15503843527) (lf 15503843527)) (lf 138554371817676) (lf 3309929)) (node (node (lf 319523) (lf 122608164110348) (lf 319523) (lf 319523)) (node (lf 62127843434569) (lf 936852087726800934) (lf 62127843434569) (lf 62127843434569)) (lf 9150688575524852891828) (lf 917539)) (node (node (lf 11142328850567594852366) (lf 846767998537875464) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 761883) (lf 140750105870392) (lf 761883) (lf 761883)) (lf 9335178535360133824700) (lf 12214255644))) (node (node (node (lf 900803497552822404) (lf 17046683688) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16912982196) (lf 103363622928398) (lf 16912982196) (lf 16912982196)) (lf 16577847527) (lf 3424567)) (node (node (lf 954862087049461892) (lf 139650191573046) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8560226109437932765320) (lf 9445498667844487168036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856946281) (lf 3424633)) (node (node (lf 30239724216359) (lf 116011094540324) (lf 30239724216359) (lf 30239724216359)) (node (lf 64327135043605) (lf 855777391849963562) (lf 64327135043605) (lf 64327135043605)) (lf 2039929) (lf 1116976278524887064)) (node (node (lf 31339638579237) (lf 1044938476770623496) (lf 31339638579237) (lf 31339638579237)) (node (lf 2056347) (lf 936856487249707076) (lf 2056347) (lf 2056347)) (lf 9445881518900173848766) (lf 86868935114782))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 86865311285278) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64324987412501) (lf 8560145008904202862600) (lf 64324987412501) (lf 64324987412501)) (node (lf 6241755165) (lf 1071971073140834384) (lf 6241755165) (lf 6241755165)) (lf 70927023808625)) (node (node (lf 9597722763) (lf 954862082686615598) (lf 9597722763) (lf 9597722763)) (node (lf 34638576082975) (lf 1071960074937548814) (lf 34638576082975) (lf 34638576082975)) (lf 9076870068535266164902) (lf 3309881)) (node (node (lf 10268893331) (lf 14227767354) (lf 10268893331) (lf 10268893331)) (node (lf 5302231115) (lf 8560090981101837107236) (lf 5302231115) (lf 5302231115)) (lf 70926084202577) (lf 3391869)) (node (node (lf 127005875298439) (lf 950357389318963242) (lf 127005875298439) (lf 127005875298439)) (node (lf 134704738771093) (lf 882808892466692138) (lf 134704738771093) (lf 134704738771093)) (lf 113643749955258445950943320) (lf 711652311524687896))) (node (node (node (lf 1089541) (lf 9150485867354883948574) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 6567779557548658819084) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925349) (lf 8707800059272789360708) (lf 1925349) (lf 1925349)) (lf 3227913)) (node (node (lf 1171471) (lf 113257214492718) (lf 1171471) (lf 1171471)) (node (lf 17181425852) (lf 6567806583544469602324) (lf 17181425852) (lf 17181425852)) (lf 136355080093896) (lf 3490121)) (node (node (lf 84122707067016) (lf 116561923440716) (lf 84122707067016) (lf 84122707067016)) (node (lf 130305886871693) (lf 1098981674178215972) (lf 130305886871693) (lf 130305886871693)) (lf 68727329415253) (lf 13087473688)) (node (node (lf 3959808043) (lf 127557510332520) (lf 3959808043) (lf 3959808043)) (node (lf 1777863) (lf 936846584397103154) (lf 1777863) (lf 1777863)) (lf 17114833147) (lf 810731503327019032))) (node (node (node (lf 13221601413) (lf 139646432821288) (lf 13221601413) (lf 13221601413)) (node (lf 135801968418983) (lf 8707664920497642422284) (lf 135801968418983) (lf 135801968418983)) (lf 7315726437) (lf 3408159)) (node (node (lf 14026907785) (lf 98963563167796) (lf 14026907785) (lf 14026907785)) (node (lf 125908377182341) (lf 1153002877057695764) (lf 125908377182341) (lf 125908377182341)) (lf 1941613) (lf 3359067)) (node (node (lf 4228112399) (lf 17046683760) (lf 4228112399) (lf 4228112399)) (node (lf 100949364644900102929432590) (lf 8707628905994274553894) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104933028021) (lf 13087719478)) (node (node (lf 25841409253391) (lf 7674485120582419595272) (lf 25841409253391) (lf 25841409253391)) (node (lf 5973385241) (lf 9445777898717966041138) (lf 5973385241) (lf 5973385241)) (lf 139105067180221) (lf 138548666662936))) (node (node (node (lf 9740061028098481635332) (lf 1117002666804314152) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 66524279021593) (lf 9445795892225754628108) (lf 66524279021593) (lf 66524279021593)) (lf 16443547813) (lf 3375405)) (node (node (lf 83418980840614172431630340) (lf 1116992771199549494) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 44535120437257) (lf 8781397866791225835556) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574767) (lf 3285391)) (node (node (lf 1400995) (lf 122605076414478) (lf 1400995) (lf 1400995)) (node (lf 114912858317001) (lf 1153024869840977958) (lf 114912858317001) (lf 114912858317001)) (lf 8121147447) (lf 16644595832)) (node (node (lf 92484965266054652776169490) (lf 765686707202113544) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1810643) (lf 1153025966801928248) (lf 1810643) (lf 1810643)) (lf 115457138711704186097745982) (lf 14227767324)))) (node (node (node (node (lf 1335429) (lf 1144001175226794014) (lf 1335429) (lf 1335429)) (node (lf 64324987297813) (lf 8781587002582412951560) (lf 64324987297813) (lf 64324987297813)) (node (lf 16980353229) (lf 1099005865044639848) (lf 16980353229) (lf 16980353229)) (lf 17249067257)) (node (node (lf 10403045515) (lf 100059450884142) (lf 10403045515) (lf 10403045515)) (node (lf 69823216672815) (lf 6272631656766815633428) (lf 69823216672815) (lf 69823216672815)) (lf 62129453998121) (lf 3473723)) (node (node (lf 10671546515) (lf 17046683706) (lf 10671546515) (lf 10671546515)) (node (lf 13758980235) (lf 103365099323428) (lf 13758980235) (lf 13758980235)) (lf 70926084153425) (lf 3506557)) (node (node (lf 1035927981061849222) (lf 950363986388828202) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117540287063797563540) (lf 1071960076816597034) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 113643749955257345633878072) (lf 927825091356852248))) (node (node (node (lf 4630585349) (lf 10604118046) (lf 4630585349) (lf 4630585349)) (node (lf 1098977826827436180) (lf 8781388846397831544844) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1925351) (lf 9445795929609149972560) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 10671480971) (lf 16643981358) (lf 10671480971) (lf 10671480971)) (node (lf 1630403) (lf 9002776801278559600660) (lf 1630403) (lf 1630403)) (lf 7449960491) (lf 3490125)) (node (node (lf 118757524684936) (lf 139651667968076) (lf 118757524684936) (lf 118757524684936)) (node (lf 130305886822541) (lf 8707718976887310499876) (lf 130305886822541) (lf 130305886822541)) (lf 68727329300565) (lf 327715)) (node (node (lf 15704875170) (lf 130856850522222) (lf 15704875170) (lf 15704875170)) (node (lf 2023635) (lf 1153019369732112434) (lf 2023635) (lf 2023635)) (lf 17114816747) (lf 100065759117336))) (node (node (node (lf 7231862348606289805445) (lf 98963563118632) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1107986125593821334) (lf 855787292689154060) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 7315693605) (lf 3277089)) (node (node (lf 3422724115) (lf 9150485879449511854132) (lf 3422724115) (lf 3422724115)) (node (lf 8412670172895966150788) (lf 1071960075340202004) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 8389501005) (lf 3514795)) (node (node (lf 999903581552459918) (lf 1135043453861691504) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8191291231262545068174) (lf 7010564480006927826982) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664461525) (lf 13691543628)) (node (node (lf 61026049810447) (lf 8707529810309797806088) (lf 61026049810447) (lf 61026049810447)) (node (lf 16711885013) (lf 104466221613112) (lf 16711885013) (lf 16711885013)) (lf 139104664527037) (lf 3087335452))) (node (node (node (lf 9740205152083657170950) (lf 113257214492712) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 34638576115755) (lf 6272631653468280750094) (lf 34638576115755) (lf 34638576115755)) (lf 7047274567) (lf 3457327)) (node (node (lf 99516071190661) (lf 9371864823832450269238) (lf 99516071190661) (lf 99516071190661)) (node (lf 128106595147973) (lf 846770199440212004) (lf 128106595147973) (lf 128106595147973)) (lf 110620845065368920025317422) (lf 3482023)) (node (node (lf 88255274414891845003001860) (lf 1044957718626762766) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 114912791199944) (lf 7010564482205951082538) (lf 114912791199944) (lf 114912791199944)) (lf 16712130791) (lf 17047249022)) (node (node (lf 133602945163411) (lf 103363220275208) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827019) (lf 1153051255569743928) (lf 1827019) (lf 1827019)) (lf 141304358985967) (lf 16912449564)))) (node (node (node (node (lf 1335431) (lf 7527091324072197799966) (lf 1335431) (lf 1335431)) (node (lf 103915996995733) (lf 9445777875628221857800) (lf 103915996995733) (lf 103915996995733)) (node (lf 1827023) (lf 1153051259596439660) (lf 1827023) (lf 1827023)) (lf 3187075)) (node (node (lf 13624500363) (lf 1144014369366392878) (lf 13624500363) (lf 13624500363)) (node (lf 17114325175) (lf 7010501419716539875348) (lf 17114325175) (lf 17114325175)) (lf 108807456308923179341512744) (lf 3547567)) (node (node (lf 6715326495144419672198) (lf 113263120072776) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1679437) (lf 1062939679261130788) (lf 1679437) (lf 1679437)) (lf 13577380161132188991568) (lf 3408255)) (node (node (lf 57727112241189) (lf 1062965521945559082) (lf 57727112241189) (lf 57727112241189)) (node (lf 729159) (lf 8707718980185845383210) (lf 729159) (lf 729159)) (lf 1153058410315284696) (lf 810731499300438040))) (node (node (node (lf 4630683653) (lf 1116979577060458526) (lf 4630683653) (lf 4630683653)) (node (lf 31339772796967) (lf 6567806579146423091212) (lf 31339772796967) (lf 31339772796967)) (lf 1990891) (lf 3326223)) (node (node (lf 13892837519) (lf 138546787516462) (lf 13892837519) (lf 13892837519)) (node (lf 97926681115941660810297348) (lf 8707664924895688933396) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726091) (lf 3342673)) (node (node (lf 3959660571) (lf 136353267253326) (lf 3959660571) (lf 3959660571)) (node (lf 8707800064226900869260) (lf 9445777891021384646692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 112434676557187076642734132) (lf 10939220014)) (node (node (lf 2885984269) (lf 1071972722542493758) (lf 2885984269) (lf 2885984269)) (node (lf 1826967) (lf 1098981675117740082) (lf 1826967) (lf 1826967)) (lf 14020102025499227619436) (lf 9150485864056349065240))) (node (node (node (lf 2617368583) (lf 12214255656) (lf 2617368583) (lf 2617368583)) (node (lf 31339772813337) (lf 1062952875548573708) (lf 31339772813337) (lf 31339772813337)) (lf 15906709733) (lf 3260709)) (node (node (lf 12013756563) (lf 116560312827956) (lf 12013756563) (lf 12013756563)) (node (lf 13893181639) (lf 8707800032884510294036) (lf 13893181639) (lf 13893181639)) (lf 1135037413930598604) (lf 3178857)) (node (node (lf 19327598620) (lf 122608164077576) (lf 19327598620) (lf 19327598620)) (node (lf 1712209) (lf 1153012772662345766) (lf 1712209) (lf 1712209)) (lf 9298276040563618513108) (lf 13826023502)) (node (node (lf 61027123585039) (lf 7010501413119470108680) (lf 61027123585039) (lf 61027123585039)) (node (lf 16711884953) (lf 129754989428792) (lf 16711884953) (lf 16711884953)) (lf 9445872513900345131196) (lf 98959536537628))) (node (node (node (lf 10268778629) (lf 917544) (lf 10268778629) (lf 10268778629)) (node (lf 11585104751532957843482) (lf 846767998940528654) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16577798375) (lf 3522869)) (node (node (lf 810731505810817156) (lf 12214730806) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 128106595131529) (lf 8707628904894762926116) (lf 128106595131529) (lf 128106595131529)) (lf 139654017663182) (lf 3252619)) (node (node (lf 1026919682161262724) (lf 950352990869733412) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1990867) (lf 9002812842170206535722) (lf 1990867) (lf 1990867)) (lf 17114783975) (lf 819738698689249304)) (node (node (lf 1089970077883973778) (lf 1152996279987929096) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728667) (lf 1071961177536184382) (lf 1728667) (lf 1728667)) (lf 9445881521099734106334) (lf 86865311236126)))) (node (node (node (node (lf 1597579) (lf 10603675678) (lf 1597579) (lf 1597579)) (node (lf 134702322573461) (lf 666609714423037964) (lf 134702322573461) (lf 134702322573461)) (node (lf 827459) (lf 8707800055974254477374) (lf 827459) (lf 827459)) (lf 3293443)) (node (node (lf 9887797112474035109892) (lf 13422362670) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564861) (lf 9445471637450629873684) (lf 1564861) (lf 1564861)) (lf 136904835899593) (lf 3260741)) (node (node (lf 3825410069) (lf 136352864600136) (lf 3825410069) (lf 3825410069)) (node (lf 59928551661581) (lf 936852087592583204) (lf 59928551661581) (lf 59928551661581)) (lf 16846315699) (lf 3539327)) (node (node (lf 31338833158153) (lf 14966816824) (lf 31338833158153) (lf 31338833158153)) (node (lf 974871) (lf 8781713122063677227050) (lf 974871) (lf 974871)) (lf 2056315) (lf 1116976278525034520))) (node (node (node (lf 11074084997) (lf 112155286683688) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407855654) (lf 8781415867995595816972) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1990819) (lf 3473693)) (node (node (lf 1171593) (lf 819754095744565300) (lf 1171593) (lf 1171593)) (node (lf 125908377215173) (lf 855765297222058004) (lf 125908377215173) (lf 125908377215173)) (lf 16040943787) (lf 3490133)) (node (node (lf 86871821664394) (lf 138552693194836) (lf 86871821664394) (lf 86871821664394)) (node (lf 1695823) (lf 9445831934216913190948) (lf 1695823) (lf 1695823)) (lf 139104664576213) (lf 12080930868)) (node (node (lf 164933992267812) (lf 1099008065611399276) (lf 164933992267812) (lf 164933992267812)) (node (lf 9076798002143725928598) (lf 8781505960878864318514) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 14020102025498824900700) (lf 116558433779736))) (node (node (node (lf 11208351879) (lf 136347495383080) (lf 11208351879) (lf 11208351879)) (node (lf 66524279136281) (lf 8707718963693170966540) (lf 66524279136281) (lf 66524279136281)) (lf 16443613413) (lf 3227943)) (node (node (lf 46731190542357) (lf 139650057355316) (lf 46731190542357) (lf 46731190542357)) (node (lf 13893165191) (lf 6272640672762163413028) (lf 13893165191) (lf 13893165191)) (lf 1135037413930598604) (lf 3342697)) (node (node (lf 352291) (lf 950363984375562252) (lf 352291) (lf 352291)) (node (lf 62127843418185) (lf 1044938478783889446) (lf 62127843418185) (lf 62127843418185)) (lf 9298262528114529304756) (lf 1335408)) (node (node (lf 91277957943849737030778894) (lf 7674593206973476683784) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1007691) (lf 1044939574134423608) (lf 1007691) (lf 1007691)) (lf 9445872510601273245884) (lf 475164))) (node (node (node (lf 1006739467) (lf 136347495825448) (lf 1006739467) (lf 1006739467)) (node (lf 1564735) (lf 855787292823371790) (lf 1564735) (lf 1564735)) (lf 16040911047) (lf 3522871)) (node (node (lf 954862087250813060) (lf 9372062982216054931510) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8560262138234951729288) (lf 801730897383931940) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 70926084202605) (lf 3449251)) (node (node (lf 88858040197222780681601030) (lf 122608164306980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 102762974726248130400632900) (lf 1062942977796014122) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 70926621122665) (lf 711652306692849688)) (node (node (lf 31339638579221) (lf 1062952875280138248) (lf 31339638579221) (lf 31339638579221)) (node (lf 9224371956932425629850) (lf 1062957276816310340) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9408965512754617893054) (lf 1116979577059868702))))) (node (node (node (node (node (lf 1106053) (lf 954849988058660894) (lf 1106053) (lf 1106053)) (node (lf 31339638464533) (lf 7674728314962298044424) (lf 31339638464533) (lf 31339638464533)) (node (lf 8389369885) (lf 1153035866433650768) (lf 8389369885) (lf 8389369885)) (lf 70926889590897)) (node (node (lf 10403029131) (lf 12080021550) (lf 10403029131) (lf 10403029131)) (node (lf 69823216705583) (lf 1153024868230365198) (lf 69823216705583) (lf 69823216705583)) (lf 1908841) (lf 3359035)) (node (node (lf 10671562903) (lf 917562) (lf 10671562903) (lf 10671562903)) (node (lf 99740291179273090748661770) (lf 8707664933691781955620) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 70926084186217) (lf 3416479)) (node (node (lf 100066766635142) (lf 116009885696042) (lf 100066766635142) (lf 100066766635142)) (node (lf 134705007206549) (lf 936852087995236394) (lf 134705007206549) (lf 134705007206549)) (lf 113643749955258445950943288) (lf 83565971046424))) (node (node (node (lf 872488965) (lf 112160789856286) (lf 872488965) (lf 872488965)) (node (lf 846776247694688404) (lf 738667308461096972) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990885) (lf 9445669822222513602628) (lf 1990885) (lf 1990885)) (lf 3293449)) (node (node (lf 43433863667727) (lf 14227767342) (lf 43433863667727) (lf 43433863667727)) (node (lf 565315) (lf 765693304271880212) (lf 565315) (lf 565315)) (lf 136355080077512) (lf 3195211)) (node (node (lf 972861642219094152) (lf 13691125836) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 130306155323589) (lf 1153024869706760228) (lf 130306155323589) (lf 130306155323589)) (lf 68727597867093) (lf 1335324)) (node (node (lf 3959775243) (lf 127558315638888) (lf 3959775243) (lf 3959775243)) (node (lf 2023641) (lf 1044932977064607794) (lf 2023641) (lf 2023641)) (lf 16980599027) (lf 9150395792063801491480))) (node (node (node (lf 11074183301) (lf 819754091852234792) (lf 11074183301) (lf 11074183301)) (node (lf 855784546461073558) (lf 103363488710668) (lf 855784546461073558) (lf 855784546461073558)) (lf 7047258181) (lf 3473695)) (node (node (lf 1712269) (lf 1116991671687921716) (lf 1712269) (lf 1712269)) (node (lf 7822338331541218279556) (lf 855787293226024980) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 68727060930637) (lf 3391835)) (node (node (lf 86441664369572064459407374) (lf 138555109113976) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100949364644899552838074382) (lf 8781415882289246978086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 136905641205973) (lf 1335354)) (node (node (lf 61026049810471) (lf 6272559592575707807752) (lf 61026049810471) (lf 61026049810471)) (node (lf 8120901705) (lf 9003074055346641010738) (lf 8120901705) (lf 8120901705)) (lf 141304224719085) (lf 139648178307096))) (node (node (node (lf 9740205143286557491204) (lf 13690830888) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11511025036863824265240) (lf 6051198666989325418510) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 15369543845) (lf 3391789)) (node (node (lf 99516071190675) (lf 1144014369366425654) (lf 99516071190675) (lf 99516071190675)) (node (lf 57729259970569) (lf 9445480653445977653284) (lf 57729259970569) (lf 57729259970569)) (lf 62129856700463) (lf 3342703)) (node (node (lf 1466531) (lf 116011094360078) (lf 1466531) (lf 1466531)) (node (lf 14027448525) (lf 8560226090190170095654) (lf 14027448525) (lf 14027448525)) (lf 8523800631) (lf 16912769148)) (node (node (lf 92487031319406406334308386) (lf 846770197561163784) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1810635) (lf 1062977062656868408) (lf 1810635) (lf 1810635)) (lf 115457138711701987074490430) (lf 1117009263874179100)))) (node (node (node (node (lf 1597573) (lf 98966650126366) (lf 1597573) (lf 1597573)) (node (lf 11363716797751741530132) (lf 9002947931467330224136) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 778319) (lf 1153049060573184104) (lf 778319) (lf 778319)) (lf 17249050873)) (node (node (lf 11476787339) (lf 954863182198259758) (lf 11476787339) (lf 11476787339)) (node (lf 69823216672799) (lf 6567779561946705330196) (lf 69823216672799) (lf 69823216672799)) (lf 66527500509225) (lf 3506491)) (node (node (lf 10671546503) (lf 112163608428616) (lf 10671546503) (lf 10671546503)) (node (lf 15772278987) (lf 855774093315080228) (lf 15772278987) (lf 15772278987)) (lf 111225898279995991999184976) (lf 3539325)) (node (node (lf 1035927981061849222) (lf 950367284923760682) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 9003002018649834406036) (lf 1098981674580869162) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303956283625) (lf 954846689523728408))) (node (node (node (lf 2483134469) (lf 136350046027806) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675319459988) (lf 9002749775282748817420) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1990887) (lf 9445831973799331790956) (lf 1990887) (lf 1990887)) (lf 3162383)) (node (node (lf 13892706443) (lf 16912449582) (lf 13892706443) (lf 13892706443)) (node (lf 1663171) (lf 801722101290909716) (lf 1663171) (lf 1663171)) (lf 7181262891) (lf 3359055)) (node (node (lf 118757524668552) (lf 1117004865827897420) (lf 118757524668552) (lf 118757524668552)) (node (lf 130306960629901) (lf 8781505953182282924068) (lf 130306960629901) (lf 130306960629901)) (lf 68727329169461) (lf 1335336)) (node (node (lf 128654337392778) (lf 140751649865856) (lf 128654337392778) (lf 128654337392778)) (node (lf 1728663) (lf 855787295239290930) (lf 1728663) (lf 1728663)) (lf 2072701) (lf 9150404799263056248856))) (node (node (node (lf 1105927) (lf 1116991671687872552) (lf 1105927) (lf 1105927)) (node (lf 1107989974220062870) (lf 882808890453426188) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7852564549) (lf 3178789)) (node (node (lf 10134659219) (lf 112162266251316) (lf 10134659219) (lf 10134659219)) (node (lf 5302198343) (lf 1098981673104474132) (lf 5302198343) (lf 5302198343)) (lf 110016824881924623630630988) (lf 3195235)) (node (node (lf 999903581552427150) (lf 1004380791356112904) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8781650092566125297806) (lf 103365233541158) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 139104664461493) (lf 13691805772)) (node (node (lf 34637770711055) (lf 6272631650169745866760) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564368537) (lf 107764756545592) (lf 14564368537) (lf 14564368537)) (lf 139104664395965) (lf 98959536488476))) (node (node (node (lf 9740205152083657170948) (lf 1144027563506122792) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11584834533905444192282) (lf 846766899428884494) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 7047274535) (lf 3162419)) (node (node (lf 117108257235077) (lf 113261912113206) (lf 117108257235077) (lf 117108257235077)) (node (lf 128106595147913) (lf 7010528450110397169700) (lf 128106595147913) (lf 128106595147913)) (lf 1144045712696983758) (lf 3178869)) (node (node (lf 98967120789636) (lf 950349691261059092) (lf 98967120789636) (lf 98967120789636)) (node (lf 696403) (lf 8560090984400371990570) (lf 696403) (lf 696403)) (lf 16712130743) (lf 138551552344176)) (node (node (lf 819754100241744018) (lf 936823494652919816) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2056415) (lf 1153055653616320568) (lf 2056415) (lf 2056415)) (lf 141304358985919) (lf 17046683676)))) (node (node (node (node (lf 1597575) (lf 100066161770526) (lf 1597575) (lf 1597575)) (node (lf 134702859460787) (lf 846754804666581004) (lf 134702859460787) (lf 134702859460787)) (node (lf 2089183) (lf 1153052359108067438) (lf 2089183) (lf 2089183)) (lf 3195139)) (node (node (lf 7453250302387237781643) (lf 475182) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17114325151) (lf 7674584206371291693076) (lf 17114325151) (lf 17114325151)) (lf 108807751488355205487591464) (lf 3178821)) (node (node (lf 1253401) (lf 927851481917931592) (lf 1253401) (lf 1253401)) (node (lf 59928820162629) (lf 1098968476816965668) (lf 59928820162629) (lf 59928820162629)) (lf 7852679219) (lf 3441023)) (node (node (lf 31338833174537) (lf 1071972721200316458) (lf 31338833174537) (lf 31338833174537)) (node (lf 974937) (lf 9445588743135569625130) (lf 974937) (lf 974937)) (lf 1121531563521933528) (lf 819738698689396760))) (node (node (node (lf 4630814725) (lf 98959536537640) (lf 4630814725) (lf 4630814725)) (node (lf 34638441930791) (lf 765688906225369100) (lf 34638441930791) (lf 34638441930791)) (lf 1925315) (lf 3178773)) (node (node (lf 927828394254614662) (lf 139646433361966) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 97926681115943859833552900) (lf 9002812830075578630164) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15906726059) (lf 3375445)) (node (node (lf 3959676955) (lf 139651802185806) (lf 3959676955) (lf 3959676955)) (node (lf 8707854109071898132620) (lf 8781713118765142343716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 139104933028083) (lf 1335342)) (node (node (lf 7315218469) (lf 1062965523690389572) (lf 7315218469) (lf 7315218469)) (node (lf 2023623) (lf 1153024870646284338) (lf 2023623) (lf 2023623)) (lf 14020102025499227619420) (lf 112160387203096))) (node (node (node (lf 4764852231) (lf 1144014369366392872) (lf 4764852231) (lf 4764852231)) (node (lf 66524279136309) (lf 1071960074803331084) (lf 66524279136309) (lf 66524279136309)) (lf 16443580645) (lf 3309861)) (node (node (lf 1220629) (lf 12080513076) (lf 1220629) (lf 1220629)) (node (lf 15503794375) (lf 9003074038853966594068) (lf 15503794375) (lf 15503794375)) (lf 138554371817700) (lf 3211625)) (node (node (lf 19327598616) (lf 950352989259120652) (lf 19327598616) (lf 19327598616)) (node (lf 44535523156041) (lf 855787294433984550) (lf 44535523156041) (lf 44535523156041)) (lf 9298276040563618513076) (lf 14228414548)) (node (node (lf 11142112669538808283150) (lf 7674584199774221926408) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1117012018828214424) (lf 130854501072952) (lf 1117012018828214424) (lf 1117012018828214424)) (lf 9445872513900345000124) (lf 376860))) (node (node (node (lf 110511187370117) (lf 16643981352) (lf 110511187370117) (lf 110511187370117)) (node (lf 11585104749883086422042) (lf 846770197963816974) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 15638257863) (lf 3359031)) (node (node (lf 954846693886673028) (lf 136351656640566) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 128107132035209) (lf 8781415881189735350308) (lf 128107132035209) (lf 128107132035209)) (lf 139654017630414) (lf 3375481)) (node (node (lf 1026919682161262724) (lf 950357388916310052) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728659) (lf 9445534699940041080874) (lf 1728659) (lf 1728659)) (lf 17114783927) (lf 83566776254488)) (node (node (lf 1089971177395601554) (lf 882808890184990728) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 2056395) (lf 1098982775300456510) (lf 2056395) (lf 2056395)) (lf 9445881521099733975230) (lf 900806791724859422)))) (node (node (node (node (lf 1335443) (lf 1144001175226892318) (lf 1335443) (lf 1335443)) (node (lf 103915996881045) (lf 846758103201513484) (lf 103915996881045) (lf 103915996881045)) (node (lf 942183) (lf 9445777905315035807806) (lf 942183) (lf 942183)) (lf 3318163)) (node (node (lf 13758472331) (lf 13690830894) (lf 13758472331) (lf 13758472331)) (node (lf 17248542909) (lf 747678905762365460) (lf 17248542909) (lf 17248542909)) (lf 1117020816129425608) (lf 3293509)) (node (node (lf 31337759285257) (lf 139651399532616) (lf 31337759285257) (lf 31337759285257)) (node (lf 100344827939109294114947084) (lf 1044938478649671716) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 9224480056519836713138) (lf 878288798956634136)) (node (node (lf 57728185999397) (lf 122608298721342) (lf 57728185999397) (lf 57728185999397)) (node (lf 103367511432038938879508502) (lf 9445795908718429044778) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 8523849851) (lf 6715425574329711493144))) (node (node (node (lf 13221568645) (lf 113254932529192) (lf 13221568645) (lf 13221568645)) (node (lf 93696104730989123407855638) (lf 9445498654650347634700) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1597603) (lf 3490077)) (node (node (lf 14026924169) (lf 9150404814656219037748) (lf 14026924169) (lf 14026924169)) (node (lf 117111478853765) (lf 936830091722686484) (lf 117111478853765) (lf 117111478853765)) (lf 16846250155) (lf 3539285)) (node (node (lf 1946329101) (lf 139652204838996) (lf 1946329101) (lf 1946329101)) (node (lf 61028331806735) (lf 765703199876530214) (lf 61028331806735) (lf 61028331806735)) (lf 139104664576181) (lf 13087703092)) (node (node (lf 164933992267788) (lf 846753704886501384) (lf 164933992267788) (lf 164933992267788)) (node (lf 1777753) (lf 9445588747533616136242) (lf 1777753) (lf 1777753)) (lf 141304224768237) (lf 9150539907251877609496))) (node (node (node (lf 11208417415) (lf 139646432919592) (lf 11208417415) (lf 11208417415)) (node (lf 31339638497305) (lf 9445615748240659480588) (lf 31339638497305) (lf 31339638497305)) (lf 15906676933) (lf 3260711)) (node (node (lf 46732801155093) (lf 1116991671688364084) (lf 46732801155093) (lf 46732801155093)) (node (lf 8486430125394151096454) (lf 747687701855387684) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 138554371768524) (lf 3195245)) (node (node (lf 417827) (lf 1004407179904008204) (lf 417827) (lf 417827)) (node (lf 1513271052884099148) (lf 1062952877293404198) (lf 1513271052884099148) (lf 1513271052884099148)) (lf 9298276040562678857908) (lf 917571)) (node (node (lf 1466419) (lf 8560036922513145774088) (lf 1466419) (lf 1466419)) (node (lf 1007643) (lf 1062953972912341048) (lf 1007643) (lf 1007643)) (lf 2089087) (lf 13422362652))) (node (node (node (lf 2885787659) (lf 139646433361960) (lf 2885787659) (lf 2885787659)) (node (lf 34638576148527) (lf 882808890587643918) (lf 34638576148527) (lf 34638576148527)) (lf 16040911015) (lf 3178809)) (node (node (lf 1237015) (lf 13422362682) (lf 1237015) (lf 1237015)) (node (lf 8560262142083443769480) (lf 846774597486788644) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856946257) (lf 3187075)) (node (node (lf 88859811120685952419553314) (lf 1004407181514620964) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 102762089264516544363790356) (lf 1071950177184972842) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 70926621122617) (lf 711652307095502872)) (node (node (lf 64325255864371) (lf 1071960074534895624) (lf 64325255864371) (lf 64325255864371)) (node (lf 8389369941) (lf 1153029269363884100) (lf 8389369941) (lf 8389369941)) (lf 2105473) (lf 1144001175226744862))))))
set_option maxRecDepth 524288 in
private def p23204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf5463746bb8dfa1aea639c70518e31c1c38a4c6f820e04a2636c4730be931ae0858128988b0dc42a38c45088131a629b85410881192636686488c771c1c31d4c67821615dc1254c4d8b3e16da619c56b1423152c507c3cd0b29282e09d814a9407102415c838c8cb301a432c86ff0c4127be2418481077927a625e84f093bb15dc2fb49cb887210b402d818a938b010405149c187720be232ac4550941186e22b84a0831b27e414e818c848b085c2c941d187a20ef20c6c1d113f227bc07289d7032227740cf8a0908f206346338a0b0cfe115425183d10c36085c1518594831b059c28d8245189a063230dc167054609ec2e685950a3609140f841d18caa272c50189c113d2059c50781d10396271430d89dc941f1e1c41b89f9042a30ca4e2c1d1039227124e0c16701ca275c0d581ad011212dc4e081bb141519564fc8a0313de03944eb8c67141619544ee8a0f033e282422a84790946059c09286b901a6085408581ee941f27bc1518a111396059c09280d3042a317c0f78a0f021630f42bf884e8cff115423c84a08cab045c4e589ef02ce03944eb8191046e074413381590cfe1a0c37f86e50cb219540bf817d083600040b64c6782ce03944eb81b7037627a44e080890355272e4f780e51396275a121c167048611e40c44c5f82ce317a632c4630aad07de0b381f698c711e430f49cb83f2081c10489cb141e14646234c6188e613c262fc0d3043a313a4e2c9c50c3e277262ec08f035d1a7e02480fa856f0a9c18e82b6865f1b2c34f4325864a0cbc1fe42d785ae0bfa62dc19513b9315e04481b285b30b6401142b5854e0dec15a4c4d802607da623c0d303eb059c0fa4c4188ae128a506c049071203ea2cdc049188d164e2c983a70b35281e25884d68c571c0431549eb881a175a309c6130009079e0ad823503cd185e30b8004929b118426b42cd85560cb416646f3854e113c1bd82b682ef0584023821f02ed19be37f866e8bbb0fdc19b45d58baa0fa42ee46ef85560b3232ec0610779194e23984a28c9b11cc2504533854e0adc29986378d3a1b94379416f82c2010c0b7461f80ba062a30dc47f141918560b08c4089bf058426f45318dfe1962233c1610096119c0ba433b8c361972180c6e50c9909a625984b507f906162208023030a110401185790226093a0f2c16108ca14640bb800b03e503960b089ef0676272c07281f91899039619d89cb13de058413484c1140e194c4a680e5140607940b980070316061c23c8231048628244f58447019a27e41108a0f06f6160428b86ef03d10396134894d0ca6187c07241e58676272c2328a0f04d2130422d82fb060227bc50485810886108c37889e9129a194c5038035054e05840c4818b009e01744e2808103ca1854501824313d6033428b80050a6218dc30941e584620cec4e58465141e09a4260845b05f60c044f78a090b02110c4a6865301ca280c12181e48de30584378494d82c205744f486f18de205cc21281ac8de3001c004818b085a06ba30fc65302c218544f481ad0356109430f461584da1852329c16102e2194c0b741e593d6145c0f286ef8a6219bc31bc6ff0ddd03964f780e50466185662d89ea81cb0cec2608a070de2316c4e58a0f06f600d44f580cd03ca19bc30a863701c91bc60b086f084d305841348a0f0de311944fc822102e1079606681e483a3070c0e889e88d0b058430f41d183a2073c4a6468188ca18e60b0804302e5187e00481728c3312dc0d6426993ba315c4f58269046227e40b0821309bd0c061bc837b140e0aac0258467059509a64ee833b139627bc2608a07054e113c01a837b18ba28242c0846f0332186429a85af04d2196430a86970daa0adc2498315098e136c505426993de06640ad8301000609a2072cc3301c909a64e589ef04d230cc34280e50c3e18e230cc1990de21864340826898bb315c4f5816108b605c462dc21313f1316625b84d898af056c19d89cb13de033428b823503d219bc30a86970dde130450382a7089e00d41bd8531056a15ec2c082e1094a282262ac04718a705840b7433b808e05840b7821f13f10cd619d83e706693146316869b8dea1a6a329c043138200240b0842508c2282c0d781b913d113060b0804b08ce05ca0d8c6f50ca5025626080950361313e28c81f4989b07f410589eb141e3106232851903ea002c0bb46d18c361b44210494d938a283404784f689bf07bc0f8800b084e05da26dc4db084a137a490c5c509ad20d60ae8055038a0602321c7130c8520961fc83328ffb15f43fe482380a611bc0c047fd8a0e16c44a647fb8a1a0ba4490409187460e84046809107f91fde04781b3896e06ca253c4a70fee20942458822894f129c3fe84890ff5129e246848f10691296253842309490bce20a8c4085db0bcc17683bc92bb25744af83bc989712fc0d74c498276008a180c46f03050bee18083a505f5311e155838908c60b32622c4bb09720ff235cc3d30259126638386b8892f126420d84969887105416a830906ca0d32620c2d506a130fe28e81f489ef12f40d944f589ee10b427a4c3d87aa04b2097c13504e5049609783a9024912b623584ad09d930ee22b849e987313442698440986f078411f420f83c2083a61ac3c904ba162227fc50309fe3022619c9cb023a27ba043c08701160ff2618c0d303e5) (q (ReplayFast.packedGroup 6 0x32b61a28cbf0bc9311606881489417167c2f1492188c60b222afc309069515662af84270ab1001600284209047168c2f147138aee17da383c45905911c062038c8a8dff16942fa46fd860a0d0237dc30906991bd6272828d0bcd1bb62cf8c848dd300ec01f838c8dcf0b0464846e5808e0e42287c40f0a1d1b8629c8c448dbf0f3c68e42bd86e20af2289c6050a251b760888a0a8da704446564533889e14ca366c5670dd118660b186188897059430c42b788960ada34ac4b3124107a60cd8822835b058c0d6417d82b605f20afc15f03d106060ad818082ff056c0bf42b3854e0aca1c0c36f07010df61b7837c87070dbc1c145e38822178a0a3c413028d179620885e48bc310442f045e9882217a21a3c40f068d0d1620783448683103c1a04343881e0d0a0b6c15902d91a4634a86908ceb1a5433a43e18d9a0f8231fc6cd0c7d1a9636686a48c4b1bd431246c58e021b12183c701060d185e38086168d331c0434c46518e021942367c7010dbd19a63768668873f1bf41cf46cb8dfa1bea338c6fd0ce11a9e38386a68ccf1c1c33346c38e261b0a343c7130d0d1a4e34986e68d931a4c36e46b58d261ad2350c6930d4118ce36586328c4f1b2c31346838dca1a0a309c6ff0c251b1e37f86e08c5f1bfc31744218da61082362c6cf08410f8636483e08d871b141f046a78d8e0f821cfc6c3073d0c1e35383068d531aa41834d2d88de060e0ad81829a57275c21a81ab003207d264cc3cb08123262681c1070295179e20885e6986b159461a4c6d882e31b2647c3d51a0531760b38c8e8de700d43794c4f82ca317230fc1630c3d1fde0b287f68c2b059c627421b843618520f2c21b03c9312e0b28c4a987f059c61f44f782ca13da0bac16102e90b2e15582ca8a3f0dd428f417182c205c20b9c16102e5063e0b1818e835705940d5418b82c6062a0c4c1630311061e0b1818687270dc41c9438d86e20e321c8c37107210c4e1578312858f0aac16342c985560b221a6c41506990b7e15682de93af05940d641af82ca06ba1a7c415069d0d2e20a834a86a310541a84353882a0d4a2fec4170bf917d620b85f48bf3105c2fc40e581ca275a0f9c16703e507be0b381ee83e3059c0f84c3182ce30c261ec10b1879053e20c814e829310640a4414b8832052a2fbc4170bed17ee20b85fa99d316946744cdb852a336a62bc16518ad318e0b18c62812b059404a4d29890e164a0a8c41902a1349e1848336829b10640a64d2586d60be2691c42f094131b62ba8c6c9a430eec0944d1f841608345864d1d825204b40748ccc98f7106463d4c758a5e31d268dc079020e1ae2356c6cd0d5931d61b7840718e9346635e870c98eb16dc0718c74816302b4058802299a70f242038cd29a2f0bec17c845708ee128268ac3b905fd344e2b186010b3e101c29487050b6d344637c85849a1f03c466c4caf82c232ba686c5a90b4e1102685c367066134261f583fb0bb51a8e37e86a28c831a543204d078ade34162a2859498e3168c20882830ace178a344cc710d11340e2b785989973168c1418cb8992715142c9450f8a1e0d042628c92993f106416a8369193d340612d8cff8aca162a65bc3cf196d277620c829913b90e2e050802286ff0dbc1bf42bd8716326415e84d885d70b3c1754cab879a32aa67ec161045133ee2cc8477077933e63048cf58ad6165230ec22919ea08aa002c0050d96187265bc551196d0e3e1b8840b071d33de0d189d899eb011c0b94cf38772049a35ec6cd0d791abe38986ae99e315142eb45138822158c28941b382ca06ca374c28d0481144e27285130bce1c443744cab86e232aa677c36f0786038c2958401070132661b88c9894070dc450146eb8dda1baa676c3a907761652675c40d0ba533a620b86090ad617da655c5431955339e5af831b146532de1b8840b196d33960838419029204b409480ad01ce3332120c17b0481338e38c866d8dda19b2670c371196d1c162c4824984921c12667cccf0b11334e1b780dd19a503ae07980eb0045337e18483fc84931c1c37c4247848e0eec1244cdd8b4214a42db439b8736161266dc577197933660858cd7879e04a265ec4170c1632f266ac36f19a7149c1c04c7f87d60f8c63f4cd180f21ae2667c4990df1333603a80710045332e0968129007632b2664c23f198f09cc662c67919871c1c3444c798b3e31e233bc7130ced1bde38886f68d831c4c360839e998315c42ba8440871f0f3c1c74cbf8e321ac637686b0997b16942fb4c378aca095c61b4cbb8a4e16da65cc1e1025d32de078838e990b10441488c84996b11e42514cb3810e008a1cdc39b05d532c62b78594995f116c0b84cad88320a4c5058059029d282e20c82931902282c09c80229957102c1c74ca980f2128a33dc6fd0cf5329e2b685690881329620b82970bee0fec0a54ca38b5a16ac2204ca1808203d400c80a2993f02d41a64c9d86e210241c74c9b86e20e3a64cc2b90715325e1b383090665325622a84d699270c0c19c4c9186e20e2a647c0d303dd32362398455094514ee29d85490881322e2d085b69913183414b82a4990f0f540944c8589ca1792641c255047d320620c829318ff04440a54c7d87aa31aa63dc13b015a052233ec6950cf91c46389871098f310442b3828f0bc531de383870498eb1c2435d838098df) (ReplayFast.packedGroup 6 0x5c4232885d1b422e0254fcb0f02e22c3c2b8846510ba36845f14a7991c629160d28890946b05ac1308b1890bb102c1d381611ba605d4212842910b9231e463855b197a09e42ba860b0b4a17e466d81890ef628d411c82330f522cfa51ac60b0b4a17e43bd8cdb197a15d40c488c70ab609e451a823516f609e43d44a358ef62d0c3d4c7a9110d23960bd8b54918f32f42ad81e10fba1ecc12b82790aea336c42c816b10b2062444b817b15be15c462987b1008e036c54f485d88161694660854d1bca174a3d9ccdb19d209e42ad87af91b224240f088f68ab7182c2d285f90ab61dee25e89d68cf304dc6d382810cf1156e13c8cdb0c1623942ad877b19791e763d7879d036e06d4522479d960e06e4512477b9b960eec1d38ce9118e1ecc629817108ce15c4023846507221e743bd8aae8f67231c3d9812d0f3a2ea46f38b688f67030c42e87af96e22ba40dd8a348f3b1e743d0c25511ed1e763ce87af11fa1eca30dc01901f515c61dd83a718a600f402381268ab7156c4728cbd074e336c13c860b1b9615d41dd8ce9025a04a45b7803b18a637a42b88bc90b0615fc5e0861b178d15c601d8c530ae206dc5858583160915c603c84a48ab7239466d82790c16372c65e85750ae233a453c8b6f0f422ea42ad8afd174e116c6f34afd836e119457e47a199b6182c2d285f904f2372c3d087968ab7156c2508ba696df2ddc5b485830afe2dbc30d8b7494f3182c13c8ce919b623946e58cbd0aea16942fc840b0ba615345e287a116ee2da42c184a116dd1e863d08a7917452f1613c85a511ca182c20585d30a9a05c466d8dcb178a358c6f4cba91bcf06dc57e4d6384f2336c3cb4bc58f2e2da253cc1c303922d246b18a788f53069446147a18f42098c12e81a511711e863d08257034a1ea23d0c1a50f411e5e3cb825d04ae1e523cbc79704c62202472ccdb04f2182c6e58ce90b9a23945bb8b75178a15fc5b44bc59b962dd45b488c70412082c5748aa5161311840bb48c7917e231c47e888a91cb17343058cbd19b609e46e5857519d2378c32a8ba710bb2c2446388e510ba05ac1298afc97872424584c1a511592ade5e18ab71612082c5474ab78412081c55b4bc397562abc1068afc974f2e9c5d68bcb0b022f125d3cde7178615fc5d34de78b0615f45d54de5874e371c648845f003e00846604de388c205c26f0c04101f5377e006800f198119e633c8cc304dd3776202809b0281358e23f8d629bb701240114dd98bf217ec2ba8ca29047158c4114dd7852e02c26eac047072523061f588c10721374e023804b07193746218843709e5373e21284f291a3132426588d09b9b11742ab4dc79922371c64d4dcb83e2147428d85f69b93326c64880d31b8f012407a4dc58622008a501c3cb140531260208045071902c608680b1021f04340a7814d021e31226e1c3f7066137061d483b905f902ce16e80b3069936fe21a855a821b04e4086814a9b7b04dc2d08db28b13162412485bc9b77054c3e14db999de038c3394db78c4e1b6a6daccb90d1231c21a1c30506851f9e3e386050f811efe0718ace8ef71efc3f380df0ef51efe06d80e30f7d36ce0f08281198e369a6d8c3a7075232926a8c3eb07d20a5c6a88daf852e17da6d6c5a1098e16e26d3c1031b4d36ae21a84d89b53029c1a2c345028d369e1408c369b4b0f843864b9784fe06945cb4da3899a16e2339c673041d23f613f81a516d91b4629486d0918b14a429388d49133011c449c46502e9204e402880390060a4414388129007200c144888c900b207c141828f1009144e24485129017202c47288fd050e224a405c81f11320a04405481f851609fc146881e911322240d288c49b4323c429588ba9b3f18144834d9d87860f243de4d9b88ee11d41de4d9388ae364a6cccc19176e080c5934d9788c205d26cac8d70c0a2372662c5630aca23ea38ec009035d19f633e871c8ce71af433948c18752052a382c8bf0a4e2302368c70519b908fe08081e10506159c65c8cc5047d03f62cf82890e0231cc2f140f981fa002c07c45e789ca179a354c6d10d51364e22a85d49b23167c63a43459a8a0d126c7c5a3050e178a61ac6cb1869363604481ae9b170abc1fe4d898a5e322a6c3c56f0c1a35fc14a85990bee17ec2a48473194536162cc85ad0b5611cc22b84409a830a1c6a04d83994617d26c0c04302e935fe3068cf485bf0b7c1de4d7d8b421b0a6bdc10318f2159c1cf87169af310bc2ab4d7784e61c3e348870e9aeb0b541a54d73821604b26b8cc7b0dbd35be61c8d0d0ba50f761ee831e9adb01e40924d6b87f20cda6b4c4630595359e05980229acb0b2c22f83369ac701740c74d618c1216946afc56b0be93576031812499e70e946794d5b8ace282a1cdc6a30d960e6a6acc3bb0259355e083812c86ff0ac41bf4d55896213626a9c2990295333e6678380997f011416445b39a3216ca1a0c341197e17826a8c3bb0295353e1ff80df0a5e0e026a6c3f70671352e2bb82990bf93526303859f1a7f158c69f4d47802603d26a2c6b10c8d350e68683fc9a8313942f24d3f89c6178269ec57303d6147a689c3c904c6344a69dc59f0ac6178269cc01901e933fe12e8cfe9a6f0b541a64d35861a0cca1cdc52709120e6a699c45d09ad34c61dc834c9a5f053c0a683bb07f617f268ec11b13e5))) (q (ReplayFast.packedGroup 6 0x10a4250824713e1387657e8ddf9bbe2e1a40fc2ab001e00846f8860f12aa0f5440f83bb1622166407d8125086210a4654481f92aa183c0a18e1d054a0f541558df1001e10ec010812901f6207c683829a9c3b0f5430782ab1be2003c010801d027a387413c80fb025138761578373076a0eec2ca85c30b9e0ff2700c1530e5537f620b8373055a268e2bb89a29bd70aac156807907a60be26c2c3d51a0d2ef61e6838c97770f541b982ad0ade268e08583bc92d30444127481f84f215141558df1001e008466d881f03ee03dc115481f8a8a0f5467c46958882239c3b286950e7e25a44d1829d103d268e47387650bfe008415289a70eda180c4d18768934f0a540fb49a3804215142c981f71a0e0f4425149698882239c3b286950e7e207c14e84410e92239c3b2801d0e7206bc0d289690a8a18724b4c76909ae13245c5481f8e9217fc0078021003a005c15282790ed2135c715860309921db42b585f707f61ce40d289a717291a5622088e70eca17fc0078021003a005c0fc81750e9207d44b4829d0d2a268c40f874503c238ac6f5481f855e0ab4123856f049617ec1d4876d0b32138c631881e8d2b0a7400781f902ea1ce42788ce90ad61da42fb83fb0d2a269c2648bbb17be07ec59649a7850a09fc3958c810e89268e3a4899f0e7209fc14387450eda15bc2fd499f97c22cbc0fd8bbc92d307e401081f5001e05d44ad89690e8a0a5439c84f10eda13945d98bd703f62c8a4b4c749001e008400e801703c238ac5b581a50e71256e2ff82a492ab1c940a9872891cf0abc15686050c0e1db43b4855b052e1cac39c895b11ce2554273875506a603041a5495b8c0a1db43038769002e336c0c7857b055e0ab42708dd112aa02941a68369093e27c24aac6050eda181c3b4855b0e920a5c395813719b61d14081873904fa051c323866d034a076a473c2af055a0294053881f86a61d52188c0af06220d322d9c3ff0b660e02138c389059509be13883df04dd16f623984b9088116d62fd8d850bed0b362da83d90b790116022845f0599204e302882c901b06d44ad43e387c609f41f78e1d101a3804409805b031611e44ce89a7033e25f2409c97d12aa06744ce480d87c609f470083ef1c3a38d440981730846062c02d880c902700f4406c9a712aa068c4ce43ef882e1064409880d1c66207c14288e687c70f8c4cf82a1076a0e8c4b4899d136202f40608dfd12aa04b44d189ad024214143e043e39c620f8c6fe89ad039a262a1f1c3e30542267a1f1c9b107de105c1f18e370bae151471cc8b1115a18144554e37915e105c44d88b09c6b11e422d8173000e062a719c4170832203440f88131031389e0d589d70012389a047c08f035538c67188009035538c62258e25135605cc717c42513ad26ae4d5895a9c5b006421a81ae8987130c22041e982b607a2715c165035e10dc0114e2988b605ca582c0431609389e21281729c4b02240d5497f88b618e24b6c97f12bb0ec41d983b5074625b44ae4e2388f20622710c45b1c3f00f40b949ab92fa06ec4d549b3885a13624b6c1bb1365259641881530f89258623f8188929f25944b0819f033a25b4709894e9c3b0ecc1da824e9c3701740c348b7913622da70cc4e31145226e30188aa901b105c20c8813101a226c44a44ad867e12b270bc05b0315385602d81869c27016c708c479031521be20a8417107e211420a8417107e139c437483f89ca138c41f486d882a105c43f884309d221b2707c05100c9380620b8e011c1e0a44142885e9c1f105c20c87ff050e1fd2706c0531bf5382e02d8e0988fe062a703c0530305381623584949c0701540e98dfa91370a0444d4e01882e10646ffc83b108a0a243f84dfd882a105c27a4dfb88e20602409c4170832204a6fcc08f09ed1b2636486629bef1f4c6fac1530f211f363f887cd1657054c3c34771823a1dc2502c47f0c3d27561ea8598873b081c592423d847a067c0ce8a04847b2cac0d189d4847708f41ce823a98a300c41598c5101393416030805d06992e96258847f069213ca11fc255047d2c463078d04960713a42f24ab38ac618142f04a97952e2afc588820117492a5e54b8ab3040e2c0a54bc1fb03fa2a5a583cdf5040e07f45834df5962a08045d44df386b20d6c4874df1879a102c2a18c909a8710346a14def85ea116401f82ca811b034404680229a83168c6a04ded82220a4c0a742c9807e116417a82c89b77122c24488628f4f1e9c12982550f251e9e3d38259109d2d464178dbb0fd527c63b087650e8a1ccc39c848b04b605ec5a849df93e206440ce89de93e327c40c98b509bd71d143a488fd0e71212642684891091363625e8d8c9bd3103426985d89bcf0d342794de595fe2dac0da8a409bbf2c740da8a509b4f08bc6d0c0d303ed358e0a284a68ae3358c2b88a39036e28a22b8c1b90ae1358e52a8b21036a2e2a660c0bb018e0d3265ec009003203da5e2c007002603da5e0c01d001e028a526cbf3170606e45264b718eca12243a54b6f88c2377c0b94b0588c205ca57ec7610e960d6c3aa48bd948e160c52d4847917e211c24588bc953f296c463c1b51721217623281708f67364c250455b8c16156c152457183762bb22adc279118e336c45d88c70f66156c65e82790c1616942fc8cdb0ef621540b5826111c62a7c1368aeb0ae2) (q (ReplayFast.packedGroup 6 0x49a771c51903e13b8609b81030502051a76fc0511dbb009c0344edb888a11bc174850909293b6622381e91daf0acc34c865a99c30f3c67042bf87960afa592cbb5164a07ec5ec4ed59c260a6a769c293054913de23f84f71da300440c54ecf87aa1652766c55d177a155a765ca91040a2c5a16fc9ef05bd12fe25f89d695b72b6c5f782071679034606880f48483159412d82409d93041c0a74ec785ce0aca709c3d5021630f463e856f191e32c462f8e1304993396672813918f5163670b812c80ef042c35c80770da5044e089824a893b042c2b7858c8937127424d8ca28dcf151c1e686e686870d641a148e78852239a1cdc3c1073535ee2088d7a91cf10c44734e9b9d360cca762c3cd0c1e150c6584ec38a5e3122760c49b0b313afe2cf85b883e70ddc1ba81f29d7b09643664ebb879a3272210c5250a5a108275cc4e103b136fe1b48dbe9d6f0c3404b4d8b86e6362a518cafb167606e45184eb586120d3a759c37706ea07da758c5a11d5f13242dc4cdf882a337a756c2c3071935d634c86d68b0b149c2c2464786120d946ba41db83b619b43234b678aee0a542fd4b3382d62cd2504ca091666064c5b34e779cee1c521bfc49906fd27064e08cd099670ebc0848cb29d570b6c1de4ea9891e09842c54ea780920be2680c48b1a013a96006801f01e93a8e16183929cef330c13a4d598cda076a61dcc6d1cee30ec2e94271809209c264dc3a71ab1198e349866292430e344908c9a9d4330e42ed4e9f87a603bc15f425182ce058c128478d8f0e029c3c64e9d82163342120c10305160902747c35b059e029c7474e9b88be135a37dc3670df53a6612b826110a93a5e21684d69d2b040c0a34e938e2e1b2c2c24c138992304a748c43909ad3a3e14284e706893a360b58b0c9d1718441524e8980ea0492743c02b02d935966b283328aa703b409242c18aa60b041c943e187c21a3a742c30906ce0cda741c3b90259312626482cc857f0afc3748c491ba6013266ac3ff19a924466de87da90c32184488848f10d12186245848910c131961c68c6519350e5e1308396918b3a0c46288da8b1315942c44e8383f22314295893c8a9f153c29f844099c7338c0ed4e81867618b21cbc48b072d2fee5fd831d14a139fe244876e9cfb108c27942d9855a0b6273dc62b0c4539e61cc86a69cef115424f4da38806368a32cc1e900a61962720c22f08ba3902726c5a108063932179c36905e535161ac80a706851bf61ac80a7028e35141a146c3860a1abc36183990df935e62118d78991735dc6454e75885210ec2ab4e73885210c424f4b7188620ab421b82af16e139c64258e6f84b622ea667c3c3199d39b66de88f08ae7093c123857303e91ece63687b29cd7109421684a09cd3011c0ba4e6785ee1292731c0471b2d369e6d382289847061c0c4805f13dd2a2605d8c23028a2a226d5c4271b550a3e1478289050223ea147c90d051e238a68ec9cd1a3939463058e5090a7398c132825d10a5399624588488e0f0bc43834cd587863352731c78f04b61eaa730c3a70752092a72fc425086a155a389c2950e252f9e21284350aa927ce5f38b15034227ca4e6c11d02422732729ce530f4609843c84e5d83f62ad272dc5770bf539661d183fc9a3b34745604d7d882635f272bc3c3078e24626b3cdbd10b102be0578d669cab39541448291112d395648682851161394e1318265109530d661a87089ca316942ec4c798e061c4463c4e4f82d62c9a726cda3034a39326d1c5a11b45393638782749c970a244114e49852e02d40a64dbf85aa0c42615c4650aad21361328263109930962128dbe95ab069413a42bd8bb60f2c15e41278dd2049a124c249072d0d0e273834287bb30ac56a837b18490f661ec83dc9c8f2fcc5c5826d1761391615683730779390e20b8371081616940434e338caa11544d94d2187420ebc0944bf1874e3482377cde302e211942e9458d82ce058c1264587958e2fc41bd8bf680df0bfc17c84590ddd01b6036800100dd0e5e2c383970b1935f609b8d7c9b8b0f0c7194db3845e089c28c81f69b5b0da469b43418ac6168c27183408f17122c244878a8cf3078433c4cff880636b2437c1371b6521b6437886c8deb159c37a439d84160e72402cd9d1275200e40185df10091bb630186ec8edf0f2467f430785520c1a231c2790edd09c623182709aa711cc32a4d4f807a314a44cc1111aa50ade1e28d4e806300c415b45e38a3610d421784f30a3a17f2112c22511310d462b185e285bb0d441a782dd1b89390611782270a32155263dc107025a31ec6664bcf97aa291c18e8bce8edf183c2a285d48ea72f540ff8c128ea31d443a984cb0edd1d4626684c90ea1313638a8c77189938fe2b5860d13a938f61b58dea9c770aac21d8429079e0e3464880f10aad38de68c82cc9c67149c2d949f18ad618344f84e3187aa35fa70ecab7158607ec54d4b7189e20d4a4f8cdd10be9277e5b88760903f255440f800f086210a425081731c3a38c471983a7075210c400b818b0852128421b843b087e1d8439989f10d2a2dc44ef824f05422cd2719c955085210c42508017031604b408589f09c630aac15683d305f938ae6e086b89c3b10dc00e81af0852003c0b98955103e0abc21d8021055a030c03c80c9017a0d3470e8279053a07d421880170316) (ReplayFast.packedGroup 6 0x31162958cce81cf04140738c86934714ac1318cce925f0dd40fa4913882e268a430c86110ee24bc246891297cf108c74b4ba797ce34ca44dc4511d0d223613681c3047222322d9c105196511d625f877b0be90bb623a8d9b05da0b2c1e684a483a3128c250856f03a113fe2d984ff180213ec60145b3980a302c2848c1089670f342058f00848702d46f641eb8a4e1c0468c8cd48247225c12188ad054212cc4488e130f360a5445881eb053a048c2d9889b115d16ce42085450a82221c0b8857d84be3a32091c1eb048622b442084b311220a5445885a30542384c3cd8521053a2f6c12f811d0246221c2a2854b115e229c45584c90b6512ce12188ad03d60a7411884b3115e151429b888703e215f2259cba70f3612cc458829d0542210412c88ab0c062f6a5d3c4b304620a6c12188ad0e721cdc1ea81070a76321a2d8cbdb164e06445b2457d83c23c545d0453b820e04b463d80bd188912ce1188243115a07ac290829d054209f439c8737052e15ac4048137096615f43cd89d51e2222ac4208253110e15142a588af114e168426483ff0b761c0c3438273046a16c4651853b0312357c2588b5e8b6310b423c8d3316bd15f678d84b38462090c45681eb053a12cc2a28537110e07c40f08ba0896722ac0f5829d05422f6c45784c917aa11742594243848622ac24588408487090c14e82a117b63c4c5e9424383d61484455884104c2099412d848b110e1e6c4488293052a042c68788091162225c6688e570ac618147498e4a83d715f41218ba7053a07ac6c988088afb0a842be8593115a090c14e8461134e16c45ed4d938e6e18740b98219007a364a0f5c841054215f42c988ad04862e9c14e873705260a5c44888b104b63c6423081ea9e3317545ed8601115d07ae30e817303d63c5e00581f69b271f5c0928f188afb090c22d8ba7053a1cdc710861d02e607ac10c800b0fae04943cd857d181b054c404457d852607da121c57d053a0a841218593115a269e4d385830afe30324d3cc190b02303a121c57d174e0a7411482a10486269c5938b65032221024d3cba7053a08a4121857d03d608bc06982a1134e22c445588411e3e1cdc30188af1e2e17546c98c389e3f06740cb8ae09e2f3c7c0c889db1e2e2d8278fc9d316463c5e064850517b130e623984b10d292f665ad81911639227e4588603115d15f614e82a117b22f6c2be8bd3174e08a41218b4f161a07ac11780d3113e3c4c456489f8b622f642be8bd308aa12cc39c8737113e30e42b68a0f1d9e210407b8193007627b244fc7d71156227c26c809b0962291c5eb80c70a0a2f42259c8ab115e135c3038603096612c44568d5f116116c62d88bd89e2715ec45586050c0e3c4a2bec4870afa164c4564f13915e22c43d9c5a50f652e9e14e8887174e3c9478b8f131a3f347c55d4f139e263c844564f179e2622b44438f1f053a221c78988ad0542378c78b4ba79e2622b4443829d05423c8c793879b04c63c5c6578e63174e2f641028aba9e4f221c7938f1f1e2d3c9e7318d4f02493c8e443829d1e523c9a789c2a10b26221c14e8caf1e463c9c7898f251e533ca40ff820915fd3ca6586820317413c4e14e8f1315753c9e14e88871e462b3c5928f2583d6311a791c39d1a3f347c5ec4f1d90123c660a9879a83d710bc28c8f191e3a22b40f58f21910e3c7e13088409e3b22b414e82a117b62f642be8bd30caa16c62ea8bd50b6222ba0f5c1eb11223c64456825b10813c6628c851b085e109c150859507a23c6278dc25910813c6615084a30b253c5e78b85d5115d3c5e2948bd89e273c4c3cd8c7d11223c5612988409e27097c4204c3f852a15dc6338c3f0bed3c464ea84571c611b6634186d89e1f15bc1254f0d8216092a757c4071d5d3c2e6398cfe9b530b3c6d44f098e2a330c782408d811a053a783c13515a93c162d08ad4825f16840974ec9853a0a8c5f249dd93ba0e661fd8898868f1a9c3588399068d39c67388ec8991716846454f038b4207846454f018bae164c2ca84751a193bfe3078efd976e2c9c0fd8bda80e7042403986b89df730545938921836e2e420edc1db1dc11ba637489209df3152477bc4550b2517862cf86030bc1130e2b585fa889f0dcc1ba83f107e6130a15ac44f056918de22c82ca8a6b0cb462c42b586f60ad431b85349deb135c21684a29de711240b64d35832205b2299c2970ab50b662b38103026e168c0f08cc8857301e41e984090572280c1b58e9f05f203a416c809f1a69145e28b85329de33bc4103820117593bc656281fb15713bbe50082e717fd087610e8c30861f0c3c1a947bf8a5e1efa776c405080e24aa775c60711e93b963008607128939c602c814a994b041c306856b1949049e2ff8126811b0f5402cc12d0252016401d808c968700f4465c45b02e9049e09388cb1ce23bac46188bb0506023c3d48ee516853bae46e855b1dd309ec1524e719196049c14e8e71169e3b9645d88871ccb05ec42548cb824e386a424c37706e203ea36ece651092123c4654127820e3204149813b0272053c2b9816300ba049c36e80231dca00ec64d824b03ea10bc0c54ee78bfa1842772cc810272041c149814f0ae62fc412581f5085e187a36ec43b001e07d407d8bf10495049e0838293029e320409c857300ba058c1f581270e7e1b72093c3cf01de)))) (q (q (ReplayFast.packedGroup 6 0x101c3b088e706aa0dac73989df0e96143c04c80c506563abc264870d142618fc08d81408a1f0b3c47382ab055e0ce426285b90e061c2c35786eb15a6143a1a0c7250e5204d43b088e7081e1d3c1828359080a0d043b68ab90ed2168467f87030d862b4e27387388683103c2d1834095731ca42998e0093e331cc2dc42f78a660bda1c6c3cb08160aac0078021071a27c46484ab7852e340a557cccf10f51c8629381dc887f10dc21d843f086210a43904aa38672031c19849f18aa203d24ddc5a1081e0c146d24955967629940da8b9e903f102471d475181ba07aa17bc5a51b1507de09b8e8e83bb16dc63b8d10831f207c395411583ba1db4394860d05ee04540c78dd116cd0456306800f0042045461980f4831f0bdc007802101ee183421b843b087e10c421480170e4a1d143ac80dd03ee1d8434a8ac5046a063c55141f7804210ec0fb860d086e10fc218842915721c8634a87608e3f09540f08aae822b15ac306841705560f341c683e90bee36bc14a811489f32c5c55b81ff04063b2a0eec7390bbe0bdc3aa8437086213a427c87510e3e26ec0528f5309d20a1c21d802103ee1c842b387ff0e3219b40d28437003a06bc0ee895516e526ee21b801d035e10ec0108431002e37b40fb8721031e06945b98b4712ab08d45bf471f85ee255438f47518bbe10c421b84f90eaa0bdc3a8891392aa1caa3a8c4e9050e1d4420c800f004204441498e4517c203dc08e8ad28ea31d142b387ff0e2a330c14385a31e0e1ca226ac60d09850bde3b084d505ee1db226ac4d50e0610dc21887550bbe138c277843b087e10a421b84310d2a1ca43a887451b6a1cfc67e8769080e3ac23a8c4310852042c5dd8cd10e66128c3a5848d1375135621d843f085210dc218869507aa1d5438882f70eda31c47ac874505123d3c39542f78e5204d421d843f085210dc218869507aa0dcc156860d1c62329448989f109aa148439587450b4a37ac71e82810ed23bb41aa82f71e0630cc39f44d5886210a42518e3e85ef10a421b8f5d09aa10ec21f84310d2a3d043a88c2d06da01e435c82f719da088c60a4f41801e10ec214855d1e8233b46434f5d8556003c21b8431085237c430784d908c63d045f88125195227527adc3fb0ba53d662d184e30bc93ce62a580f49c8b0f342b78e449c3b152c1e78f38975707845d54b17956e38740fe8201162d3d5e218801703153d5614a82a49ea710c400b856f02220a4c0c5824e9ea3183c6ed8cfc9e9f15bc20c81111c8928de30f824e944f289c51b81b714953d362058c909da33b440d74f4b84d232527a4c047043e314a7a3c2e900d9345635c83d31a293d1602381728d530b3c16886a88b0b0f04244858499af03c466b4f4384ae3b2279fc8911e7e22c267ec2790c1e15142318ef913d6368430eccfd0c393d0601080fa9e7f1e6c443823f0fad3cf65838ac093933cf455d812113913cf608e811b13d93cee08d8a0099bf103466f4c838506159c6418c709877169461d49a381b610044d14d3d8a7e34f2641c67d020207846414f3981e20e4274bc0f11d2d0d062718341156536966d28cfe9cf31c0c67f4341868239e438a45898786149c2c44dd3874e17d232ecdd311250b7e32e82de9e6f159c2d18cb91e631a242f4451987fe3cc210ec51904393c8e110885c9d7b040475e4d0d88160dc46f885431956164c50782ab08b2012475283b30ada15a406884411a1a3c8a6d0cda103ee08bc005817293d7169c4f58daa9da710bc2bc81f50495376e13c8ed29b7314ac12b8db899eb01e46688073024a04146ed45b5852e36c42da8cf49b530a742ad43b1805a0ec2339c35b1b51045600b8021022a391215bc52f01be0adc12a86729e6b0a541274f338ad60f4424d85989e630f041c04f2b9e3e276a5a4c23102f6094c0f08f2b16913cbe06b8d6c9e5b0dac19b4f2b882e258461183f31abd2d360bd8b4c998f331c11d4575831225842ba86fe9e4f053c0a683bb07f636ba087c1891c36061c2188007021d2d3613f8b4c9b170074010813d1b153c966f1885d0ba93c8e13485d2997f111c1718503056635d4248470786521c1a035c459197d00a608f802900d51b2623784950d9220d2790c3cf1921124e23784929e3735d424b4f1989820e42656cf1911ba230c78d8cad050e221a78dc293021a04440a788d71e3223742ff860511b23c3c2b78615049e37566318592995b221c46b8f1911ba230c6a087190d620444149814f014a32042d1873d0e7e090c0588cad11a623241a182bb119d32b605280b511a60d6c1678cac8097012c6ea4f1982220a640a780b5021a15dc78ac24b0bc607d26a5c89907f6352a789c56f07aa323c62085949d8f15dc1274cad89d232b269ec5a71a790afe07982be9d2f152c75d4e9388160ff2672c3d519c90bde0928bf105ee2752746c03d02493a1e1438e578e2a330c7834d9381fe04a243fc2a117210aee1fc83eb06d60aec05083328fff0a1c27485a30bd102e61848c4305aa0ccc05c82f886930d2427a47f58fea0a1414387fe8feb1fd4148885e90b7210c42d828710fd34660b38163048d333e30288749967180c43c43b1888e3b1a177c3b1074a0ee41d58d9b05de128a571cb8916ba0714540416982d22b8c0cd8a0882d305a40d08a0889270604364849298f7305c5c881c716c9) (q (ReplayFast.packedGroup 6 0x195c47c890b07aa0d02337c6830cde1694370c15310611a0e2c086130cde16941fd859d052e13544858947026a098c44c814b115e23e407f827f03c21594664466f8b4a1f1232fc3fb07d20f34507859908e61b8232bc90b1062251c43788f88ca32a2c61f8c6701a6193e70581248c2717b42f8858f8b4a3ba22c0c5a511b515fe3d48b90892b115c2cc444d90aa078442c441f82f62d3a163c2c716b9107606f877888370f3c63243e588ce119476643e18b560f54094c10b18ce311c09443af8be217b45fc43ab838a07345b043759d36136a1b9c3f3082e042c1ea8c8f1e66366c78942c783422b82133c377125d07ce2d0813507c209d20f3c3ad075e092a0bece410b8e08ba0bcc973137a0dec4db412b896211742e384d6800300044ba812b1e462622095c179133204ac0008975008e26644a883ab075a0e842608173131e261c22d89930b2e0bf42c081a302f904ae4c3817912e20ebc1d0812b02f2254408f800112ea0dc4260898f06f61e3c0cb81a3130238d44c94179800225d40bc8f49131105e64b88987000225d401e8371075a0e8470f8e21098211944c9898f1332165c1bd858110e606640bc8980830711240ca846f09290006000898682ff116417c417986e60ddc0b1805b00460fd41f880c3017a025a0b6c2e715bd057e25884f282b3160c43b4001931205641b883770002010407b80bb02f2088c4cc821507ea0fcc1d683af05460a740a4899b1d9e26342fb824b0afe202a0acc00112e2348408e80c312a206741fa83af053a052c1f883ab017633044b1878d0ef900060af8957005e05fc4a8819d0002264c77986570c4e264c4a8816d12c604847a380c1132100060bf8951033a255c017817902be00044c08c6312c6014403e815902db0484569415982b21884311865102da226c20e89990c26085c1118985019a25c20bfc0011302016c0bf8001130205e402d816307ea0fc41b983770306088c01d802303ce318c04b41e793320eb41d089930b2e160443b418392ae25c4690813f0ee105f6173886482f305e44b8811d02f23484000898102fa254402d815f0f1205fe0cf8e11132505f60bc897102be0ebc1d08063033a047c095878882f30dc407c83af07420ddc07d803b0259057e1ba81f9040e07ec4b88c47130900ce02088488003000414e898880070fc41b883e51aca0b1a000c17906e20eb41d7824f131a08dc0008453089a1144224898f132a26644c989890b9a23d426d8a1d174e0c9c4cb858f132214144cd40018002197c341865b0ca20eb41d78179049e057c4c6823703220dc41bb8d35004a00cc4b88267022e03da000c3ad075e05e4127815f131a08dc0c88371000619bc32780011a5a060c4c9841b1a6a00dc015898f1bde2542000c19106e200040298d351de6254422989931bde263a0afc1f903f607cc4c24003931a08dc0c8800302fe381c0e78951017a258a001c989131a08dc1d683af02f2093c0c883f507e60fc41f2841f167626140af81e7000605f41438285054617dc399881896770eb41d78179049e3aca39dc2350e752b3e1d08e5889db11c4701866309d92986211842509e117ce1db85f30695297e5308a5f184e0c6c6144a6194c230b418c8a6494c30c5c18e8a60873b347c1ce8a9304122b3a592cf2916492c5e52b8b2303763042589c0d301ed2bf63888a1a856b235c0b58874806b00d415a4adf805a3b6216cc28105b12b4e0138e0e8133181404c4acd85063cda55cc2971e4d2a2e0858ec688eb15dc23a4a218ad63c4250ec4b11929286e3008d3a94272dc400b46e788121b9a0c2cd1903090af620582bc8737181c1cd43c7878e3aa24efc3ff1b11087e10f804701e927462b6847913a926ee7918f18937305ac4e88b1303362b7a4d1c0bb017a0132473cd9511b121f62048eac8eab21d4659887a8e971834250473388320ff41d7814a8e57103413d471d82e2314c212871c8b17023c2c54725943a28840ff8a1a8d872abc43e46a3811e1a8a352c56f0c211a8e14e858b829a04ec0d5450f822215ca277c4271a45138e1ea8d56881f03ec01181090dbd0e360c48b4c868322bc5a48878818b03143b44017802e1d22198ce7501ea0e4a17bc16b14550bae155800f00420f342048c911e7204562048bbc802f045400b87648233105c17b40998b4634fa00bc7550ec22b4c39480170ed2101c2d08099026a1d8447381150eaa103c08c8759103e1d3c1ac86c31cf1046639480170ed2101c04c81350ec2239c08a875506de0f0c29381eb13761c0406b874f0e1a1a9471e89df15fa1d2c6ae82ea818b149c3ac401781321d8447387550556005c3b680c50b4634fc3ac8717079e32dc20586cb19221cfc29083970e65005e3b08755086e007421880170c1614cc39584f30e7202dc27380a715150316394840106de026409a84370ec2239c08a8755081e10c4277876d0b46138c69f871509321a9c67783050e7e1d3c13c8e3d1ce6277c60540998e5210dc3b088e7022a1d54007802108621c9404c8ab909de1db42d1856309c634fc38b80c5071a03dc3ac80dd13461cfc13c8acc818b1a8c36583c90ec2239c3aa840f1ce6277c57e874b13720bac2c582cf02320e7a04cc75506821c9439481350ec2239c08a87690b421d443ac84090ed20aac15784370852026426b83308133) (ReplayFast.packedGroup 6 0x51c2f782950be2012a11dc7531761012e09482b7071a0dcc2d285ab07d20f9409482b706820f8409a859d18a6353c023804b13921efc11d438d8b5607c409482b706820f842d689d7071a2e445ed8b27182e2edc0fd841b18f6073470d8a8688371e5441b825911010e362d689d70b5607c42d283fb07e60fa420b845708be0e340d28b8b16f22dac6998f4b03f6164c20d438d871a05ac59587f0871b0e34407445f961a2bb459081a51a663d2c3cb8b250b26222a22bc4c911ea0ad45768aff03c2222220dc41b0c0e1e9c45f441b91be21343d24331873a311c59241478b5a275c0bf812906820f840a383310f021e143bf877d099206940b58b8b1bc62bb2198c5ad13ae1e6c0d282851705051e2d689d7056e054c15b834107c2256c2d583310c1a203c417882d0ff214a4130848b028d0cc65c88273034a311c22b8800846f054c416417f82520f842d585ad0b4a0fec14b841b0bda1834151810d113205340fa8c4f02fe35e430980f9021e0cc422f8baf17662d2c5d08b6b1562072c11b820b0e0a214c454445f88ee09b45638bcd08be2d5a23bcaa916822de422fc205046a04743cf4331976a2d8c5fb888d171d05fe14b841b054616ac08685ad07f60534627814b0752183409485a507d205fc1988c650c26328c07a8c2b08ba01042b8417f88360a5c151860d0bda04a407c83fb029a052c1dc83a9017a030405a89c9002e02c4651817f08ee118422f89a282ff05fc252447789fe1f0220dc2970b1d09ce5fc8273176d08ee3cc87ab04761e3a198c021001e0aac198423b84a6078411d437386e6203a1c6c1530f290e060038d4686e7054c3d1427384da2e4211dc27f02f6331a107c27f1011051e124870082530fa415b834107c216ac2d2859d0afe0dcc107860d1c6238fc1ea8521025207c41c081470cde08ec3a187450b0221541f28e23053a16c20a3c3d5025216ac0f883810c1a28842d28e310aba148471f83e907ee16740a380d7190e3b3409280ff07720aac01f82f50dd22d0c139874311d216f444881f711de0d9c1a5427381ae04d420381e1050204fc13986870e0616ec2858a970e0e290414e8a4287030f5430683fb156e205c3fc8b491011051e71885210c1a28841ea8e3f0ad604d42d583f70b3a0fcc20b823b0e861d142c0849b194616f413e88e9112233ec23b80ff03ee23bc1a980a5028e19146618ad4847704d420381e1050209cc345868f0d0e19c431f8703042205040dd85ba841f0d0415b83e10afe0dcc1f483fb156e04d42d585a50b3a0e0409481f1071a106c10786070f5e23dc417828104e61a2c33d887704a608ec0bd88ac841f035c09a8407041e1ebc47b882f050209cc34387031d61083e20385290aae1c2433886cb072e194440b8257041d19466de8854871b1564328852f01c60e3430381ea871b1ebc13d8bb487030fec55b84070b3a0efc1e7838d0ca214bc0718c750702181c35b87af11ee20bc3438281025d194649d8e6d10510e361e783bf07520e9c09a8407052a092c1cc81df0bfe31d449d88290a52322c14288a686e70fec55b859d06e6194414a812907320efc1e785ff18ea24e21b9c75d0ec218341ea8373071a23d443a8b49115519be06b81251de22d0c32fcb1903fa2c2a2bfc3fb156e203c1f0857f050a221a2bfc57f06820adc1f08135080e235c2ff8eb10e061a1c78288868caf235c46c88c90912212c252825b17b915fe2c7834107c217bc14a85f111ae0fec55b85ad0b4a203c45d88870206195c13d89d70afd195e39f83fb156e203c39e85ab0b5a16941fb83f3082e181c46c8e311c7e0f545108f330aba1a544648d9b08ee07dc08288d306960d4c05f80af01de0492328c94111ea36f441643e5844a0f921b9c41717760dca163c2c713b516de0048d388aaf181c66e43e187c2241a261c15310390f8646187470e920f8222bc0db15a10f861f08457056e18340a987b11c7e0f5409485811c46225c471885904a605ec14e8b4e88af0f842d2881d0c1a0a5c77443e191860d0415b84070b3a242429486070b6e1c24365839710b10e6e0a987b0856f1f741fd82b7156e16ac1cd81f10fb20d041f083d50c1a1f6c3eb8b490fa50f863f589110f950ade15b8778875f0a7426a439b856e1de414a85770fb20d042d583f70732042c09483e10bfe17b412583a507a60f3c623812500c61fa43f587e50fbe277c384839b06aa0d6c1a587e2873319445b341298b560a54094438d8b560dcc0f842b78fb216ac3ee839903e20adc3ed825503c20a745d042b787320e343ec87dd0c1a15ac1a0841709861ca439387db0cbe0adc3f24399871a18342d282951dd10e363ec83410b560ebc3f587dd0a52098c1c6839903e22eac3ed438d875e0a5c2d585a507f635e43eb88990fa61f740f887db03c20e321d7c3410b5616943f587cb0fba098c6de87db0cde155c22b845d0fd2181c32b8295075e2f745ef84fb17c10ebe76483ae8cdf1fac3e5826306821f743f58dbd0fb60a542948be30caf0a143eb461387f60fa40a5810d0752371a2f5c26301be14ac56144958752125467645818b56130c71f8a210b790d062d287ed07f619bc55b866f0c2616042d585a50b3a0fa41a085eb0bde18344a386570216092c623841b127a156446280e31586098443c43418b5616942ce8b6703e2))) (q (ReplayFast.packedGroup 6 0x31dc4148eaf1ea224f2070c56f111224fc14a8cdb0c1a24f42fb80e1099216b460a8ef909ad22263f288858b46229c441ce871a8122063de893f190623c2439c7bd0f3e1f92437c577052a3c52432c8f31a82223a42fc5670ea521461eb8b908c9f085432742bb8c1e0f546c28cb10a6e0aea24ec3d5093a37f442842bb8ade323c0858c870c260936623824c84a30a542bb811104a2090c00b82ba8e1f3ac43878f0490af10342d2827919e1214e13f8f0690a30a541ea860d1b0e03821fac45b08ca165a16fc353002d0aee2bb81110832375c121889905760fd416f484d8c1e1514676884c8717027c1c5469182d61a42426c60f0ade341c2a284630b26093c1e88ef9196904e608882930ade093c7878c810272053c3078ddb0c2a375241dcc09163e06ec5294819852602c2405c0ef1d111cee0fd873a900b06545a74801943e2b2c0dc8aa88feb280459381a1181d1fce52d8c150fe306e45c847e396f2071453d47df808200ec06547d581660c243d7451f8a3e2df451381b516291f3e3cb8de08b1f163c5d68b0b04122f2a2c7c58f1632080c5f747bf9b2e224c2ea47af800e004405143e787ce0fac04b47ab855a0abc1a580168113022462b8c4b0bb11e9e1478817103a0a0c41947a589861f723cac0890f291a8e35187c68f3f054c41443d7889612fc2ec42df87ae0b7a3ccc2910f8d195e32b8e5510120a1c41947978032002c05147958072028a3c7c3730fb11e361b88e928f0b00044da81cd12d51e06414877f82a61ef2399cf1d0fad1cc63ee839b87362072351c1530fdd049e35182a304f2049c46b46e98356275c0088019085a10d40c581f5048d1a8e13c87d88caf395440e441b9a32090c1e5c01701610d461e7872c824f049c13c83730e6204d44078da911ba221c3d48e551096168c27282750d1a330c336871503b22acc0bd88d91c2622ea10fcc531e923a22098c3d5194e1652093c29d024e09e43d18279024e04c41518533043e05340a783f50752044420c8c2311b2221c45d884b1b2a394c472421f84f21cc40938533011e07ac46e821f06a23cfa10fc279024e04c40f5853311ba1ba405d808f021a087c07c840b0aae17346e383cb0cae22ea1a8c1a5050e106c35c413184f2049c39980f90d460a7408685330e620d4428788dd0dd204c40d286b90f46106e08e8b7a826303e4098841b15790d4614e827903d6058c14e810e83af075c08d811d13c9075e4e38121154d04c644287d501ba1e52093c127053a138c08380bd029d049e083873104f20d443bf81310246053c093888a826304c465688ba82630a1c0838771034a168c118829d021a052c0a78b7b03de04c40528b6d04ea08d4346866d03ad1dfe299827911b90d4614e83508efb04d43a947718356023c04981488ea7168c0d282871cee363a1a8c279110e041c0a581310a661cc413c81a511ba23642d182871cee0d42399c60f04f23432398c27911851cb620584670cba3d32391c40b07251c7e38f8aa7170208145b4471f8e3e2ab40fe8b748e3f082c0ff8aa482ef05dc2138c468e0f15bc676824e8e0b12c463046e98dd2220c14188808dd30a1c14688b88d83397479e465f9de2197c54e469181b61a4230dc0090c35083656d820d0412082c54e420d958a083458c46b9834a0a1c55546b79a1a03e234ac0df0d23097c548468388ca360232cc09513ae06ac61280930cb119c61ea8cb08cdf07c471681ee8cb30dc41fe461388f2385c3094651852a2a2a321cdd31845184e0858c3d0d721292089c24708fe044a304c5770222093c2f8cd4b140a053a2f6caaf10ed16f62cf8c4d06a1044e0c4818b0aee044a257cbcd163612bc104820717ee317c56344af979a2c6c0fd8bae88db1fcc3c481530f9d0df609a8c8a8457001443c41eb821a04440a7850f1da6187a0f1c56b0bed07763fa8dfe825f04bc41c883b05062112097c12f050e09fc42b412f90a20a3442f40e18ad6012c2fb405790ee2abc2ad805710f103667858c70811b041c0468d02800b00143fc40838d221afa002c85910aa16bc0a185ed0fa621dc2de800500af181c43a40058e5a1cc4002887102a61e4407880570a420a04041870302a61e441e78c9d1b46219a041c68702a604bc3c881df079e08aa02bc281026e1c0438186871e0a2102002c565080e0a0409b85a10206104c1b783c30a4e07ac38081dd1916038406c87030e1a078c32186871afa1b0435e8ee104ea12bc041805708da0df422380048bdb215442c87d31bea17b414085a10b5e21ec2b388750eaa282c38a85ef98ee3aba2f6c8411c62148414085a10266101c43a822d9e0a132434387030b7508ae11589bb045916f6425885510f2359c3fc451b83e23b8c28d8ece8b570c24685459d8b4a18242ec458f83f607fc59e444d889a212a2c0c0f9162608a22bfc3bb074e032409645578aae15fc57781b9145515fe0dd81b71475155e52e8b2d036a2e5228fca27037206ec57544ff810e2712250c1b512f5126e21189b288ef14dc28f445f881a0cda22bc0270cb10f962048d2687c3116c251438d88b612821a0c40d06650ade1e882f882ff20146ce83c50f8504a60a987c08097012c09482951a3104a6025873d0252012c75282b707c21c8c0b380db0e3e1d0a025c5a504f6012a0a3cec9166207ec5df404b82fe) (q (ReplayFast.packedGroup 6 0x2de40e68a7a8f3f326c2cb437d880e0df22a5c3d50a9603c474b8e1d024a2fc43cf40ef81de21f23d1cdb50f451ab6356890a8f3f0b242cb4781869a005a372c4670dc91dfe48681a51161125e1e6854319f109a613484d680db125c6db806c8eb323ec43d817b11611d5e2068d6e8ea70424038812c8d63103464b46ad9b6a236a342c71518ee3ac2335c595188216622f8c455196916d608582990be216d21e5c0b5079516e634281ae8b6b15dc14c89688b3b11cc6e7864c8aa711ac65f423997422d3c11c8bcc8a7f2d742838b5e877f399445d425181920cd20a8c0b50df5026604c87e481db0f5430784631622324c24d8ef91952326a06ccbbb0119026649c890502a20efc04c80d90c0a24ec45381391ea213944788acd11a9036644283be81330efc04c815104a2249407680d90c0624f206cc5df01b224f21dfc151077e14cc49f43bf82a202641df853f1276181c49e43bf813205441df853f994a24fa1dfc09902a203b404c893f12761d5c3ac8dd7077e0b5603a855281db041c14982430836043468c80171d1202340768ee910de18420a8c939120a20a404c82d502a2177c45384e50a7e183c15d829b11e20a9456681268a7f229c14485a31276181472b8e4a85ab24e4482815104a2249420285a305aa20ac40384c70c0616e4274cc731a810b5612889250b461014453893d0dda131c30189f082a3241449c8829127e14fc0a88251124a229c2ad827d19b61d5c3ac88f102061bf449882d507b3026c26581a5037e199433586870d5a0f6442942d581320944492835509d20f4c03c82d51b7e33d417c453f920a24fc49c815101320944492853f0bfe20a42ce829518ce077c49e88a70b420a146bb8cfe8a7f02640a88251124a16d41cc8405127a229c29f860712760f546bf864f8a4208b22dac0990732054412889250b3b24f4453853f1c990e660858577052a3cd46338e5b0732193c152453f90520a0447844e986ba246223bc433087213ca1a3c411060a13a45818715068e1c6206cc0d919fe31cc4324151826604d440d40998fca02643de890502a222643c0434387ee175a0a8c9050f7a026449e81510686054c41489390bfe1d643ab86030b6a24fa1a1c8f1127a1ef449c87590eae094449280d9127e18344444151927a02641a189390bfe15bc3de8603127e2d9c14a85f707f605443cf4343927a241449c87bd04a2249467f87030d5e0d0c3cf40998fca1d4c04c40e180961c4a04cc477120a24f449c87e504a2249449d87bd01c203e446a80db04c614fc49f888110e6090c1a189310d621c6404c453f8c162b12070c27901c111de23b8893127511de482893b04a224940bf893919fe1c0c38486af0d961dfc4148343111e23c21a1c2431bda229c49880a50685094612888510fca14fc44d893d127217fc15d88f1120a1d5c3ac83d51152235428d8477127e2b3427288a688ef10342ff87570b4a15ac6b08e3f144211dc61c8da90b3922a613c840d0a8a118c2698f009137094442889050fca101c29f81351272180c49f8ca51c6220a44538521050a08b62d0822c8a7f094449d889b127a14fc49f8605127114fe20685ff120a1d643ab853319b6169441488f1114e069433c88d5024e39441eb85d71bd213445bc853f0882160c6368b88913724ec12888938c0e24e23bfc77f0fc9214642887bd0fca24e4449893d0f3e241444cc1390a6623c449f823f1ea22352449c7e50eb21d5c12885ff0c0624fc444c79f0b6b15ac2da48518fca09443a9c7bd127624e43038605127a222449f455d8b2615a42ae41518222093c502815084a3094448245ef852623d224ece2514b509461288938877f23c43f288d51b6a24fc0f0893d080e04d43ac87570aca23146de8257191620a4368827d020e2adc0a783bf00b1094612888f10fca12742f78753127d17be2d18db50bdd1d4e24e8da904a22144478425184a2042c24e8753127631f415d827b04460854338829f1e1d1d4e3f281350ea609443f28135052a336c44c8c6684a31f9424e87bd04a223c4449893f1102168c2f7cc71024e1c542f7893c91271f9442888898a661e7a428c89b0fc9094624e87bd0fca0944428893f0b46054c4148139127a3abc38187111a82229a428c7e50eb21d5c14a8cdb0c1a135449e827b09c216842648eaf1b0e1c2c73086eb042e34a428842518fca04d449d82510ea71d4c49f42518f7a1f942bb8153105204441288f34893b1f94070849d1276224c4788889127e22a44148281114e069445c893d081a182c42848b9826a101c38748a99276224c4788533113724f42d08eaf0e061a1c42988a69113224c44488f0912704d40858893127e15dc14a8cdb0496226649e81df0b423abc381868704ee06944534893826a1d4e2b18753114d127607087e5093a23c4444893f0c1a229c0d28b91111b1dec25f8d5e911304d442f88a6893b1f943ac8757093a24fc2d182bb18fa30f449e803b1d5e1b4c38188290d0e0a2478388a681c31f943de80e1111223c43cf888d127e05fc49d87e50a6624f42d08eaf0e121b2c447cd0110e122363de893b04ba1f9409a828310be048c5e648898fca222449f829519b624f42d08eaf0e061a1c45386091e0e0a1441440e18f7a1f94070888d02a63224414488d91e21ef449f88810b4631c446a871502a6) (ReplayFast.packedGroup 6 0x244444386f511750456077811501320f140a983c704c603bc06d8115022e03e4175c49f157504560778263022e0dc430883cd022a054c17584db1942107c4188827091e101220fc4db1222241420f848f17a90bae0778153022e0454308826305d61b9c73484e30a5715f43fc44e39cd2045c7528381054224440c380b1120a2d3c01d89ed161a2f340c9812e893f244448241158c2203bc06d826302a6045426d8acb0933123c4a184cb125504561e6811705d6045475d887d08ce2a4c55d89c902d607ec55887f902ce1b4c771448f89921334493444d8cc6252a1e4c1171d4a03d4010840710321e8447783c91a261b42202c09b14a90e5e19a833307f209a2131c21f01de045c1cb827b0546101407c80ef01b6054c562825f04c61fe409c8876880b09ec1cb8ec501de045c0a98911103a20bc41985630efa1cca1e3c8331b2220c21cbc0ef01b6045c1cb80f905462414562439781de045c13d82a31a1a1e8447782a301b62b144798f49054628d422642b9843a045c0a98b511a2620c210ec153106503be077821d1186168c44382871e0e330c38a8d4111ad087e093827a843b0ae41e3821f043a036461e8d4f0cae12bc1508e12843b0f1c15c821f01de0f54202839702d60874586866304a6101c47188f51d621324385866914f206f210fc2b9078e09ec15d84e30c1e146c1ea80ef043e101432f816b1632094c3a2829d0a76195c59843c78572127c24c8e9d01de244432b83c710ee05ac24785199a9e314c0238124891f12bc1508b26878f158c252848f10461df438b889d078e210224fc499057203bc47785631d32215c04c83cf080a05ac586885d0dca314a24cc2b909323a741518911043e129414e86571662307c0b582b51b7621da24cc8ef057203bc151821f1d322c640b5840590b236d442a42b981de1e8c15c87c3080a0ae43e1856f0f621e44488816b0f060a2424c885d1bc632bc629871d0b2e011c02183cd1002038c04c44998f622c9c307879b0f8222e43e244058f62168c3d1827b02721f043cd86570f06395c642439790ba353c657879e843b183c77f8bdb164e08241038c19043a2b421c8cc731ab50e0e3d48b8886fb0f3c2c6435991861df4443431f879e119c32e8f208573158c44d42b182d60702137c26f0f9213343dc426f8992132c3dd425781a63782108cb2314ae06d45c640ef84221f1c46e825701de183c137887b1e4a393a137c8dd0c1e243415d828f0a3623ec0f0829d177d08ee37384b281df095c1ea88dd0266252c20380ef0132038c29789451d861c3431f86bd1bba0e0c28c892d0562247c03c836b138103be4a5825701de24b404d84cd09b608ec1518a65053a2a2211dc92d099a026c1ea88dd14aa09bc2338d810d06109c1fa8391047615bc618426f925a1334590816b10f503be3b5814305721b9c077817504de09ec76a82a4860b027c36f810502120e2a137c94b128a132448f88dd054621ec0b5848d16423bd458f425791ba25244a28257013214ac67784990df209ba12bc8dd12920df41e7840b0e5a19d449684050136095c151849f1d3a23ec1478f4284af251449684cb129223741cb8e9d1d3e23ec12b8a47014636fc49b8359060a0c7c35586af1a8a22c233ac3cf0e5a23743b582b9072e0a8c24fc949128a247c244887b094a2cca1cbc949128a247c244887b094a05ac58f437d91ba25244a58529128a312438486cb04df0e5c43d421191ba20cc3e38107121a084463780d918ba23ec1be877f0ee207843078b76842320cc3e3890d026a041c3b6876b129209bc04c840101c623a42958cef052601dc49886bf029e04347698e61123e19d4320808f03be07d430a82110282251421381b50912127c5cc426f92921f1c419876b0eda0f3c49888fb04ae24340f081070efe1dc4458827f04de1a2c33d8c370dee31745b44931820e332a47fc225164d23c61518a54891f23fc42c848f11e115ce2b98ed3031524be1508bda883f267445788f910f2308c20f4925866e032c1868ccc878f1b2c1e3491991020be23d0c2630f41037606e809892230a4c0f5490584be095442a48f3958a31745d646d1998a1b4448648f184c22f4a477c949121223646da88f691d3243446e88fb1b722522271c7470e861dac6da873c81b30a4c68c841901b101661e78e3b00b10df6419894b121a237447d876b0eda22c40f0827f06fa1484294894918de138c0468c5d0542164c5a1858e8f471f1c3d687a30f6116f620385bc91cb095c42b48d58a42149c67080988def0f3c6c946ad8b6604b22f3c5630bce1bdc68046638d5a23e2275c017016a284a0c0c1810cc613aa462c48f123522fe2048ce0911f002444748a78b3e3aba44dc79b0efa1ec244cc09b099606fa449c0f308123a8a447c30d1ac9215e20080e318890b763d582dc8c13183c42b4299853218220bbc21902ed12b628184ac9113066c76d449587761252442c60d144103be1e780ee8d5336840f842a985521aa2176c42305d912ce2a184b28b130ffc2c44881855633d22d9c3b50b6521ce22a8c388b0b181c2c2410f82c6043a437c9eb0ba912b60e684ac82d3018c0b440b986d202e2432cac9027e294a428ca0304463262276c33f03a613b2415c10719ad20a6079887c903710542bc8eaa900f041c6b842df855a0abc16f47bd97ae))))) (q (q (q (ReplayFast.packedGroup 6 0x2d94029807d064e301c174809d1cf601a203ec359062a00dc0338063093e118425884d7006a303c582815c806b11cc01a4063806e0ae459380631402056c5c880c306e5018e593806706b2018c03e8b65046a301c1958b9106e6014c0158315065a2ffc22982e5054e0aca195c067006e0d644d789b102ca1fdc62b81b3012a2a1c52d801d0126133c22a84731a86287211acb2700ce0d641958a5b118e056e225806680fb018c01b806706b211fc0af830900fa34140c5407d80ce00dc23f815f06b20cac5d2836514b62a1c2f884ce80cf00dc0ad8c0f00fa019c03e815b0a5501f611a8359006e30540ad8c0f005201f450080c909820cd203ec15b181e0cbc5b2846f06b200dc60a802914b6009c18a8443150e01f404e862d067620d43bd8b90888700dc1ac8c1502b6303c0148a5b1bf21fc2197c359006e056c6078235062a013a11acb2706b200dc60a815b181e00a40dd8a5a805300a428b80679402382c22140298926019c5938315009e2d9411a8c0700522f6a194c4c117fd08d66c68b91062a0ca45ff816d038a138a014c05308de222417486d50dae1b6c29886990c4e381c1d88029046a2ffc5688bb70432119a027c06308fe062c260804f17fe3bbc1d8802d054f1a84314806882b700dc0ad8a5b182a0a9c593845b0fe20b8e25e85b8854f00dc0ad818394b606ec60a415b982a25fc59380679b1a248201bc067181e056c01b849f06b20c5458284c102bb296c5ff8eef00fe111c628406782b600dc24f8a0108c2305c1ac831512fe296c0b984c100fe009c0238bff15a2060c5c8806716ca31ec02980cd0cb6107c70640cd82ba0a9c34c86170de6033460c821b176d019e01b815b08c205cc0238ad1093e28044bf8a5b004e01fc1ac831518c632d454382e100a22f6c04e811f00ce18b20c1c03702b611840b98009036500de0ad8c1706b22c9c2558c0f089a2d942248a870fee2e440da8a5b06560cb401b8c0717fe0cbc28182e30db6060a224cb270956303c2268b65032a056c60b8359062a380c32d862b0d3200dc52d807f005e027201bc449062a0cac1968c0717fe00dc247444d982e12ac6078b270892056c1ac8315089a2e440da8a5b06560cb46038bff006e0b8c15986970d8e12b4271c0bb150d11362558c0f164e056c60b87f7150e315c04a8a5b099e385c24183530192301c19f844d0fa1133e6078359062a28043fa852f05d23bbc1938c0689572c9c0ad8c1706b20c542558b65099e2e4463d81b514b60cac1968c0717fe124c22980370326014c1728ed71bf5133e1ac815b164e12ac5b28c17062a1fdc54384cf14b601fc017809d0c5a0cec2d88e02899f315c0ad44ab88aa305c18a8c63196a2a1c1708619172206d40e6808114b60cac1968c0717fe0cfc01b845305661a5c317846b0927030c500446b80a202aa0adcc1706b23054271815b172206e427644438afa2d920adcc15062a151c7108e1f0de213046078425088611945b28bff189e30641538a8700aa074c2be815b09f611ac2558dfb0926196c36786c50a46133a2a3cc15164e06ec276c0c314b5138e60b8c1506b20c54500849d09da2e440dc8a5b12fe303c22284c10a2e138a276ca01182a12ac1ac83150de22d942c68c0f088a13ec0cd84e309da296c013808f150e01f42a3458d8de22d941ac831512fe296c2608027066a0304543807d013a18b419d841f1c0513b619480bb180e13b4543449d982a2c9c0db8b9103761272271ca0109c62ffa2bec19917b5151e7018e81013914be013807d1dbe39ec04e44e39dde0ec46ba84e2806b16bc1f08caf071a05cc26082e103f215ec2a2804717fe306401a8ad08a57303c28bc1a317b5019e312806689c713ec702449f88c2387a247c2e30565107e0cb8bda80ff01fc03e841f172111360cf8bda883f1fdc54344058eee06943b943df9be624541ae8922879b0f342728e18879b24dc27388b08793243447d827f11610f1e54f8b2686e706d452d43598fc21f743f487d70996069460a832588962e42124c52704910bae2018ebe85732f6c59385b1033a382c5004117884e10d426b41158ac6167c39040ef8802335435f86bb0c821c240a083df19750346077811704c604542d782b9136226bc1ac837301f216dc1c08ea506f2102c39f82eb1942010418a838b0f7e03440698b27176e0f1c196832517fe170401b851718310f1e60a808912410dce15c826301de2b441b980c31e750dce568813f14b50d6615c811504c603bc08b80db15a216dc175804106b203d2175ca5b05d6398c59381b506e50d663df80d31df90bae60a85d5037623fa15cc1150572237430788d90ac60d6215cc11504c603bc17581170b6e0a8462a83c70572171c59281530a5607ac62e43c798aa0a8408b8ea50176010450980b102a614aa175c0ef04c6036c17582a115762b1c12f81dc878b291c58681b516f10ae60d58570822b098c08a82b911b6237444388d709ca132460b8c1514c2281a15cc263022a03bc08b80db15a20ae42db80f9135e26c41e280f501a2314c0698b271b3205ac15a8547070e21e4264826918290ae6077811704c6045406d8ad10b6e0f1415c81171d4a13ac1e4881908990f16020804714b62c9c0dd81b5182a0dce0d98b90822b03bc08a88db11ba167c08b88d71d5e1c0c388837311ae) (q (ReplayFast.packedGroup 6 0x30242fa82e906c61acc34d862507622ff42608b2100560684034403780a202046018c110be2073419f80ab0c6a1ad4349836106be12b417082e5062a00dc604432b8aee15d2179c05505e611fc063818b0f5e11fc0c584b9091e13d2179c055075619d406180bb018e0bcc3408043090a175411a8b6700c50bce22684710a72148c19582e9067e24cc179891a875701541d583ad98c6031c25d43ab92fe0154631844d0a7213f4063832b1c220cfc3ea893286cb047c565431b8baa153c3df431785ce3c6c1d842f5838a28e20e7c1cf148d0b264df81b913cd0ae62c188bd039f06e45bc415d8c5e188209fc297045501560e78055182a296c0dd8b270372389c5c840dd827e2b42033c62d1155015615c80dd00ce073c05e80c900aa13047108335075a17d443440558bbe15c41d5836513ae1dec02a86c709522c5c2f8815c8573037403381cf0572223429f85708573037406481cf05721304710833505910ae632e84431cce129432d82f5062e0cd449340dd80ce16e406e831b05720a9414b8359852a08aa18dc057052e0a5400287d310f21fe42ea8153044a04943c840dd880a16e40e7831b06b2037427e845b07ca0b8c0dc8546880b101443a45b9839e15c431488410d8e0d9229fce1f1c42185a06ec3590a0e1a0c34b853e80cf037406480670eaa10160e7862906360d640dc8e270a8d0f965b08bd7032e27fa1c6c1250d5d0d665af89fd032e2f520cac0c90c51019e0ca81cf0982019c20686c90bb1019e2ea81951e4a15142328e1f0982073c03385ed0baa3c942a284651c3e05cc11281cf05aa0d6417185b9071a19d21acc31b1002151c4e4813f08090c6e5198a47032e26fa033c9270d861fa404d8066832b073c2b880dd01820d9415281230ef60d6206ec6bd00c61d540e7819509820cd41d689270fc217d42f8845b1c4232bc329817305c60adc0238801076e33cc50880dd0d5506562b8847d0be21fa40ca83350be22c5c314865b0d4202f41f283ab067e24ca0cac365124e0eb404d819506350e36216838c8d7b17540e786bd098211941128335075a387c09289c90f6d1af60e7857106ca025422f847d0be21af442186bf114111f604a84f513d237e423e46a18d42110a2eec3e90bb91b261f48d4c859317d41d68926832b0b240ca46a19bde18a2315c3eb1ad516be05e8628863716bc673862b03262c8418d8a288c5727f418d89be8c2f11942c9454796822de40cb89e6857317542a28f24839f389405d80c70186073c60a8b6517222a1c6038a01036e2c9c4bf84c1181e11140cd85091dde1b220e7c0c3018e02ec15c897f00861a042fa82350baa018c35088ab10ea073c0bd829511e90ae615c845309da151c30b88750c56210230bc6170326145c45546a196be2d743fe8b6280c71a8403146d182460a92367c05f03a11b1e3bd86bc8d8b116c3294067979e019c0cb8a328d7f110c31480c905920c5c32d46bd811e0d62357c9c90d571f1430187c68d431a844a48603128d1a863028607129519d633a8c0909fa302a34bc19713f51a0e5ea850717a519d628085071821190e5b38642897712ec25cc47f140a25840c582950aee01842fb83f70972379a331c4cf10e9197632d850b16422d7c0c88bd48cb72f645e846178b5e142c30b44bb88e613d42788a61097634dc329464196f22f540db8b0c8b5f16bc4fc462d915a181c457447d88fa0d32315c50b038a2e2a314c6291e562d3a314c62903263c7c586462993a606444f6461796422d7c0c989fc8beb17d46018507180117d6285850d181117c62f88c0509fa300a2f8c5050a163042247c3091a09110e221848f17a6064458f45b1961a064c5a745af963a064c5ad4539964606dc5c645238a72274a18ccc09171206e45294317862e2ff418b8318839f073c291458d8fc62d3a0caca29032a294a2bec471181115260008967038a260a0e7c1cf14ea070c53b41cf839e07245a0454793a627f429cc1b713cd14be0fd82071561148e53e8b57038a2e0a28bcaed15c20714537448f891e110a276c32b1805133e26784e3963e274c0d18b0c899f133c0ce819f13f5133e5e981a113d912f66058b89039a2a02255cb83163606dc5f944938c4a1b8a247c199032a2c32242c189030e108c0038172875b0c5c60183ad14a90c6618c8a54888f2ff452781b917090b1e22382c687572a0c50b81bb14dd0d661ac83ab037630440e98a8288f712fc2fc436586ca2d7a15cc2b916bd11c658f81b71711111e22381950336274a229ca83089b29bc0db8a768893279c4ff81cd1385111e58f89fb03262d72221cb5d15c2067c5a743ad86322ff21d5cb2303a629ba1b2ca3303762b821acca5703a6285a19dcc03163a06ec528431797f60c6c18b8a4e865f0cbc5b08b41039a29d2197c32f0756071c542432f971a074c53b432b970e06dc58e42b995c206dc5a042b38a72283a153c47308f6166211ac97f18a605cc2a485928303116c326415d88e206020adc3ad07e617d204ec8b7116901f61d283a7090a360a035cb6316b20dec5504067937e27f418e89f680c725047728942809f047c534403780d62ff201ac03700ce12c4031849f08c2280426b8035181e013c0cd817316ca001c704404f806e019c03184610962135c01a8c0f093e28041ac8315160a296c03f8027009e) (ReplayFast.packedGroup 6 0x3552027c47302bd00ae00080291dba01a452d802b160a2c9a022c1c50649000600080bd008a017c02a800118c6281470d8b67009d011602f800100aa318c50282c7008a0154000861f0902120c5028e1b0052318c02e8c930b32164c2e085cb0122030448880b70abe126a02fc055000200a402dc61f085a118426b8de3090a187c230817300122c14260805d09361ac46ed80b6809f133c3aa4045899e17b2000c02900aa00040b680c701860abc0228c57160a133c42084bd00da198a022c16308f2115470884a30cfe018415b8045065a12cc26d403f846e1fa2000c2b500aa00a4000802582b6105c5b38643058e06241f483fb084609a2000c2b500aa00a4000867f0bda38e430c84bd0f7a068c0cf844906c2084453781cd15d9000615a805500520b9c30c804f000202743aa84d70f7a10b44e5818b0892001c030805f033a068c0b9897b12fa074458f400180aa0b8c15a802905ce15ec027856f0002084417981cf191e166416483d10a02198c02d8e17019201ec24d8ddf04d6009401f83150aa60562179c97d101a262a171ce3519263c92027c2b500aa00a40c48e231c2a1214240849b099e166442083d1009d0b1e19586fe856b01540edc02902db11fc25884f112c2057c66d84b906ce136a036c3190a023012027c31508920f1410882c90b06140418b8159064e0c8c6ef834f0ff60ba448b859300da0cfc138804e82b329fc0e68b84827b0f9c66640b99236249c1ab893280ab0b1c0148055096205b405c84db09ae108c0af830902b20dd405d8ab90279056601480b900aa12c426b842302be0b1c1f58e49027b00a402a80b90962135c50e82c7027a110c173835900ad02e60148055058e04f425889d703b602ec06186290172354c42081590b1902e6014813d018618a405d84b113ae336c29985a505e60b9c6aa840d0c120cb42eb81f11be202e471f80f90f9a163428b852f08d902e62398c8d0b2202e40af41db858e156c13e802900aa12c44eb8cdb0a6605b409e84e1078a048c0ed80bd056a354c221815982b22b8a15ac02900aa0b1c09e855b02da12c44eb8ddf024613842998cdb04fa076c05e8517078a0bcc1738d550c120bd40f882b5036a37942868b8916821cec43941db8c52032c42c88550ff202940d281da82db00a402a84b102da136c26b83671cf905b606380c9018200a402a82c7027a12c44eb83c50c5205b46a988771082160c571416d827a032431480c70962275c1e28cdb01820bcc1738d5506d6182464681f11c7e37940b682f50a2e0d7c0fd81210f1105b641c878704aa20da09ec4170962118424f8b0505c6378c26081731aaa135c30486b1000e002400583150b4a14cc2068d53027a02dc065832107fa260c4d089a50a9205b44a942f59466285c22582f4858f0bf4014805509620c3c1b187f7069202f405d832f058e377c43a850d05910d8e0148055096213d427882db0df6126a1afc9e7036a274a197c461065e135a1a1cb89036a2c7a187c0290e0a015217ec02900aa17b40318d53096213d427882db09360d9c184834d198202f435884c1058d0abe15682af0f010156014844b00a901f630188dc80ab0154014849f00fa00a402a82fd061e00a402a846102e6378c02382d513920e343e0431b93f6065c5e9430f80fa0154014832f00520154582807d09820c3c060831a861f32bc2a2830f09360f841e882b7076e2c42197cc931bc50c3e206834306810bf6230841702b635846af83e907f609a216fca1f149e0dec52c407d805201542308161093e01f406087ab02e6378c0038009008e0b5416f8dd9052e02dc1af84b50612136216fc9c9046b1f9c3e1407d8052015424f846102c20b7c1978b050982019c11a8e390dfe01f41db8b6f05fa032c268830f06d90d7e1a585f305b6360a04ec89f01390c6e19786d0863314342828c0a80030004250895885e714dc43742e788ba3bda02ac05510820cbc05d80c10422377c282887485932c7c52981b51711015602a86d084d7030c06482111bbe1414455423588aa195471c842d0f66135a02ac5af065d00a602a80290de200de01b849c8153054c054402984d608d401b8b91182a26c44d78055059200a460b42c9936226bc27d82c9181d08d61358037172230544d889af00aa08d4014c47f03160b2460781b914b600a43d74235806e08d413542c988b60ae60e78e22846b305c60a8b910372296c4bf80430d0202ec11a8a87039a2f6c4d388b284d700dc77d402d805a009c52741cf88f2384403086ce835b108c2128ed0806f015401b81cf00aa06b401b41cf839e062a0d6c42d0359073e00881aa823f0d945ea403780aa00dc2b881cf006e01542b884c1088e047c1798c091716304433a836113fa0b9c45581cd034a2a0c06082fb1201047e02a80370ae2047c0e7c47f0316001c4b081731eaa298208fc055006e15c41af8675039e058c18c848516ce047c7ab818b000e05cc21284650636164c03141cf80aa00dc2b883610591047e11885710982111c1738445084611a40b98171008e07e440081cf0572047c13586d909210d8670f84231c2d0d7e0b1847908b6113c7088e23000e018402f88cb07c60742179c0370ae238d402a403785e62e2c06180bb018e27f4541803700aa031c06189fd01762a0c028847f0316300c3d78315075a))) (q (ReplayFast.packedGroup 6 0xa4c06ec14f1e1e093c10b82a31ba902fe14982d5083502a60d288aa8053194c6af4005800a00a47188223110a38fc6b68653075d01960828d9a800b00140798730809b0b6c3354005809a183420b8005052a03745b3871313ba287423983e907e60fdc2d6847500ca13cc10a8217042635fc38383a50572385c22c8cc10e6616ac2ab851f09320a144e68782800b03cc39980050ef21f143d687c10f22101c09a84c904fe193c0894005817e00fc399804d0c1a30cc04c800507fe168426481130a4216ec38186870152024440b4113809a183439981a51afe164c1e88e2302261dec50e86c516fa2d140c88af482270ebc02640f3809a0a5c26a856b0c1a36bc2d683fb1b6216642398e4909e5037630682950aee164c2cc82171cc1024609b8090817f1b843f640a98b421a1c05487d70f960a2c09b8f0481531a1c4298c0c810730d4380407f86de0ffc3534067899a100c2dd40618a42149c05440298052251c01487690ece242c02682d51bae20c405f88f9050222bc0d2829d10f2096c151806116f500a601487eb005224242d08029009a25043b2876305aa375c417807f11ee0a0403388b91159019e140894100ce2f0c429868d0d1e19a4336864911323b8449480a5014e24d443b836702f63ae475a402981061f74041804d05aa168439387290fd2375c30387cb0fa600a43f28d0f0fb60a0412d8ec880531fa430384c901ba1f4c6b68dbb0052096c03f87da81bb035c0788dc5013102a645f80988107020c02682d5015220743a487471bad02a609a804d05aa101c0548297156e16d4083814f07d602d446a801701621cdc3ae874304fe08b2054c04d010620b4303807f0151033613f88b88107020c02689070992181c05f88e3019a02640788d6d10b236ec252825b05462fa2066c58904b6216205fc07f0099020e2d0804d0286020c03f80a911ea22ac429868b0cf6090400240a9809a0b5420384c91d621c2c14e82a30dd6001424585110a2a13841aa85fb0bf20eec1db8c9b07d20fdc6688cd70696030c6b283de810716842ff860700ce0e6447a88530d1619ec120887480ff0a8c1cc407b8a42149c4498098809b01343bc804d0fba01343f58083009a1f2c14b858b0fae069403f807b0fb5020e02680830ef102461428f04810701343f6804d0fba01343f587e90c0e1f5c1428ec904ca1f4a026c04d0f8a0a8c041408f816a05441dc814e8107013404187b10f821f0c3c18607052e277455c87ad011e2e5c3cd4083809a1ec43e087c30f36181c040c28511710136026890b128e22bc0d2815310620a5c2c5807f11f201ee15189dc809b013418a809b099a136c03d890712121d243a3860700a602640a9881d1bae03cc68e80391496099442c407b809a1684151807b128202045a8407b826a0c5426d84cd00f6368c386863f1bba04745f6407b8c0e08dc14b89dd15723bac0478067034a09fc5ca404d882e01ec48389090e92240c3a384c90c0e014c04c83710812054c40e8297009901ee2d0807b12822d44151808193ba2ae447b80a5016a22b45e1893510a609fc2738d590d1901ee0a980810546020a026cdd7014203cc161882900f60e4c1d483970442053c05f804c8107054c04187510132214404887610eba08dc6eb8db1105102462d08135080e132475787090e161b2c375809104fa0a5c38788088123018404884a51b761dbc5228b9a812327745b3882109c2122428840838b42181c3b0875d046e375c4ee8db11dd620a449c806719a6020c42940818b42249c3a6874f104e181c7578dd70ea21c2404c86cb054635444ee82bf11d639fc487407f84ba09fc5bd407b88120b02036c56511c901a60d2867880cb044c5b340618ef611ea022c6030089017e7988f0680bb18042de405b8b4609d2029c52700a500b62b7802c80ab14b4292836f07820aa46bd402d98d6042c0274029849200b2013c0270051014e71b8cd280a3168c441404f842a092a022c4c705d500d61438346805b0ffc65d402b87860452013c027036e06d45314029973a28f40dd8af6804f2cdc0dc8a2c804b009c000802908962e44012805b164e02ec1b94025800200a42258b91004a0004500852b004e00044d889af0052115415c4025800228040138a87008a305c0168c0f00a207340128c0705d212b4249802a804b00040138045182e00d401480c714b6026c0128845108620f41b3883e805b0144000802908aa32d41708619172202040e6802d180e0cfc015815d08d500b604082e1005211540288001018e0bc452d8bff005a3b7c3118035036a026c59380cd02e6011c568404583b6009e0008b65004e303c0008a010336014c01a8029008a1fdc5c880c1180e0ba401580bb0c46296c34c81b501360ec41948b26808b0004500819b08de014c0148a87008a301c174802b0c4214c441a8b9118ae032a022c0010052031c52d807f008a0004500819b00a600a40f484570cc20b847778633064e02ac19e836c804f000401a802908aa009c3fb8b910176296c0da8b2702e6011c06e4027805211540008b6514022a1c0278c17004e301c20f833f03a6014c00080291c1a19843138633005602ac172808100fe2ffc5c8853514b5009e000841f000200a401a80c714b6009c03f81d300a6383433086270c6602a4032404f80521154646804f1886) (q (ReplayFast.packedGroup 6 0x1f2c16c87ee84bf097c1298774836b08d40a981b483b322ac47a81d910e909de0998e9484eb167c6ad85e511ea1394448426b902e20240ec87f8842b0854484426393a2062212dcec5053509265aa89e3033a2b9a10fc21f11b2094c47b4245964a31741ce42418aba1662057c0d901a602ba11bc5b113d908be2b683d11d8108b61e48283050e2242107c20f103a083c44b828b11c508a614582531115089e0c889d884472cd45f4819d1429084e1e482130506225a03ec07d11ad08863ed87ef0fba1f2c12982d8843f09847374217874a3a0a10acd9f121901563c887c3046a0152107c20f102e0a14448420f8502083a109c28d079108463f687e90c061fba0fbc9070c0e242202ac7c10f8e01543d641f3869a0d3c16d89e883d31e643c141df8fae13943f441db800203420eccebd051a19f46ad406d9096215403687d2839f37dc3fc403f807e1f020e2c7eb0fde18143f441bd8fd61fb430387e8836b20bc409883283631b7442788df091a23320d4c40d1d41069e01e803b01b101861ea806081db36a4000406180c203b20cdc431086e13c43d5417d82ce0584057417b98da19aa0aec10719ae0574083814f05aa0f2a0b6c0070026019a0aec1670856058421e8555015d056e0838293021a143c769837c817f0a4c05f81ea82b3045400041558aa21c8c26080d8828300146d34137800a36ca08ec0050c3902e61ef80b8822b001410f4113800a098a081c603114d01162a6804481fb32dc1a840f38ad20aca06ec0050e550366002822e815f001411440ab800a089a048c00504f500ce002803280ff00146a74077800a0f8a033c40f01e9018630788a880bf12fc32c405d8c26388a02dc00502f9015614685e6800317fc000400584f20012029c40d012a112c4eb81ab1c4a024c19c842500121e34165404f8cd218f2022c2c50e4500be0838e70805b0a341c8402b947e06ec57d40058056242c01587ed005a23e4002894b009e250a016c02b005e1f143f680051296250c0168044805f00ac3f68943000a252c017804580c60112017c02b000a252c4a187ed005e23e4027c8af009b0a0c2b385a309ca017a022c051115d00be01587ed01e61b82015c0050056243402685a1000a00ac4a287ef005e018c75787030d0e011402780911161013e05f8832805f00ac00287ef128a01343b5876d0a9600b449f836f005e17fc67282d500ee039c48f88fb1066040c1478413026a101c3b5876d11621dfc11681f703e6148449b83031d9e02bc1db857f069900be47d87ef0b423abc3818687005d013601580050f8e1fbc10e802b000a1fbc09a894509921f1c2d0876b0eda013403189491d5e014c381870b01321a1c33488b10efe3c1413b889904fa0f240ef892d01623984414404d805600143e387ef080e25142d084c9009a3ac42dd852101e617fc67685930efe1dc447d87550eb2388c12c8b3e809b00143f787030d0e03cc022c8fb005f214c458402b805e0014015882d120e1fa4144803f0f8201144a080631c96017438a806118ee013a022c02b005e00fc3e08907105a04dc14487e90eb61d7c2cf84110a9600b449c88f506de159c08182d501ce01142ff805500ee246c1e0804d0e2a1c5c38d8cc300fe0e7c324809100b60b3c16882d31dc2069c0d480ab0c6218cc183842100cd013649c836f009901de6b68cd1044633b2026c59f120e20b414488f50ace17a427083d5080e1d743b08411115606943ff81f312660c0c0578dad05ba0d4c2bf804c80ab1c0c3438091115501163f489070ace101c09b82890eb6167c2088c7101fa1c5431d8cc318ee01fc02d8da31d7e069c0d481b900aa0504797891a805700bc30180d900ee00ac3ee881d114e1c0c38886ed112d00ae301802b0f961fac2648e4b0e2a31dc02282cd00c21f82015c60300a2229c38187110056392c456402b8c06229c381871118e2101c41788170056343c04c402b8c0600ac24587f881b3180c0178077005a03643ee881d11c631e445340d98a9602641ff860301b21f2c3ed8c791d61036630188a70e061c4408a4077805e1cc401780770f961f5c3768689012101de30180510e6500be03b802f000a241c3f480dd0eba1d846724077805e20ac04c80d90c0601dc3ee88971212229c2728afd0e0501de1ff86031d62180c38187090e221b2c6a08115115a1cdc39c80770ac6161444e40d9805e036408e86030fba238c4538c730225047606c882b01320ffc3018685022b35046388890809f368c493402f805e1f043f48907000a013c06ec94100c6158c3be88aa809f241c3f48135000a22ac0d2828700b61a2c33d804f01e623d475e8754809f22ac4838135009e217c2f7404f920e04d4455858b034a0a1c3be885f16f6158447a811d0222013c35c402f805e03743ee41138c061bd444b40dd8c06229c38586eb0e061c4406e89091436139444b40dd8992180c2cf82a3112e139437a85e10bca1444471856104fa121c0888245049500be06e814303f200bc30188a700a21c0c3888c71115a22446a48243114503760a181f901ba00be0aa864b03621f5c26486031a8213940d282870e2a1c64764866718ee19b40df81bd059a0764228802f1a69037630188a700a21c0c091871118e22244088856f01b903ce2b7811101e500b61ea8c7d005a088c14f867081e7) (ReplayFast.packedGroup 6 0x37e04c8125028e037c68e8695152a142c42d414781321de4071879b151a2a540e48a6681d317b40e286910469021e007829d00ae00cc2ff8005001a32843e789c5008202443d78807079e0214721808b0816030c1428187025a326c1dc85b31982170c27a8ecf0cae17b471c899f02d6071a019c00f000a003414e82a3028e163c32f8ca100661f3c4e2804101d202443d783870b86021c2d9857307dd015e02b81510b8602420a8c095053a0544712816302d6015c00281ab0b16024c04885cf0f1a0ff430d8d21039d058e1da83b30496005c1f7895c82a30a7402b8095002e001404885cf0b8638940d586e90012024c0b1815107f9058e424897912de07f44bb415187de25b202bc01701220a8c02b840b020312fc2e9405789f2001430d81aa809f1e9c0ba401782a2136c09385cd054613140278da9002e19c40bd80570b1e13e40e281650429015e14e84db009e005c0bd85cd054619c46d58da902a2049c00281f5188e1e5c1c7820d01320714071809b00ae05ac50c4017800a36ac0f884db009e36a40a881270b9a17442e282a302f6163c27c829d02c6005c0b68184802f003c26d85cd009e00146d581f102f60a7409384f901ae0a8c2c78da902a21314006808d002e040410a41858f4e061404d82210fa506165218a4903f628aa0b1c3a308320ed40b187a7025a026c061895e82f700145848e8d1b2d05b601984fe809f136c6d4804e82731de411a8112809f04e402784db024e1734151849b02360a7432b816d051904e60028de3009e054426d81270b9a0a8c6d581f10f4e163c27c813901f2328414e809b1a1a0bdc02b417584be038c54a416d836a07120b2c0d70203026c08041398f961f743bc87db03c20a0412a829d1745040609a8ddd0c7a19a40df80db834a38e2027c4db1b56059400280db03e2013a06dc0051221013e0a884db1b5600146f18139013614cc09384c5009e238c3d8890d10b22414080816b0382199433b86cd112d013e0a884db1b5600146f18139013614cc20c81270ba217142628135009e07840b687c710f6036c0b58a8f12ee13fc512404f81361eb442a80db02d6377402781c082db32e411f868d0f2219a415841398a66049c00287dd0fde005c3e9813902d607c43ed81e105060a7458041658a66049c00280d10fd21f743bc87ef19061f6c6f680a5052a1f5a0b1c417076616540e2415189b636ac00287e102a208c40f889271b520a7409385cd0546240c496811303c208fc566860505061edc2828929177215fc767415189b636a43f085cd0546126c49388eb125a044c3028929023732c4173859319da0e841d183a503a10466282833f039a2292062c11b157d007e01d8ea680372ca460e81b7172500360628119024e1d1c007843d0872059400f800d003610ac0b3829d030a1d0c0f088fd0e6d046604880c58e7a05440b2816702ea10e40b0842b02c6031408c8aff036e135c7234163801e059c21e843902c2007c006801b02c610ac0b684af030a1d04119823882a305440bac73d054205840b38001164e2edc0fd892e82a305443a3416d82ca059c0b18baf16d62d2c0e1873482a31cf40b2816102ce031408c8aff036e391c00082730b8e2c9208cc0c50e7a058413684ae818b1cf40b2816102ce2dac57681fb16f101f603e88da80e30fa46e14015802a01c4062812481df003c07783d50e7a183c09381510a760aec44383bf04c63c9442582a511ae05b40968c9b023204144ea88dd04b6378427281750e0a0a9c4f4857082eb27845a9819d15c905b600780ef07aa1cf4307812702a214ec15282bb00f20a6c2d2856b02f638fa0a8c00f01de183c0938887054a09f41ea875311ae1cf46378c87024a3a245f8880f01fe0ee4082849500f2032401189d50ca623241888d610fb2234c1e681330ce503be46b812701de232403c87d903b60466093860b004903be08c88d909120b8409380ef03b61f62077c40d01dd046646787d906ba049c0ed8cdb1186221c1ec88ba81df049c3058c3b07ae0e0a062c00f002205b200ec141023a3c5c0b94017837a14cc0e2400f8e5203140078017081604643b68563087e1d243be8738802f003c00e80ef103e005a077c43f086e10a426e8bc10ed21ca43a784cd013623c45324017802e0ab40a88912818b00743b2400f8e52063c007802181220002007c18f0ed200743b280c5013210ec2148555001e00840cd800501f61cfc0ba8cef01c61aec54d80ef0e1206ec166419b831e1da400e8765018a10ec2148555086e1d8426b8c12831f063c2758533031d00760cd8297178210dc21484d9001e05cc126801d19d10a5e00b843708620d9c3d584f1052e103408c4297802e0d9c21b82af055610a426b80bb0669066e0cd80c11425007614e801c849b10dc214809109ba007621b801d035e15c2085c10b0ca21a94127419183222d720adc10b079e0dc440d8579085e32dc205831f050a336c0ad8d7319b202f412684f513de26b443683cd129e22ac49980a71059074e4eb8570838f071c56e81cd14d5071e0e981c714d90a1665b829d050905a604f830d08bd03960b48a0918b6039214ac4e5034a35041438ce2851f12fc029428d97ca073c1308b50850b042c66c83cf01d21d4c2b9427f81f20e7213dcbe708aa32a213cc2871705097e3ee87db04be)))) (q (q (ReplayFast.packedGroup 6 0x1d403c80c90186000c0248571012a012c0df8337081238bc165405380a61234245891c8097000c06180c900920cec2b88095017a01e405c877b069d01260078e1f0846385c0618023054201d40b080b10006389c52681650216083a011c0790192030c00180490096008c26081bf0002129452f8861181d014e46289408097127c00182a50186112c000807e8093032405e80790186000c29f804905ce012c26c8d5518b212d41a780b91bbd012e007800300f201d4064804905ce0f54061804b04f632a420684330476359444783f107da0194666404b800601e4064804907aa0a9405e80c30b26166471f83bb17e209c40258df119ae102441281828097323c1ea85990776012c1fc81490535012e007859300f20f542cc8bf104e20b9c1a0833309ae090421c84b701ce04f2024c53f0186008e00080e08027032406181bf066e10246f74003801e001400b82a3001a146400980270186032403c8075017a008c1ea8049009606fc0018def08b210241778ca9066e24942b683ed020a0ef2025c2a3000a024409385cd0576146c2c740498546001428c8013004e008c1ea8079002e164c2cc8bf104e206fc2e68090804f04e402e8223004e067c0d089f4804f33dc58c4023801e004c0028519001a0a8c14e807900ea02f425280b10122049c0b58b31166a358c5394013801e001400682a3002e0a7409880270026030c064807900ea02f40df85dd0046012400c86df1ad233ac0484049801e001400680dd1249008e00783bb020a023420489248027009c09880050a320a8c00b829d1936049403e8013076a04140838109004617dc031840d19d6195c02f85568047003c002800d07ee0fec2ee86c90182012401184bf012d004e002829d002e0a8c28c8131004e01f40928c9b19a204b41d183cf0026012c34f86c88097005c00285f700c6014c6758c5f0a3e092c10f4013804e33442528005053a005c1518519026201f40928c9b00260064069824b030e012c2fb88e7032e26e2025cc4b0096065c28f408d8bba0cd42fb8d69033501f600781251936003406383051bc2005412b8105049633440c384a501ca087c4f989b90a16235a013c00f000a003400b83d50ea6009c061838b020a04b2013c01701ba04c41518017004e0fdc2ee86c91e5a03242bf812504e23b3a013c00f002e0a8c09881bd1d0a06ec1ea8753053a0014006808d0a32078c04e807d09ea05ac0e08337012a0c342ab8027016e07540e58a6c83831d4c0028519019203046b9818713ae071c01341bd87aa10b41858f2d03860cda0ddc3d5000a00341518017081a06ec2e181bd085a0c2c0e08f2d08be070e2bf866a8383003c06180a10d5906f600780170546001400681bb0a8615041ea87530576061c093816b081a0a742ad808d0a3231a44eb8ca7054e08bc4ea81bd0b5606fc092812d0c36041405b838b0a3e155c01382531006071c44a41bf818609420dec63704e23a220ddc00f081a0f542e985930b2a16a42bf8ca708b201c2098c00f000a003415180170122173426884d302620244225812702d60a742ad80050a3238e40dd81eb02a2195c0d28aee83770a74048855b024e05ac0028519043e08541168b0e836b1b24377419b99d6018a0cbc21f0bd9064e1dc83a91a49063e0fc80d0830b07e4122418386e22f9c08b845d1b9a0e1413483b30cd505ee5078ecf01f105de1d183b30b2905b60b68b8103f62dd20b6c20904062da209cc2490272065c113413993ea064c58c411585420a7400080e1022a112c43f407f85420a7403f811586e62c9a070c183164d01fe14e887e802f01fc151800502da32bc2c9811508ce038404880171e921c8c2f58098802f005c49484cb1281038603f82a3000a05b46578593012236a428c813880ff3c8c0b6401782da3c8c0bb811502da005c0bd85ff000a05d403f8caf09be049468e859301c208d20bdcf4902d905d60ba817b175208145f5417b82ea082c0fe8bc682ef04540b6801705462fb40bb8c2f044a086c56c81fd179105de10581ff15b205dc5e4417595ae2ad40ff8ac082db00cc08a407d800a01f2019c16d0066005c00280910f2e1ebc15181f50c2a07bc28e80e10ba6102c3e7829d01860834092857319da03a20b6c033000a34ac019801705460a742ab800502da05d40f78dcb021a195a0bac29d0546005c048817518fe3d6c640416d853a00140b64175853a05920b6c615021a02440b2c55b0cad015e02b8a8c82c705d457c4057953206e450c4033802e015c019879d0a3e07ec0fe81ff02c6024400b851f053a155c119800502ca09b40b6854302eb2ce40dc8a2e82db003c14e8017000a00340b68a9901f20aec046820e82db06e450c80f9057623d426588e082cb003c2ad8557001a2bd45118a8d15f2166c2a18af101f20c7415d808d11c2205414488ec82c7005c02b803305461e7428f81fb146207fc0fe829d0aae00140a8826d15ea288c5468af90b362bc418e81630ab2156c4948261155d058e511801715ea166c578831d0122005c57a82a314621534493850709fa2bcc326802682a305442ad821482a307dc4854087810e08041038b07036e2da2043c6c1036e2a9c0fd8aa48067021c27c829d002e015c01980910ab602ec06380c3152e049407485430132037c0b587d301c6216443d86b91081) (q (ReplayFast.packedGroup 6 0x6e6d4829d00460a8c093800502de005c00180bb018e38940268377004e035403485cd0b86337c27a86570036073c0b58b3114e22bbc08c8b2e80d3013401380d31c4a02ec001800502de36a414e80230546049c10681cf01d205ac65581470d2a0262013c04d06ee389406380c30006005c06e800502de36a401182a3024e01a407c80cf1a1a009c2c7803b01b60852013c00501f200342e68385071214f42a68d17154612941f6830b004e27bc0e78b5104c226e2034ce25018e030c05d8003000a05bc6d4829d00460a8c0378126809b389400b809f0142031c06180bb000600140b78da9053a008c00682a3024e0134034806f89f2197c54b81cf0b9a03a40b58cab01bd01a60028017013e0034050804d000603740b78da90546049c0fa81ef0c2a10bc2d3820d0ba6046c0744023800a00340118017053a00c6050802a80470a742c58005053a01a4037812700461734018803b82da2ba457c81ff15d500c6002829d00d20a8c299806f024e008c2e6858f00ae00bc0d280030d6e38e2017c5cd000a00341518017042a1344269805902f5008e002829d00d201bc093879d0a3e07ec0ff8163000a0a74034806f0f3a155c011812700ae00bc1368073053a150c0a8402f800a0a740868a0d00d21e7428f81fb028600345118af115ea01d41bc8385006200bc34e80f5060200ec4e7812102ad01d60028073800603e202bc4f90b9a1e7428f808703fa015a037c127000a1304791871d1bc6315428c87230e3e05d404c81b90e4a038c20e4069821a07ac0f7402d80ba000c351806900de1fb410887e9005a1f72037c02100db050c1cd8051025101a602e814300061cca02ec01f0fde1fb410887e90fba1f5c016c02d050e35041ed8f08805b13a4758401f8042044c016894b106622c44a2801f011e01a427a83cd021e1d645b0402d8226000c02e87c50f061e6c3e08069020600b43d640678b3e09d438a8cc318ee3c1c081890680bb044c02e88790ff2210443a8069020600b442a405d80ba0964033806d03b2224402888e280db044c034882d1012014440e4069852604446f68c811d16030405d862b0ade2f9c51b405d80ba019e4a188af00a2242a02ec11300ba09ac0ec81030e061c4413a827d011e13d41e68bd680bb2f6c4978611179a34642b7865700ba04446f68c810142093c30f80c117ce18aa007c00f035100be007802e80c3003c1c5405d801e206202cc00f194d013600780668067003c6eb402b801e02c2014c00f01d5009e007844080470a8c4aa8a31036e00aa00fc27d1172243200ac78b0f6a12343c940038006016400a801f10aa0aec66d85ec803f000c02c8841002a1f4c076800310ea21ec0268858802b000c02c88750fa6008c04c8841002a007c431802710ee00a442a8cdb017e21ec0ee85128053003c02c800300461f4c04c8841002a007c01388770e5e08c4036802905aa09f414580b10ff100a604c823110ee01b400288751b76129443188410a2621ec3058c0e804f003c001872f0c1e0184077818f0b4a38fc4428028803f000c397887507a601e474e8d1b19a2049410b88550ff2035c00f886b1b7e0da448c401f82660a2c07f8401014e139c37e834504ee219c1ca864506fe064a00ac00f00060164420872f10ea1f4c0118355002a0f4c03c8e9d1a3633440398d15024a085c17c88550ff2041400f806f0982220414580fb071636fc0b4800500c221ac2258d5309ce01fc5fa4015800621d44208863002a0d6c4358415004e21ec3058859051e06946d48b90804f000c02e4023801e01640018cb701de009c403802300d203f4405800f06e2063c0ed85ff006617b42a180f30dce37c40bb8ced0b260bb43ab406999b6125c3fc885910822154034887680bb017443a405980b2000c3aa87d310ea21ec420805d80a2216202cc003012201641cc813f0549016600185ff0542183402c82990fa621d443c88410ff2020442c4059800608ac681810710ee05741f5814f001a01640368870804f059c0b0800d01e202aa011c0030fa50056431886706ba21d2001c003004600541ea8c3d0ea6326c0928187004e18a2024c42b1d21009e1fa8f44802b00540018000802b008c001801505aa009c02e8e290c51009e0118003004e012403a89ed0342138a03ac049004e008c00181a3033e274a024c0270046130402440278046000c013805f86362d72013c0270542008c00a81251936000c02f806597a6019458f405f84323c342424027802a0b540118003004e05cc22d8c0f002a008c01384c105aa05cc22d80499c56014a00ac0150046000c28c802705420124271816b00be2f4c032c19d13f5017e28c805f036100560078023000600940928c9b054205bc006801500ca0c141c58257020a092c6688187094a014c02540658006008c00a812502de1f3c1e78d73030e087c11b405f804604940018e9d1c56345468d836b0b36061407788d7108e136c468848b13e62044114823c8093129474e8e6b195e000c0e98caf000632542e3818501dd008e00180c3019201e4011804900ca017c24f80530c1e2f9c70b806380c6067c402406395c20664586405f893e018c02f40658092008c03c84a50c1e09ea031c49f14a6012c70a8e1717ce10340ad888f03660d0a02fc4db0936183c32a8e1700972f4c0c88b1e8093) (ReplayFast.packedGroup 6 0x2ec00b801f17ce195401180650089007e32084ab08a6073c5a8814504ca1e0a00bc0bb018605340a783fb07520ee41dd85fd0b3a0bfc23b803109b602e427640078c1a0a842ad8009054615c426d8049022e2f9c32a82c90076043414c8017005606240038063003e00fc0a0884a807715c42ad8be70caa0b2401cc0030047008c0e7402f8c1a0a842ad8009054600bc2b884db17ce0c24047865501660b240c58063008900be15080bb005e013c724402f85460a84004860d018602ec3ea855b000600e426d80491d6a0184095802f015e1e3a01cc1cf004618a4708857c805312ac010c629025d007e024812b1a662e9c72f8d4b005204da00ec5ff008100565308d54801714242818c1080130024001800b0546001400a87d30ef21fb402b84c90fd609942458bd5129a39ac5e94015800a0024001800b02c20a8415185ff002a00ac00f8021008e0a644e4879b0f8a1eb406687b0802b001400480030016389c15082a3008a1ccc02b89650992008c00a8b05009a25347358864802b2e2c5f98c090396060460840098006002c71382a1054617fc26d8009002a183400e826f008a008c3db8779013629544bf8c08803b002c26d8003093201145a8826517a9005600584db0006001400a8499003a0874399803380a2130a00ec7d70f961fbc0ef8291149a30845308638802b002c26d826f0f3607a45f9400985460a840b0802b007a011c4e480030bfe002414c803a8013000c00582a305420584015803d008e389c26d89c904de00240f28e470f61002615182a102c200ac01e80470016136c4e480030f5a09bc3e08009098217fc02c809900aa00cc00a845b195e007408e83f9029a1aa405a8435062500561dd8dc10b2e0054604401d88b632bc08e8039094610bc00e40398006327c35485e3007500ce15084c10016136c0b0802b007a011c00182a31c4e010c4e487c104de01540bc8a4d0832053c05a80c107ba0f7c17d80330072116c3a540558752053c0a580b501820fec1ee83df05f601541e8859c80b323041c940578c1a00b202ac3a707a23b9a027c14f07f234c2026c4611e89010606887d8805f02bc017403f83f20cc201cc231042500d60a180548037006c048400d82fa0032019cd9b05ad00be198824503da2c92010c161007a00aa00bc0ad002d007e005814300b9005e04f813b1d6d00160028943002e23d401087e9080e241c2d0813500aa050c01789451bda090c00f88ab014a24cc01a8926805f005c47a829900a900860028020802f1fa4118800512861d7400187c1007e00840178017124e136c24c809b14aa00e4015803304fa048c0338944807300e4020811f13f900be0028943000600fc01087c102a61d74048801f0066241c6448941010614a403d88d6800b015400287e9009e251401780170526048c48388f5026a000442f4005800a013202ac003007d013e0178927002e182c48388ab034a1fa404d8001004a2e443ca8a5a805f00bc0fc89070fd2056409a8003000a00fc29981230526251442f88f4800b001448380030ab6251401f88ab0b16069413c402f881a013414e802e809b1fa42ad801b03b500be4838001054200946a78115011202a45c840278c1e19fa011cb51091600fa007c79110aa097443b400b805e006c00585d508ca387c012400b8542002c299816100360a942ff80030056011c01e89c90075002e017801b0016387c23285d50c160a840618e270045002e022802f001e121400d800b18aa011c231817308b6009a022c003039d009e0018b51007e122c02f400b824a002c3c7802f08c6003c022860b004d011609281550e6605fc00d804c805f003c24284c108c2378c0b98e1f008e00bc022404d93920152022c01b054a171c3078155003a13bc6d5804f05f601340228098809f006c152860f01320dac026804580a60112026c01b0ab602640978586808b0c6c035400f801e11840b980090366378c0238e1f160a002c260812519b601141498733009a075c0d287a4809b1de43c187c702b201b2022c01b02aa026466d884d054a17fc2e3811d008a195c2c34045824a336c6408ded04860fe406083411c660bec05c818d00760484062403b8f821f1c3bc87b100a21e6a007ccdb0036003c10d846510ba05cc31c800700ee00ec1238e6103ce1bc45268657031604444f7403b801e119470f802f8542009e00d8024801f389c00d85d50542003c6848c8119b6008e32b8a4c801f006c66d85d50c1e3424640800f000602140458639084a108c4bf84c1039e027c27886570542030c06382fb069e014c05c8c1a801f18e421180430036342464080231a7a13040b080a3001e031c0384023801614643c7400b83f205c46298c55084e002c022809903ea07e4629800902e2109442e8c5502de378c00d84c1035e05d438f81b905bd006e00d82a3000a005c06e80230982378c0da4023802e0374001801b1b520a740118005001a0a8c093804d00d2009c26884d3005e099c01d820d039e03a40b58cab02ee164c02c8ced01320ae4127804e8077317407c838101a637241d48572805f0a8c00b80dd00d2049c00280570b1e00ec07c802f1a1a036a034c44b0201013600b80dd0006006c6d4829d00460a8c09380050b9a009c04a81ab0dd20ce479680090b6e19bc6b4865f195603a2013c6570aad))) (q (ReplayFast.packedGroup 4 0x7400a8e33047a11b43e6807701b21e1427f401d801a011400780a105460a840048011003212bc5e680c30176003400b8003047a129464c878f0b02016a00cc007001a195a00bc003003d0046006800f01760a8415180071d16000c00485c7003d003600780bb01860a8415180071d1600246f6810f001a171c014400d800e003c05d82a1029a0fec1f58ded05463a2c004800d0bb606140188dab02820072007c2a10546001c7458003001200442e38019002e003c0f581850045003e15082a3000e3a2c00480030022171c0068019002e00ac2ff81a7001e133c0138628801f000c0028035025e003c5e640359bda029443d8859052a2102011c0070039005e00885c70b7e008c1648e6b094a1c147198647057a0dac00b802f015e016c5e280f7016e1f7a017c27f0f1d006615082a3000e3a2c00480030022171c2e485bf012a06cc2c580190126005c5678dc700ee1e3200bccbd00b60e743c740118ae2275c2c58e6b004620ea005c00b0675001e00482a10546183400380111cd6275a008c58b0ab6005c7128003107606cc5f380110316012c0e740178b1600e2003c60d0542156c00482a3000e031c060857109b62f9c1b3836b02be195416480171a5e129a00bc0351b76014c43b40078c1a0a842ad800300120a8c01780070186) (q (ReplayFast.packedGroup 3 0xe2ff82a3054200240018007001a183c005800f002215c425580bb08a60514002873310661f2c01987828023001c006860f005a136a007c143001e017426d400f8ae212ac06180bb1bda043c010400b8542162c006860f00060024151800b09b606cc25b84d71a661b9c65e80d9005d002e006860f000e00241518e250006073c00584f7032a11f2005c1cf000a26ac00584991352304400784cf0c5206b415c400f800a025405e80c903e60f32005c095001e004c064800b1075003e2678629035a318c65a836b019500360078e2505420a8c0038e8b0012003c06180bb001a004400b85c90b7e000c00c8bcd095e) (ReplayFast.packedGroup 1 0x18001000a001c00d800901860092004c01b0fe5001e713801b006e0016001844b0036009406180048003006c000400580060004012849f078d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23204 : (runProg 6 (evenMask 217) (s23204,get4 s23204 0) p23204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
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
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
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
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h48 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u24 := (R u88 Z1201 88)
  have u96 := (R (R u88 (R (R (R Z1249 u84 84) u86 86) u87 87) 88) u120 120)
  have u72 := (R (R u88 (R (R (R Z1250 u84 84) u86 86) u87 87) 88) u120 120)
  have u32 := (R u96 Z1625 96)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u8 := (R u72 Z353 72)
  have good : Claims4 f s23204 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5222 u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1315,(R Z6855 u30 30),Z1315,Z1315⟩,⟨(R u45 Z2336 45),(R Z7782 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3265⟩,⟨⟨(R u1 Z206 1),(R Z5509 u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1584,(R Z7140 u30 30),Z1584,Z1584⟩,(R u113 Z2616 113),Z3582⟩,⟨⟨(R u43 Z522 43),(R (R Z5721 u93 93) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1889,Z7436,Z1889,Z1889⟩,Z2845,Z3868⟩,⟨⟨Z959,Z6350,Z959,Z959⟩,⟨Z2178,(R Z7595 u92 92),Z2178,Z2178⟩,Z3067,Z4924⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5280 u48 48) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1351,Z6915,Z1351,Z1351⟩,⟨(R u49 Z2505 49),Z7812,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3351⟩,⟨⟨(R u72 Z286 72),(R (R Z5562 u87 87) u120 120),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u96 (R u88 Z1660 88) 96),(R Z7206 u30 30),(R u96 (R u88 Z1660 88) 96),(R u96 (R u88 Z1660 88) 96)⟩,(R (R Z2676 u84 84) u120 120),Z3641⟩,⟨⟨(R u16 Z582 16),(R Z5811 u120 120),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1972,(R Z7457 u30 30),Z1972,Z1972⟩,Z2946,Z4076⟩,⟨⟨Z1005,(R Z6574 u30 30),Z1005,Z1005⟩,⟨(R u107 Z2226 107),(R (R Z7688 u30 30) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u45 Z3115 45),(R Z4980 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5335 u48 48) u84 84) u87 87) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1385,(R Z6983 u30 30),Z1385,Z1385⟩,(R u113 Z2521 113),Z3458⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z5596,(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1774,(R Z7253 u92 92),Z1774,Z1774⟩,(R u113 Z2726 113),Z3716⟩,⟨⟨(R Z696 u30 30),(R (R (R Z5863 u48 48) u112 112) u120 120),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z2017,(R Z7492 u30 30),Z2017,Z2017⟩,Z2983,(R Z4470 u93 93)⟩,⟨⟨(R (R (R u22 Z1121 22) u24 24) u30 30),Z6725,(R (R (R u22 Z1121 22) u24 24) u30 30),(R (R (R u22 Z1121 22) u24 24) u30 30)⟩,⟨(R u43 Z2244 43),Z7723,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3189,(R (R (R Z5047 u48 48) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5382 u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1428,Z7026,Z1428,Z1428⟩,(R u113 Z2555 113),Z3505⟩,⟨⟨Z477,(R Z5655 u93 93),Z477,Z477⟩,⟨Z1837,(R Z7402 u30 30),Z1837,Z1837⟩,Z2787,Z3818⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6112,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z2074 u8 8) u48 48),(R Z7536 u30 30),(R (R Z2074 u8 8) u48 48),(R (R Z2074 u8 8) u48 48)⟩,Z2999,(R (R (R Z4696 u48 48) u112 112) u120 120)⟩,⟨⟨Z1255,Z6803,Z1255,Z1255⟩,⟨(R u45 Z2312 45),(R Z7745 u92 92),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3232,(R (R (R Z5167 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5230 u48 48) u87 87) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1322,Z6869,Z1322,Z1322⟩,⟨(R u109 Z2360 109),(R Z7787 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3291⟩,⟨⟨(R u65 Z226 65),(R (R Z5517 u87 87) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1588,Z7169,Z1588,Z1588⟩,Z2645,Z3591⟩,⟨⟨(R u107 Z547 107),(R (R (R Z5744 u48 48) u93 93) u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u109 Z1918 109),Z7442,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2852,Z3876⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R Z6414 u30 30),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z2201,(R Z7600 u30 30),Z2201,Z2201⟩,Z3075,(R Z4939 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5298 u48 48) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1355 u92 92),(R Z6937 u30 30),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2509 113),Z7829,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3359⟩,⟨⟨(R Z321 u8 8),(R Z5574 u87 87),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7218 u30 30),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2681,Z3665⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z5829 u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1982,Z7462,Z1982,Z1982⟩,Z2959,(R (R (R Z4172 u48 48) u78 78) u112 112)⟩,⟨⟨(R u22 Z1051 22),(R Z6586 u30 30),(R u22 Z1051 22),(R u22 Z1051 22)⟩,⟨(R u107 Z2230 107),(R Z7693 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3139 109),(R Z4991 u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5343 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1408 u92 92),(R Z6993 u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u49 Z2526 49),Z3465⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z5620 u48 48) u112 112),(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1780,(R Z7260 u30 30),Z1780,Z1780⟩,(R u22 Z2749 22),Z3739⟩,⟨⟨(R Z772 u80 80),(R (R Z5867 u48 48) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z2032,(R Z7512 u92 92),Z2032,Z2032⟩,Z2987,(R (R (R Z4536 u48 48) u93 93) u112 112)⟩,⟨⟨Z1162,(R Z6755 u30 30),Z1162,Z1162⟩,⟨(R u43 Z2252 43),Z7729,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3198,(R Z5052 u120 120)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z5393 u84 84) u120 120),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1435 u32 32),(R Z7044 u30 30),(R Z1435 u32 32),(R Z1435 u32 32)⟩,Z2575,Z3531⟩,⟨⟨Z489,(R (R Z5675 u48 48) u112 112),Z489,Z489⟩,⟨Z1856,Z7412,Z1856,Z1856⟩,Z2807,Z3826⟩,⟨⟨Z883,(R Z6136 u30 30),Z883,Z883⟩,⟨(R u72 Z2082 72),(R Z7578 u92 92),(R u72 Z2082 72),(R u72 Z2082 72)⟩,(R u107 Z3028 107),(R (R Z4704 u48 48) u112 112)⟩,⟨⟨Z1278,Z6812,Z1278,Z1278⟩,⟨(R u109 Z2316 109),(R Z7762 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3237,(R (R (R (R Z5183 u48 48) u78 78) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5244,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1332 u30 30),Z6873,(R Z1332 u30 30),(R Z1332 u30 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7791 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5527 u48 48) u87 87) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1592,(R Z7192 u92 92),Z1592,Z1592⟩,Z2649,Z3596⟩,⟨⟨(R u107 Z557 107),(R Z5792 u120 120),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u109 Z1931 109),(R Z7447 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2862 u24 24),Z3880⟩,⟨⟨Z991,Z6426,Z991,Z991⟩,⟨Z2205,(R Z7604 u30 30),Z2205,Z2205⟩,Z3092,(R (R (R Z4947 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5305 u48 48) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,Z6945,Z1360,Z1360⟩,(R u113 Z2513 113),Z3384⟩,⟨⟨(R u72 Z331 72),(R (R (R Z5580 u48 48) u87 87) u112 112),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1731,(R Z7239 u30 30),Z1731,Z1731⟩,(R u113 Z2708 113),Z3684⟩,⟨⟨Z618,(R (R Z5838 u48 48) u112 112),Z618,Z618⟩,⟨Z1990,Z7467,Z1990,Z1990⟩,Z2970,(R (R (R Z4295 u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z6600 u30 30),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨(R u107 Z2235 107),(R Z7701 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3169,(R (R (R Z5007 u48 48) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5352 u84 84) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1412,(R Z7003 u30 30),Z1412,Z1412⟩,(R u49 Z2531 49),Z3489⟩,⟨⟨(R u65 Z437 65),Z5630,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u43 Z1792 43),(R Z7264 u30 30),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2768,Z3769⟩,⟨⟨Z776,Z5978,Z776,Z776⟩,⟨Z2047,(R Z7526 u92 92),Z2047,Z2047⟩,Z2991,(R Z4636 u120 120)⟩,⟨⟨Z1166,(R Z6783 u92 92),Z1166,Z1166⟩,⟨(R u107 Z2276 107),(R (R Z7735 u30 30) u92 92),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3204,(R (R Z5081 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R (R Z5403 u48 48) u84 84) u112 112),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1488 u30 30),Z7074,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u49 Z2588 49),Z3566⟩,⟨⟨Z501,(R (R Z5693 u48 48) u112 112),Z501,Z501⟩,⟨Z1875,Z7416,Z1875,Z1875⟩,(R (R Z2835 u87 87) u120 120),Z3843⟩,⟨⟨(R (R Z931 u84 84) u86 86),Z6182,(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7584,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3037 107),(R (R Z4905 u78 78) u84 84)⟩,⟨⟨(R Z1302 u93 93),(R Z6843 u92 92),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 Z2322 109),(R Z7769 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3252,(R (R Z5194 u84 84) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5257,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,Z6902,Z1341,Z1341⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7796 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3320⟩,⟨⟨Z247,(R (R Z5539 u87 87) u93 93),Z247,Z247⟩,⟨Z1617,Z7198,Z1617,Z1617⟩,Z2654,Z3633⟩,⟨⟨Z573,(R (R Z5802 u48 48) u112 112),Z573,Z573⟩,⟨Z1956,(R Z7452 u92 92),Z1956,Z1956⟩,(R u113 Z2928 113),Z3884⟩,⟨⟨Z998,Z6442,Z998,Z998⟩,⟨(R u43 Z2216 43),Z7625,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z3103 u92 92),(R Z4973 u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5328 u84 84) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1371,(R Z6962 u30 30),Z1371,Z1371⟩,(R u113 Z2517 113),Z3418⟩,⟨⟨(R u72 Z380 72),(R Z5587 u93 93),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1768,Z7247,Z1768,Z1768⟩,(R u113 Z2718 113),Z3708⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5853 u48 48) u112 112) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1994,Z7484,Z1994,Z1994⟩,Z2975,(R (R (R Z4404 u48 48) u87 87) u112 112)⟩,⟨⟨(R u22 Z1105 22),Z6677,(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u107 Z2239 107),Z7706,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3182 u30 30),(R Z5032 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5368 u48 48) u84 84) u93 93) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1421,(R Z7007 u30 30),Z1421,Z1421⟩,(R u113 Z2551 113),Z3498⟩,⟨⟨Z466,(R (R Z5644 u48 48) u112 112),Z466,Z466⟩,⟨(R u107 Z1819 107),Z7289,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2783 u86 86) u120 120),Z3797⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z6066 u30 30),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z2052,(R Z7532 u30 30),Z2052,Z2052⟩,Z2995,(R (R Z4676 u48 48) u112 112)⟩,⟨⟨(R Z1170 u24 24),Z6792,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨(R u45 Z2300 45),(R (R Z7739 u30 30) u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3208,(R (R (R Z5122 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u72 Z185 72),(R (R (R Z5410 u48 48) u84 84) u112 112),(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u96 Z1558 96),(R Z7118 u92 92),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u113 Z2605 113),Z3574⟩,⟨⟨(R Z508 u78 78),(R (R Z5700 u48 48) u112 112),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1885,Z7421,Z1885,Z1885⟩,(R Z2839 u87 87),Z3859⟩,⟨⟨Z936,(R Z6310 u92 92),Z936,Z936⟩,⟨Z2155,(R (R Z7588 u30 30) u92 92),Z2155,Z2155⟩,(R u107 Z3045 107),(R (R (R Z4916 u48 48) u78 78) u112 112)⟩,⟨⟨Z1307,(R Z6850 u30 30),Z1307,Z1307⟩,⟨(R u109 Z2326 109),(R Z7775 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3261,(R (R (R Z5203 u48 48) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5223 u87 87),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1316,Z6857,Z1316,Z1316⟩,⟨(R u45 Z2337 45),(R Z7783 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3266⟩,⟨⟨(R u1 Z207 1),(R (R Z5510 u87 87) u93 93),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1585,(R Z7141 u30 30),Z1585,Z1585⟩,(R u113 Z2617 113),Z3585⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5727 u48 48) u93 93) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1890,Z7438,Z1890,Z1890⟩,Z2846,Z3873⟩,⟨⟨Z960,(R Z6366 u30 30),Z960,Z960⟩,⟨Z2180,(R Z7597 u30 30),Z2180,Z2180⟩,Z3070,(R (R Z4932 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5281 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1352,Z6933,Z1352,Z1352⟩,⟨(R u113 Z2506 113),Z7814,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3352⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R (R Z5567 u48 48) u87 87) u112 112),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u96 (R u88 Z1666 88) 96),Z7214,(R u96 (R u88 Z1666 88) 96),(R u96 (R u88 Z1666 88) 96)⟩,(R (R Z2677 u84 84) u120 120),Z3654⟩,⟨⟨(R u16 Z584 16),(R (R Z5818 u48 48) u112 112),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨Z1975,(R Z7458 u30 30),Z1975,Z1975⟩,Z2947,(R (R Z4102 u48 48) u112 112)⟩,⟨⟨Z1009,(R Z6580 u30 30),Z1009,Z1009⟩,⟨(R u107 Z2227 107),(R Z7689 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u45 Z3121 45),(R (R Z4986 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5336 u84 84) u87 87) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1397,Z6984,Z1397,Z1397⟩,Z2522,Z3460⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R (R (R Z5603 u48 48) u93 93) u112 112),(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1775,(R Z7255 u92 92),Z1775,Z1775⟩,Z2731,Z3719⟩,⟨⟨Z724,(R (R (R Z5864 u48 48) u112 112) u120 120),Z724,Z724⟩,⟨Z2020,Z7493,Z2020,Z2020⟩,Z2984,(R (R Z4494 u48 48) u112 112)⟩,⟨⟨Z1159,(R Z6739 u30 30),Z1159,Z1159⟩,⟨(R u43 Z2245 43),Z7725,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3191,(R (R Z5048 u48 48) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5385 u48 48) u84 84) u112 112),Z141,Z141⟩,⟨Z1429,Z7031,Z1429,Z1429⟩,(R u113 Z2556 113),Z3506⟩,⟨⟨Z478,(R (R (R Z5658 u48 48) u93 93) u112 112),Z478,Z478⟩,⟨Z1849,Z7405,Z1849,Z1849⟩,Z2795,Z3821⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6118,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z2075 u8 8) u48 48),(R Z7537 u30 30),(R (R Z2075 u8 8) u48 48),(R (R Z2075 u8 8) u48 48)⟩,(R u43 Z3005 43),(R (R Z4698 u48 48) u112 112)⟩,⟨⟨Z1267,Z6805,Z1267,Z1267⟩,⟨(R u109 Z2313 109),(R Z7746 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3234,(R (R (R Z5173 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5232 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1323,Z6870,Z1323,Z1323⟩,⟨(R u109 Z2361 109),(R Z7788 u30 30),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u96 Z3294 96)⟩,⟨⟨(R u65 Z227 65),(R Z5518 u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1589,Z7171,Z1589,Z1589⟩,Z2646,Z3593⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5745 u48 48) u93 93) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u109 Z1924 109),Z7443,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2854,Z3877⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R Z6416 u30 30),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z2202,(R Z7601 u30 30),Z2202,Z2202⟩,Z3077,(R Z4943 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5301,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1356 u92 92),Z6938,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2510 113),Z7838,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3373⟩,⟨⟨(R Z323 u8 8),(R (R (R (R Z5577 u48 48) u87 87) u112 112) u120 120),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7219,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2682 49),Z3671⟩,⟨⟨(R Z615 u92 92),(R (R Z5830 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1985,Z7463,Z1985,Z1985⟩,Z2962,(R (R Z4236 u48 48) u112 112)⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z6588 u30 30),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨(R u107 Z2232 107),(R Z7695 u92 92),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3143 109),Z4996⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5347 u48 48) u84 84) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1409 u92 92),(R Z6997 u92 92),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u49 Z2528 49),Z3471⟩,⟨⟨(R (R u72 Z401 72) u80 80),(R Z5621 u120 120),(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1781,(R Z7261 u30 30),Z1781,Z1781⟩,(R u22 Z2750 22),Z3756⟩,⟨⟨(R Z773 u80 80),(R (R Z5868 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z2043,(R Z7513 u30 30),Z2043,Z2043⟩,Z2988,(R (R Z4604 u48 48) u112 112)⟩,⟨⟨Z1163,Z6758,Z1163,Z1163⟩,⟨(R u107 Z2270 107),Z7732,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3201,(R (R (R Z5068 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨Z165,(R (R (R Z5398 u48 48) u84 84) u112 112),Z165,Z165⟩,⟨(R Z1436 u32 32),Z7068,(R Z1436 u32 32),(R Z1436 u32 32)⟩,(R u49 Z2576 49),Z3533⟩,⟨⟨Z495,(R (R Z5682 u48 48) u112 112),Z495,Z495⟩,⟨Z1862,(R Z7413 u92 92),Z1862,Z1862⟩,Z2809,Z3829⟩,⟨⟨(R u22 Z894 22),Z6138,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u72 Z2088 72),(R Z7579 u30 30),(R u72 Z2088 72),(R u72 Z2088 72)⟩,(R u107 Z3031 107),(R (R Z4706 u48 48) u112 112)⟩,⟨⟨Z1284,Z6833,Z1284,Z1284⟩,⟨(R u109 Z2317 109),(R Z7764 u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3238,(R (R (R Z5184 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5247 u93 93),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1338,Z6874,Z1338,Z1338⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7792 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3317⟩,⟨⟨(R u65 Z237 65),(R Z5529 u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u96 Z1604 96),(R Z7193 u30 30),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2650,Z3613⟩,⟨⟨(R u107 Z558 107),Z5793,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1939,(R Z7448 u92 92),Z1939,Z1939⟩,(R Z2865 u24 24),Z3881⟩,⟨⟨Z992,Z6430,Z992,Z992⟩,⟨Z2206,Z7606,Z2206,Z2206⟩,(R Z3100 u92 92),(R Z4949 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5306 u48 48) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1361,(R Z6950 u30 30),Z1361,Z1361⟩,(R u113 Z2514 113),Z3388⟩,⟨⟨(R u72 Z333 72),(R (R Z5581 u87 87) u120 120),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1754,Z7242,Z1754,Z1754⟩,(R u113 Z2712 113),Z3691⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1991,Z7474,Z1991,Z1991⟩,Z2971,(R (R (R Z4296 u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),Z6616,(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u107 Z2236 107),(R Z7702 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3179,(R Z5009 u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5357 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1415,(R Z7004 u30 30),Z1415,Z1415⟩,(R u49 Z2532 49),Z3491⟩,⟨⟨(R u65 Z440 65),(R (R Z5633 u48 48) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u43 Z1793 43),Z7269,(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2777,Z3773⟩,⟨⟨(R u16 Z778 16),(R Z5994 u30 30),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z2048,(R Z7528 u92 92),Z2048,Z2048⟩,Z2992,Z4644⟩,⟨⟨Z1167,(R Z6784 u30 30),Z1167,Z1167⟩,⟨(R u107 Z2277 107),(R (R Z7736 u30 30) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3205,(R (R (R (R Z5083 u48 48) u78 78) u84 84) u112 112)⟩⟩,⟨⟨⟨Z176,(R Z5405 u84 84),Z176,Z176⟩,⟨(R Z1489 u30 30),Z7081,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u113 Z2602 113),Z3569⟩,⟨⟨Z505,Z5697,Z505,Z505⟩,⟨Z1877,Z7418,Z1877,Z1877⟩,(R (R Z2836 u87 87) u120 120),Z3847⟩,⟨⟨(R (R Z932 u84 84) u86 86),Z6218,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7585,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3041 107),(R (R Z4907 u78 78) u87 87)⟩,⟨⟨Z1304,(R Z6844 u92 92),Z1304,Z1304⟩,⟨(R u109 Z2323 109),(R Z7772 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3255,(R Z5195 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5262 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1342,Z6906,Z1342,Z1342⟩,⟨(R u49 Z2490 49),Z7803,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3322⟩,⟨⟨(R u22 Z267 22),(R (R Z5541 u87 87) u93 93),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R (R Z1624 u87 87) u93 93),Z7200,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,Z2662,Z3635⟩,⟨⟨(R u16 Z576 16),(R (R (R Z5807 u48 48) u112 112) u120 120),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1959,(R Z7453 u30 30),Z1959,Z1959⟩,(R u113 Z2934 113),Z3885⟩,⟨⟨Z999,Z6446,Z999,Z999⟩,⟨(R u43 Z2222 43),Z7626,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R Z3104 u92 92),(R (R (R Z4974 u48 48) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5329 u84 84) u87 87) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1381,Z6963,Z1381,Z1381⟩,(R u113 Z2518 113),Z3452⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z5593 u48 48) u112 112),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1770,(R (R Z7248 u30 30) u92 92),Z1770,Z1770⟩,(R u113 Z2719 113),Z3710⟩,⟨⟨(R u109 Z659 109),(R (R Z5854 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1995,Z7485,Z1995,Z1995⟩,Z2976,Z4422⟩,⟨⟨(R u22 Z1114 22),Z6680,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨(R u107 Z2240 107),Z7708,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3183 u30 30),Z5034⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5369 u84 84) u93 93) u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1422,(R Z7008 u30 30),Z1422,Z1422⟩,(R u113 Z2552 113),Z3500⟩,⟨⟨Z471,(R (R Z5645 u48 48) u112 112),Z471,Z471⟩,⟨(R u107 Z1827 107),Z7292,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2784 u86 86) u120 120),Z3799⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z6068 u30 30),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z2055,(R Z7533 u30 30),Z2055,Z2055⟩,Z2996,(R (R (R Z4693 u48 48) u112 112) u120 120)⟩,⟨⟨(R Z1172 u24 24),(R Z6797 u30 30),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u45 Z2301 45),(R (R Z7740 u30 30) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3209,(R (R (R Z5133 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R (R Z5411 u48 48) u84 84) u112 112),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R Z7128 u30 30) u92 92),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,(R u113 Z2612 113),Z3575⟩,⟨⟨(R Z510 u78 78),(R (R Z5701 u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1886,Z7422,Z1886,Z1886⟩,Z2841,Z3860⟩,⟨⟨Z941,(R Z6314 u30 30),Z941,Z941⟩,⟨Z2175,(R Z7589 u92 92),Z2175,Z2175⟩,Z3052,(R Z4918 u78 78)⟩,⟨⟨Z1309,(R Z6851 u30 30),Z1309,Z1309⟩,⟨(R u109 Z2327 109),(R Z7776 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3262,(R (R Z5204 u84 84) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5224 u87 87) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1317,Z6858,Z1317,Z1317⟩,⟨(R u45 Z2338 45),(R Z7784 u30 30),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3269⟩,⟨⟨(R u65 Z221 65),(R Z5515 u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1586,(R Z7142 u30 30),Z1586,Z1586⟩,Z2626,Z3586⟩,⟨⟨(R u107 Z542 107),(R (R (R Z5738 u48 48) u93 93) u112 112),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u45 Z1892 45),Z7439,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2848,Z3874⟩,⟨⟨Z982,Z6406,Z982,Z982⟩,⟨Z2197,(R Z7598 u30 30),Z2197,Z2197⟩,Z3073,(R Z4933 u120 120)⟩⟩,⟨⟨⟨Z35,Z5282,Z35,Z35⟩,⟨Z1353,Z6935,Z1353,Z1353⟩,⟨(R u113 Z2507 113),Z7819,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3353⟩,⟨⟨Z300,(R (R Z5568 u87 87) u120 120),Z300,Z300⟩,⟨(R u96 (R (R Z1674 u80 80) u92 92) 96),Z7216,(R u96 (R (R Z1674 u80 80) u92 92) 96),(R u96 (R (R Z1674 u80 80) u92 92) 96)⟩,(R (R Z2679 u84 84) u120 120),Z3658⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z5823 u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1979,(R Z7459 u30 30),Z1979,Z1979⟩,Z2952,(R (R Z4104 u48 48) u112 112)⟩,⟨⟨(R u22 Z1044 22),(R Z6582 u30 30),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨(R u107 Z2228 107),(R Z7691 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3134 109),(R Z4987 u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5339 u84 84) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1401,Z6988,Z1401,Z1401⟩,(R u49 Z2523 49),Z3462⟩,⟨⟨(R u72 Z392 72),(R (R Z5604 u93 93) u120 120),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1777,(R Z7256 u92 92),Z1777,Z1777⟩,Z2734,Z3733⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5865 u48 48) u112 112) u120 120),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z2021,Z7497,Z2021,Z2021⟩,Z2985,(R (R Z4496 u48 48) u112 112)⟩,⟨⟨Z1160,Z6742,Z1160,Z1160⟩,⟨(R u43 Z2246 43),Z7726,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3193,(R (R Z5049 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z5387 u84 84),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1433,Z7033,Z1433,Z1433⟩,(R u113 Z2557 113),Z3527⟩,⟨⟨Z483,(R Z5660 u93 93),Z483,Z483⟩,⟨Z1850,Z7408,Z1850,Z1850⟩,Z2796,Z3823⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z6132 u92 92),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z2076,(R Z7538 u30 30),Z2076,Z2076⟩,(R u43 Z3009 43),(R (R Z4700 u48 48) u112 112)⟩,⟨⟨Z1275,(R Z6808 u92 92),Z1275,Z1275⟩,⟨(R u109 Z2314 109),(R Z7747 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3235,(R (R (R Z5178 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5234 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1327,Z6871,Z1327,Z1327⟩,⟨(R u109 Z2363 109),(R Z7789 u30 30),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u96 Z3297 96)⟩,⟨⟨(R u65 Z231 65),(R (R Z5521 u87 87) u93 93),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1590,Z7189,Z1590,Z1590⟩,Z2647,Z3594⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5746 u48 48) u93 93) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u109 Z1925 109),(R (R Z7444 u30 30) u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2857,Z3878⟩,⟨⟨(R Z986 u84 84),Z6418,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z2203,(R Z7602 u30 30),Z2203,Z2203⟩,Z3078,(R Z4945 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5303 u48 48) u112 112) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1357 u92 92),Z6943,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2511 113),Z7839,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩,⟨⟨(R u72 Z328 72),(R (R (R Z5578 u48 48) u87 87) u112 112),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7225,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2694 49),Z3677⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z5831 u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1988,Z7464,Z1988,Z1988⟩,Z2963,(R (R (R Z4293 u48 48) u84 84) u112 112)⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z6592 u30 30),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨(R u107 Z2233 107),(R Z7696 u92 92),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3145 109),(R (R Z4997 u48 48) u112 112)⟩⟩,⟨⟨⟨Z87,(R (R Z5348 u84 84) u120 120),Z87,Z87⟩,⟨(R Z1410 u92 92),(R Z7001 u30 30),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u49 Z2529 49),Z3472⟩,⟨⟨(R u1 Z414 1),Z5622,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1782,(R Z7262 u30 30),Z1782,Z1782⟩,(R u22 Z2754 22),Z3763⟩,⟨⟨(R Z774 u80 80),(R Z5869 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z2044,Z7514,Z2044,Z2044⟩,Z2989,(R (R Z4630 u48 48) u112 112)⟩,⟨⟨Z1164,Z6760,Z1164,Z1164⟩,⟨(R u107 Z2271 107),(R (R Z7733 u30 30) u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3202,(R (R (R Z5074 u78 78) u84 84) u87 87)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z5399 u84 84) u120 120),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1477,Z7069,Z1477,Z1477⟩,(R u49 Z2578 49),Z3540⟩,⟨⟨Z499,Z5686,Z499,Z499⟩,⟨Z1866,(R Z7414 u30 30),Z1866,Z1866⟩,Z2810,Z3830⟩,⟨⟨Z907,Z6152,Z907,Z907⟩,⟨(R (R Z2096 u112 112) u120 120),Z7580,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(R u107 Z3033 107),(R (R Z4708 u48 48) u112 112)⟩,⟨⟨Z1296,(R (R Z6839 u30 30) u92 92),Z1296,Z1296⟩,⟨(R u109 Z2319 109),(R Z7765 u92 92),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3239,(R (R (R Z5185 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5250,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1339,Z6877,Z1339,Z1339⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7793 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3318⟩,⟨⟨(R u65 Z239 65),(R Z5531 u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u96 Z1605 96),Z7194,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2651,Z3620⟩,⟨⟨Z559,(R (R Z5797 u48 48) u112 112),Z559,Z559⟩,⟨Z1943,(R Z7449 u92 92),Z1943,Z1943⟩,(R Z2866 u24 24),Z3882⟩,⟨⟨Z993,Z6434,Z993,Z993⟩,⟨(R u43 Z2212 43),Z7608,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3101 u92 92),(R Z4966 u87 87)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5307 u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1362,Z6960,Z1362,Z1362⟩,(R u113 Z2515 113),Z3390⟩,⟨⟨(R u72 Z335 72),(R (R Z5582 u87 87) u120 120),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1755,Z7244,Z1755,Z1755⟩,(R u113 Z2713 113),Z3696⟩,⟨⟨(R u45 Z628 45),(R (R Z5844 u48 48) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1992,Z7482,Z1992,Z1992⟩,Z2972,(R (R Z4378 u87 87) u93 93)⟩,⟨⟨(R u22 Z1101 22),Z6618,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u107 Z2237 107),(R Z7703 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R Z3180 u30 30),Z5026⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5358 u48 48) u84 84) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1416,(R Z7005 u30 30),Z1416,Z1416⟩,(R u113 Z2549 113),Z3493⟩,⟨⟨(R u65 Z449 65),(R (R Z5638 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u107 Z1815 107),Z7279,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R Z2781 u120 120),Z3793⟩,⟨⟨(R (R (R u16 (R Z801 u8 8) 16) u32 32) u48 48),(R Z5996 u30 30),(R (R (R u16 (R Z801 u8 8) 16) u32 32) u48 48),(R (R (R u16 (R Z801 u8 8) 16) u32 32) u48 48)⟩,⟨Z2049,(R Z7530 u92 92),Z2049,Z2049⟩,Z2993,(R (R Z4656 u48 48) u112 112)⟩,⟨⟨Z1168,Z6785,Z1168,Z1168⟩,⟨(R u107 Z2278 107),(R (R Z7737 u30 30) u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3206,(R (R Z5102 u78 78) u87 87)⟩⟩,⟨⟨⟨(R u72 Z178 72),(R (R (R (R Z5408 u48 48) u84 84) u112 112) u120 120),(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R Z1490 u30 30),(R Z7086 u30 30),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u113 Z2603 113),Z3570⟩,⟨⟨(R Z506 u78 78),(R (R (R Z5698 u48 48) u112 112) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1879,Z7419,Z1879,Z1879⟩,(R (R Z2837 u87 87) u120 120),Z3854⟩,⟨⟨(R Z933 u84 84),Z6298,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7586,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3042 107),(R Z4909 u78 78)⟩,⟨⟨(R Z1305 u93 93),(R Z6847 u92 92),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 Z2324 109),(R Z7773 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3258,(R (R Z5197 u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5263 u48 48) u93 93) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1343,(R Z6907 u92 92),Z1343,Z1343⟩,⟨(R u49 Z2493 49),Z7804,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3325⟩,⟨⟨(R Z269 u8 8),(R (R (R Z5554 u48 48) u87 87) u112 112),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u96 (R u88 Z1653 88) 96),Z7201,(R u96 (R u88 Z1653 88) 96),(R u96 (R u88 Z1653 88) 96)⟩,Z2668,Z3637⟩,⟨⟨(R u16 Z577 16),(R (R Z5808 u48 48) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1962,(R Z7455 u30 30),Z1962,Z1962⟩,(R u113 Z2937 113),Z3886⟩,⟨⟨Z1003,(R (R Z6536 u30 30) u92 92),Z1003,Z1003⟩,⟨(R u43 Z2224 43),Z7627,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3105,(R Z4976 u87 87)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5332 u84 84) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1382,Z6968,Z1382,Z1382⟩,(R u113 Z2519 113),Z3455⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z5594 u120 120),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1771,(R Z7249 u92 92),Z1771,Z1771⟩,(R u113 Z2720 113),Z3713⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z5855 u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1996,Z7488,Z1996,Z1996⟩,Z2978,(R (R Z4450 u48 48) u112 112)⟩,⟨⟨(R (R (R u22 Z1117 22) u24 24) u30 30),Z6694,(R (R (R u22 Z1117 22) u24 24) u30 30),(R (R (R u22 Z1117 22) u24 24) u30 30)⟩,⟨(R u107 Z2241 107),Z7709,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3184 u30 30),(R (R Z5042 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5370 u84 84) u93 93),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1423,Z7012,Z1423,Z1423⟩,(R u113 Z2553 113),Z3501⟩,⟨⟨Z472,(R (R Z5646 u48 48) u112 112),Z472,Z472⟩,⟨(R u107 Z1828 107),Z7398,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R Z2785 u86 86),Z3800⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6070,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z2061,(R Z7534 u30 30),Z2061,Z2061⟩,Z2997,(R (R (R Z4694 u48 48) u112 112) u120 120)⟩,⟨⟨Z1174,Z6800,Z1174,Z1174⟩,⟨(R u45 Z2309 45),(R Z7743 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3210,(R (R (R (R Z5143 u48 48) u78 78) u93 93) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5412 u84 84) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1572,(R Z7137 u30 30),Z1572,Z1572⟩,(R u113 Z2613 113),Z3579⟩,⟨⟨(R Z511 u78 78),Z5706,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1887,(R Z7434 u92 92),Z1887,Z1887⟩,Z2842,Z3861⟩,⟨⟨Z957,(R Z6316 u30 30),Z957,Z957⟩,⟨Z2176,(R Z7593 u92 92),Z2176,Z2176⟩,Z3063,(R Z4921 u84 84)⟩,⟨⟨Z1310,(R Z6852 u30 30),Z1310,Z1310⟩,⟨(R u109 Z2328 109),(R Z7778 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3263,(R Z5205 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5229 u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1321,Z6863,Z1321,Z1321⟩,⟨(R u45 Z2339 45),(R Z7786 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3275⟩,⟨⟨(R u65 Z225 65),(R (R (R Z5516 u48 48) u87 87) u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1587,(R Z7144 u30 30),Z1587,Z1587⟩,Z2628,Z3589⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z5743 u48 48) u93 93) u112 112) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1913,Z7440,Z1913,Z1913⟩,Z2851,Z3875⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R Z6410 u92 92),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z2200,(R Z7599 u30 30),Z2200,Z2200⟩,Z3074,(R (R Z4938 u84 84) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5287 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1354 u92 92),(R Z6936 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2508 113),Z7822,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3357⟩,⟨⟨Z320,(R (R (R Z5572 u48 48) u87 87) u112 112),Z320,Z320⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7217 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R (R Z2680 u84 84) u120 120),Z3663⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5828 u48 48) u112 112) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1981,(R Z7460 u30 30),Z1981,Z1981⟩,Z2958,(R (R (R Z4170 u48 48) u78 78) u112 112)⟩,⟨⟨(R u22 Z1050 22),(R Z6584 u30 30),(R u22 Z1050 22),(R u22 Z1050 22)⟩,⟨(R u107 Z2229 107),(R Z7692 u92 92),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3137 109),Z4988⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5340 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1407 u92 92),(R (R Z6992 u30 30) u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u49 Z2525 49),Z3464⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z5605 u93 93),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1779,(R Z7257 u30 30),Z1779,Z1779⟩,Z2748,Z3735⟩,⟨⟨Z750,(R (R Z5866 u48 48) u112 112),Z750,Z750⟩,⟨Z2022,Z7498,Z2022,Z2022⟩,Z2986,(R (R (R Z4534 u48 48) u93 93) u112 112)⟩,⟨⟨Z1161,Z6751,Z1161,Z1161⟩,⟨(R u43 Z2250 43),Z7728,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3195,(R (R Z5050 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R (R Z5392 u48 48) u84 84) u112 112),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1434 u32 32),Z7038,(R Z1434 u32 32),(R Z1434 u32 32)⟩,(R u113 Z2558 113),Z3528⟩,⟨⟨Z488,(R Z5662 u93 93),Z488,Z488⟩,⟨Z1853,Z7410,Z1853,Z1853⟩,Z2797,Z3825⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6134 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u72 Z2079 72),Z7552,(R u72 Z2079 72),(R u72 Z2079 72)⟩,(R u43 Z3018 43),(R (R Z4702 u48 48) u112 112)⟩,⟨⟨Z1276,(R Z6809 u30 30),Z1276,Z1276⟩,⟨(R u109 Z2315 109),(R Z7759 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3236,(R Z5180 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5242 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1330 u30 30),Z6872,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7790 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u96 Z3303 96)⟩,⟨⟨(R u65 Z232 65),(R Z5526 u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1591,Z7191,Z1591,Z1591⟩,Z2648,Z3595⟩,⟨⟨(R u107 Z556 107),(R (R Z5791 u48 48) u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u109 Z1930 109),(R Z7445 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2861,Z3879⟩,⟨⟨(R Z988 u87 87),Z6422,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2204,(R Z7603 u30 30),Z2204,Z2204⟩,Z3089,(R Z4946 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5304 u48 48) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1359 u92 92),Z6944,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2512 113),Z7851,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3382⟩,⟨⟨(R u72 Z330 72),(R (R (R Z5579 u48 48) u87 87) u112 112),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7238 u92 92),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2700 49),Z3680⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z5832 u120 120),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1989,Z7465,Z1989,Z1989⟩,Z2965,(R (R (R Z4294 u48 48) u84 84) u112 112)⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z6598 u30 30),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u107 Z2234 107),(R Z7697 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3158,Z4999⟩⟩,⟨⟨⟨Z88,(R Z5349 u84 84),Z88,Z88⟩,⟨(R Z1411 u92 92),(R Z7002 u30 30),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u49 Z2530 49),Z3488⟩,⟨⟨(R u65 Z434 65),(R (R Z5627 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u43 Z1789 43),(R Z7263 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2755,Z3767⟩,⟨⟨(R Z775 u80 80),Z5960,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z2046,(R (R Z7522 u30 30) u92 92),Z2046,Z2046⟩,Z2990,(R (R Z4632 u48 48) u112 112)⟩,⟨⟨Z1165,Z6780,Z1165,Z1165⟩,⟨(R u107 Z2272 107),(R (R Z7734 u30 30) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3203,(R (R Z5075 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z167 u8 8),(R Z5402 u84 84),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R Z1487 u30 30),(R Z7073 u30 30),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u49 Z2579 49),Z3553⟩,⟨⟨Z500,(R (R Z5688 u48 48) u112 112),Z500,Z500⟩,⟨Z1873,Z7415,Z1873,Z1873⟩,(R Z2834 u120 120),Z3842⟩,⟨⟨(R (R Z930 u84 84) u86 86),Z6174,(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7583,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3035 107),(R Z4716 u120 120)⟩,⟨⟨(R Z1301 u93 93),(R Z6842 u92 92),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 Z2320 109),(R Z7768 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3241,(R (R (R Z5186 u48 48) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5253 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1340,(R Z6892 u30 30),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7795 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3319⟩,⟨⟨Z244,(R (R (R (R Z5537 u48 48) u87 87) u93 93) u112 112),Z244,Z244⟩,⟨(R u96 Z1608 96),Z7196,(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2653,Z3632⟩,⟨⟨Z565,(R Z5798 u120 120),Z565,Z565⟩,⟨Z1955,(R Z7451 u92 92),Z1955,Z1955⟩,(R u49 Z2902 49),Z3883⟩,⟨⟨Z997,Z6438,Z997,Z997⟩,⟨(R u43 Z2213 43),Z7611,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3102 u92 92),(R Z4967 u87 87)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5327 u84 84) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1365,(R Z6961 u92 92),Z1365,Z1365⟩,(R u113 Z2516 113),Z3412⟩,⟨⟨(R Z352 u87 87),(R (R Z5583 u87 87) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1756,Z7246,Z1756,Z1756⟩,(R u113 Z2714 113),Z3707⟩,⟨⟨(R u45 Z634 45),(R (R Z5846 u48 48) u112 112),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1993,Z7483,Z1993,Z1993⟩,Z2973,(R (R (R Z4402 u48 48) u87 87) u112 112)⟩,⟨⟨(R u22 Z1102 22),Z6638,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u107 Z2238 107),(R Z7704 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3181 u30 30),(R (R Z5031 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5362 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1417,(R Z7006 u30 30),Z1417,Z1417⟩,(R u113 Z2550 113),Z3495⟩,⟨⟨Z459,(R (R (R Z5643 u48 48) u112 112) u120 120),Z459,Z459⟩,⟨(R u107 Z1818 107),Z7288,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2782 u86 86) u120 120),Z3794⟩,⟨⟨(R (R (R u16 (R Z802 u8 8) 16) u32 32) u48 48),Z6050,(R (R (R u16 (R Z802 u8 8) 16) u32 32) u48 48),(R (R (R u16 (R Z802 u8 8) 16) u32 32) u48 48)⟩,⟨Z2050,(R Z7531 u30 30),Z2050,Z2050⟩,Z2994,(R (R Z4674 u48 48) u112 112)⟩,⟨⟨(R Z1169 u24 24),Z6787,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R Z2294 u112 112),(R (R Z7738 u30 30) u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,Z3207,(R (R (R (R Z5110 u48 48) u78 78) u87 87) u112 112)⟩⟩,⟨⟨⟨Z182,(R (R (R Z5409 u48 48) u84 84) u112 112),Z182,Z182⟩,⟨(R Z1491 u30 30),(R Z7098 u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u113 Z2604 113),Z3572⟩,⟨⟨(R Z507 u78 78),(R (R Z5699 u48 48) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1882,Z7420,Z1882,Z1882⟩,(R (R Z2838 u87 87) u120 120),Z3858⟩,⟨⟨(R Z934 u86 86),Z6306,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7587,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u107 Z3044 107),(R (R Z4910 u78 78) u93 93)⟩,⟨⟨(R Z1306 u93 93),(R Z6849 u30 30),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u109 Z2325 109),(R Z7774 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3260,(R Z5199 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5267 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1350,(R Z6908 u30 30),Z1350,Z1350⟩,⟨(R u49 Z2496 49),Z7811,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3326⟩,⟨⟨(R u72 Z277 72),(R (R (R Z5561 u48 48) u87 87) u112 112),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u96 Z1655 96),(R Z7205 u92 92),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R Z2675 u120 120),Z3639⟩,⟨⟨Z579,(R (R Z5810 u48 48) u112 112),Z579,Z579⟩,⟨Z1967,(R Z7456 u30 30),Z1967,Z1967⟩,Z2942,Z4056⟩,⟨⟨Z1004,(R Z6572 u30 30),Z1004,Z1004⟩,⟨(R u43 Z2225 43),Z7629,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u45 Z3108 45),Z4979⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5333 u84 84) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1383,Z6970,Z1383,Z1383⟩,(R u113 Z2520 113),Z3456⟩,⟨⟨(R u72 Z386 72),Z5595,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1772,(R Z7251 u92 92),Z1772,Z1772⟩,(R u113 Z2725 113),Z3715⟩,⟨⟨(R u16 Z682 16),(R (R Z5856 u48 48) u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z2006,(R Z7491 u92 92),Z2006,Z2006⟩,Z2979,(R (R Z4452 u48 48) u112 112)⟩,⟨⟨(R (R (R u22 Z1119 22) u24 24) u30 30),(R Z6722 u30 30),(R (R (R u22 Z1119 22) u24 24) u30 30),(R (R (R u22 Z1119 22) u24 24) u30 30)⟩,⟨Z2242,Z7711,Z2242,Z2242⟩,Z3186,Z5044⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5372 u84 84) u93 93),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1427,Z7021,Z1427,Z1427⟩,(R u113 Z2554 113),Z3503⟩,⟨⟨Z475,(R Z5647 u120 120),Z475,Z475⟩,⟨Z1833,(R Z7401 u92 92),Z1833,Z1833⟩,(R (R Z2786 u86 86) u120 120),Z3811⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6072,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z2073 u8 8) u48 48),(R Z7535 u30 30),(R (R Z2073 u8 8) u48 48),(R (R Z2073 u8 8) u48 48)⟩,Z2998,(R (R (R Z4695 u48 48) u112 112) u120 120)⟩,⟨⟨Z1254,Z6801,Z1254,Z1254⟩,⟨(R u45 Z2311 45),(R Z7744 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3211,(R (R (R Z5160 u48 48) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5414 u84 84) u120 120),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1583,(R Z7138 u30 30),Z1583,Z1583⟩,(R u113 Z2614 113),Z3581⟩,⟨⟨Z512,(R (R (R Z5720 u48 48) u93 93) u112 112),Z512,Z512⟩,⟨Z1888,(R Z7435 u30 30),Z1888,Z1888⟩,Z2843,Z3866⟩,⟨⟨Z958,Z6320,Z958,Z958⟩,⟨Z2177,(R Z7594 u92 92),Z2177,Z2177⟩,Z3065,(R Z4923 u87 87)⟩,⟨⟨Z1311,(R Z6853 u30 30),Z1311,Z1311⟩,⟨(R u45 Z2335 45),(R Z7781 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3264,(R Z5207 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23204 ok23204)
