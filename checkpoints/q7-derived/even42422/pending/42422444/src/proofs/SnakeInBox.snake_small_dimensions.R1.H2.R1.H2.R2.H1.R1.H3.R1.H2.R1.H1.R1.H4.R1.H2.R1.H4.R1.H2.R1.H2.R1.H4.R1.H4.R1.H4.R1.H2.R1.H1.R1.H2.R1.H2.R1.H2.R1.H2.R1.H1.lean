import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s34602 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 1062942977795899428) (lf 57349)) (node (lf 11879702695) (lf 9297969755648862617644) (lf 11879702695) (lf 11879702695)) (node (lf 113813078204559) (lf 1157554858015686698) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523817079) (lf 1098956382188765198) (lf 8523817079) (lf 8523817079))) (node (node (lf 112711552868493) (lf 6641530511643681980440) (lf 108862791794726) (lf 112711552868493)) (node (lf 3825639465) (lf 9372062982216054931510) (lf 3825639465) (lf 3825639465)) (node (lf 65427317907479) (lf 1108015261510713452) (lf 65427317907479) (lf 65427317907479)) (node (lf 9445872513900345000124) (lf 8707773007988211138574) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 47832447000599) (lf 7896017195049270280216) (lf 13288128562) (lf 47832447000599)) (node (lf 17114325175) (lf 76974471151628) (lf 17114325175) (lf 17114325175)) (node (lf 1826911) (lf 747672310437429256) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 409620) (lf 3490077) (lf 3490077))) (node (node (lf 30239321546759) (lf 9372026939125384740892) (lf 9224471024023693590598) (lf 30239321546759)) (node (lf 110514274869385) (lf 134151224066068) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772246187) (lf 909804095509020684) (lf 15772246187) (lf 15772246187)) (node (lf 3457357) (lf 909820588183601174) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 6715317483540607893520) (lf 1107993268392067108) (lf 2617319431)) (node (lf 11879702697) (lf 7896125292435443646508) (lf 11879702697) (lf 11879702697)) (node (lf 7583965257) (lf 141303753916466) (lf 7583965257) (lf 7583965257)) (node (lf 135805995245751) (lf 909805195020763150) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 43432789794827) (lf 7379409281792660979736) (lf 891806189405749290) (lf 43432789794827)) (node (lf 33539064487979) (lf 9372026963314640552008) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901717) (lf 9002641686692668473352) (lf 8120901717) (lf 8120901717)) (node (lf 1056893) (lf 91262015422484) (lf 1056893) (lf 1056893))) (node (node (lf 101165808427144) (lf 9150422813661565763608) (lf 15838576690) (lf 101165808427144)) (node (lf 2105533) (lf 141296640081932) (lf 2105533) (lf 2105533)) (node (lf 17114587351) (lf 1062924286098292744) (lf 17114587351) (lf 17114587351)) (node (lf 3195179) (lf 1062958370958917652) (lf 3195179) (lf 3195179))) (node (node (lf 26940786647049) (lf 8043564129339985739806) (lf 16509747282) (lf 26940786647049)) (node (lf 1486237360290619402) (lf 141303619682326) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8855504637150434525356) (lf 765688905822715916) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3490139) (lf 891820483057057814) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926016521) (lf 6862963493724590800912) (lf 129749620506660) (lf 40134926016521)) (node (lf 64324987412517) (lf 9298239971626505338924) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505580115) (lf 909835985037639750) (lf 185823505580115) (lf 185823505580115)) (node (lf 1153058410315055288) (lf 7231889366900686536718) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9346855575561) (lf 7600815246673852039192) (lf 7453376411968333201450) (lf 9346855575561)) (node (lf 4094124061) (lf 9372026973210245202010) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 765686706262409224) (lf 52232909905995) (lf 52232909905995)) (node (lf 3416479) (lf 108856349065236) (lf 3416479) (lf 3416479))) (node (node (lf 10478164998020239958036) (lf 8855419023669752184856) (lf 909834882371895364) (lf 10478164998020239958036)) (node (lf 125908377215173) (lf 88520215904270) (lf 125908377215173) (lf 125908377215173)) (node (lf 2105567) (lf 134149546344456) (lf 2105567) (lf 2105567)) (node (lf 3359031) (lf 16509747220) (lf 3359031) (lf 3359031))) (node (node (lf 102816082665643) (lf 8043744273325080887326) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928820162629) (lf 141303753916452) (lf 59928820162629) (lf 59928820162629)) (node (lf 139653681889454) (lf 9002893890470824935436) (lf 139653681889454) (lf 139653681889454)) (node (lf 3342701) (lf 1062960569982205974) (lf 3342701) (lf 3342701)))) (node (node (node (lf 5033287691) (lf 7896026197850478526480) (lf 93469628776486) (lf 5033287691)) (node (lf 30239992635415) (lf 9298113875234985246772) (lf 30239992635415) (lf 30239992635415)) (node (lf 120960776315076) (lf 2105426) (lf 120960776315076) (lf 120960776315076)) (node (lf 9372076526007534436538) (lf 1125977980355887118) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 29139004497941) (lf 6715398552731947221016) (lf 1125993373518938154) (lf 29139004497941)) (node (lf 1564735) (lf 747672313591545864) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 9126985736) (lf 6241869853) (lf 6241869853)) (node (lf 3178773) (lf 1107976775717404692) (lf 3178773) (lf 3178773))) (node (node (lf 270361) (lf 7527046286976412385308) (lf 909835981883523142) (lf 270361)) (node (lf 5839052807) (lf 17247272980) (lf 5839052807) (lf 5839052807)) (node (lf 16443613413) (lf 8707502790911056789516) (lf 16443613413) (lf 16443613413)) (node (lf 3260741) (lf 129749620129814) (lf 3260741) (lf 3260741))) (node (node (lf 130304007577771) (lf 8855419032465845207080) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 1157560355305472038) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528305913909) (lf 135249326424076) (lf 66528305913909) (lf 66528305913909)) (node (lf 3424633) (lf 91262820859940) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 872488965) (lf 3539327) (lf 107756703334436) (lf 872488965)) (node (lf 12819226791) (lf 7379535393577343860780) (lf 12819226791) (lf 12819226791)) (node (lf 122609439662223) (lf 1157560355573907498) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528440148023) (lf 765690004797308942) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 112161729937549) (lf 7526974227183351070744) (lf 909818389697478694) (lf 112161729937549)) (node (lf 8120639529) (lf 9371846811632964010042) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068487) (lf 1157562559563251828) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243728991) (lf 1062927584633438222) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 47832446984199) (lf 7379517368183718068248) (lf 1126008766681628722) (lf 47832446984199)) (node (lf 466993) (lf 141296639705100) (lf 466993) (lf 466993)) (node (lf 6376087583) (lf 765686706799460360) (lf 6376087583) (lf 6376087583)) (node (lf 3473695) (lf 137447141163028) (lf 3473695) (lf 3473695))) (node (node (lf 3691372583) (lf 7379454321087469649950) (lf 1107996566927065162) (lf 3691372583)) (node (lf 119310502109321) (lf 137449758998548) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129722466349) (lf 882782497342259212) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195219) (lf 1098971775351734294) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4764852231) (lf 8043483056850111528976) (lf 13288128548) (lf 4764852231)) (node (lf 11879686289) (lf 9371864818334892130348) (lf 11879686289) (lf 11879686289)) (node (lf 14027448521) (lf 909834887673495620) (lf 14027448521) (lf 14027448521)) (node (lf 1117028513516011702) (lf 1098956382188896270) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 81605370723237347941498886) (lf 7895918115857467949080) (lf 1062942977795964970) (lf 81605370723237347941498886)) (node (lf 67623924949035) (lf 9298276018015710412876) (lf 67623924949035) (lf 67623924949035)) (node (lf 8120901657) (lf 639585916293333000) (lf 8120901657) (lf 8120901657)) (node (lf 2105597) (lf 108856348950548) (lf 2105597) (lf 2105597))) (node (node (lf 972878685320454280) (lf 7896107267041817853976) (lf 1108015258624950322) (lf 972878685320454280)) (node (lf 1450145) (lf 1157554856002420748) (lf 1450145) (lf 1450145)) (node (lf 17114587295) (lf 9076680864566774104072) (lf 17114587295) (lf 17114587295)) (node (lf 3326251) (lf 111056177938452) (lf 3326251) (lf 3326251))) (node (node (lf 101716168335497) (lf 7896017198347805163550) (lf 1126034055449444434) (lf 101716168335497)) (node (lf 1053962173398221003) (lf 141298653020196) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 17114734827) (lf 765688907970199564) (lf 17114734827) (lf 17114734827)) (node (lf 3318163) (lf 1062957271447273494) (lf 3318163) (lf 3318163)))) (node (node (node (lf 110511187435657) (lf 7895981161854204739600) (lf 16375513124) (lf 110511187435657)) (node (lf 93091568025198314593222676) (lf 7600878309163263246382) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 51132995625029) (lf 1062958374515998790) (lf 51132995625029) (lf 51132995625029)) (node (lf 69827377979451) (lf 8707628892800135020558) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 44531361898505) (lf 8855193843688383250456) (lf 9002902914162754109482) (lf 44531361898505)) (node (lf 4094009373) (lf 9372081032898448162936) (lf 4094009373) (lf 4094009373)) (node (lf 12765696389844770185298) (lf 74772293779464) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3547567) (lf 129749620129812) (lf 3547567) (lf 3547567))) (node (node (lf 990895282853224588) (lf 9298275989428408090648) (lf 9224281871739832057924) (lf 990895282853224588)) (node (lf 125358017413317) (lf 909815644944941070) (lf 125358017413317) (lf 125358017413317)) (node (lf 2105565) (lf 9224434961141814099976) (lf 2105565) (lf 2105565)) (node (lf 3522875) (lf 1126029657402867732) (lf 3522875) (lf 3522875))) (node (node (lf 128654538801323) (lf 6641602578033813061672) (lf 128654538801323) (lf 128654538801323)) (node (lf 100344827939109294114897932) (lf 1157518573862993958) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13577380161132188794928) (lf 891789697536802828) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3457393) (lf 671766) (lf 3457393) (lf 3457393)))) (node (node (node (lf 42332338626571) (lf 7896125277042280857616) (lf 891803990382493734) (lf 42332338626571)) (node (lf 65424633159703) (lf 9372080995515052818484) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269854716100) (lf 134151224066130) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 68727329366109) (lf 9002893891570336563214) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 46732801155093) (lf 7600842268271616311320) (lf 137450362978346) (lf 46732801155093)) (node (lf 8523341883) (lf 882794046778015752) (lf 8523341883) (lf 8523341883)) (node (lf 8389369933) (lf 74770146426888) (lf 8389369933) (lf 8389369933)) (node (lf 3211543) (lf 891806189405683732) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 7527055294175667142684) (lf 9224281872839343685702) (lf 1319065)) (node (lf 13826064583) (lf 141298653020180) (lf 13826064583) (lf 13826064583)) (node (lf 974919) (lf 765688905285664780) (lf 974919) (lf 974919)) (node (lf 3293511) (lf 765703198936973334) (lf 3293511) (lf 3293511))) (node (node (lf 846773498580123788) (lf 7527055302971760164908) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 8707854109071898132620) (lf 882798996258062378) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675407238955171892) (lf 9076897039547911536652) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 3539321) (lf 91264968343588) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1409392645) (lf 6346364587667236257808) (lf 409636) (lf 1409392645)) (node (lf 3288719401) (lf 9371783753541599313964) (lf 3288719401) (lf 3288719401)) (node (lf 1712209) (lf 111061479538738) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 909805195020648462) (lf 7986667575) (lf 7986667575))) (node (node (lf 17043571204107) (lf 8043483061248158040088) (lf 1062940778772971558) (lf 17043571204107)) (node (lf 12416639129) (lf 8043708259921224646714) (lf 12416639129) (lf 12416639129)) (node (lf 135254427492550) (lf 630578715964833800) (lf 135254427492550) (lf 135254427492550)) (node (lf 14093889002893577273406) (lf 135249460641806) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 1253401) (lf 7896026202248525037592) (lf 1098989367538040882) (lf 1253401)) (node (lf 1564861) (lf 88520081686540) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 93467615510536) (lf 8523604047) (lf 8523604047)) (node (lf 3227941) (lf 13153894420) (lf 3227941) (lf 3227941))) (node (node (lf 100617059377319) (lf 6862963501421172195358) (lf 135253487173706) (lf 100617059377319)) (node (lf 972891882211803272) (lf 141298384551958) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1639378441399271468) (lf 9395535884) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342675) (lf 108856349179926) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1122313) (lf 7526983229984559317008) (lf 1126008766681628708) (lf 1122313)) (node (lf 32439284441139) (lf 8855392013067104190508) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948557) (lf 1062957275004371012) (lf 16174948557) (lf 16174948557)) (node (lf 66528305946681) (lf 747675606824828942) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 113811198713999) (lf 9371657641756916432920) (lf 7305793452179133595690) (lf 113811198713999)) (node (lf 16845873339) (lf 9372026966613175435342) (lf 16845873339) (lf 16845873339)) (node (lf 14564384921) (lf 639585919380340744) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 129749620015124) (lf 3195139) (lf 3195139))) (node (node (lf 14698373277) (lf 7896134288639582126104) (lf 1126035154961088562) (lf 14698373277)) (node (lf 1613893) (lf 1157560353560641548) (lf 1613893) (lf 1613893)) (node (lf 761945) (lf 8707773004689676255240) (lf 761945) (lf 761945)) (node (lf 3162419) (lf 1107996566926999572) (lf 3162419) (lf 3162419))) (node (node (lf 828759099802173576) (lf 9297978755151535980574) (lf 137455329034356) (lf 828759099802173576)) (node (lf 1679437) (lf 10805198884) (lf 1679437) (lf 1679437)) (node (lf 17114685647) (lf 9076563773175485513740) (lf 17114685647) (lf 17114685647)) (node (lf 3473761) (lf 108857154650134) (lf 3473761) (lf 3473761)))) (node (node (node (lf 109961364504713) (lf 9371720687753653223440) (lf 1126029657402867748) (lf 109961364504713)) (node (lf 16376070325) (lf 9150404814656219037748) (lf 16376070325) (lf 16376070325)) (node (lf 64327135158293) (lf 1126008767151816774) (lf 64327135158293) (lf 64327135158293)) (node (lf 1702428837122097210) (lf 882783596854001678) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 82209907429036952849072136) (lf 6420241640352802766872) (lf 111062083518506) (lf 82209907429036952849072136)) (node (lf 12685107357) (lf 141303753916449) (lf 12685107357) (lf 12685107357)) (node (lf 16846135515) (lf 1107960283042840584) (lf 16846135515) (lf 16846135515)) (node (lf 3244301) (lf 765703198936973332) (lf 3244301) (lf 3244301))) (node (node (lf 52231030431767) (lf 6715326497336932417564) (lf 134153572876356) (lf 52231030431767)) (node (lf 47834058006599) (lf 1157554856136638478) (lf 47834058006599) (lf 47834058006599)) (node (lf 1777825) (lf 639588114377064460) (lf 1777825) (lf 1777825)) (node (lf 3440961) (lf 91262015537174) (lf 3440961) (lf 3440961))) (node (node (lf 24741897609229) (lf 7379517376979811090472) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 891803996489564198) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177905) (lf 111060070252556) (lf 16175177905) (lf 16175177905)) (node (lf 3277173) (lf 16375513110) (lf 3277173) (lf 3277173)))) (node (node (node (lf 42332338626565) (lf 9371900831738748370960) (lf 1062940778772709414) (lf 42332338626565)) (node (lf 104465954168998) (lf 9371864823832450269238) (lf 104465954168998) (lf 104465954168998)) (node (lf 48934106587159) (lf 141304022384722) (lf 48934106587159) (lf 48934106587159)) (node (lf 114852675792886373586534460) (lf 891790797048430606) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10182836931263069331460) (lf 9150368770466037219352) (lf 9224471008630530801706) (lf 10182836931263069331460)) (node (lf 4228243487) (lf 141296371646472) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 74772293910536) (lf 14832853197) (lf 14832853197)) (node (lf 3424537) (lf 1062942977795899412) (lf 3424537) (lf 3424537))) (node (node (lf 29140078338053) (lf 7896026204447548293148) (lf 1107994367903809606) (lf 29140078338053)) (node (lf 44535120453701) (lf 108862456250388) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846266603) (lf 9395404812) (lf 16846266603) (lf 16846266603)) (node (lf 3490121) (lf 11140382742) (lf 3490121) (lf 3490121))) (node (node (lf 1062952877763674252) (lf 7379508371979579588652) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 43435743043599) (lf 1157533967294447658) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905641074869) (lf 765690004797292558) (lf 136905641074869) (lf 136905641074869)) (node (lf 3277179) (lf 1107976775717404708) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 4630683653) (lf 8043465042451602014224) (lf 909834881834975268) (lf 4630683653)) (node (lf 3288670225) (lf 9150485875051465343020) (lf 3288670225) (lf 3288670225)) (node (lf 5436465169) (lf 2105394) (lf 5436465169) (lf 5436465169)) (node (lf 140204444672215) (lf 747675606019506190) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 25840603766799) (lf 6420178589958019465240) (lf 135251071254566) (lf 25840603766799)) (node (lf 12416524441) (lf 9372026955618059157562) (lf 12416524441) (lf 12416524441)) (node (lf 5973401673) (lf 630578717978099720) (lf 5973401673) (lf 5973401673)) (node (lf 17114816703) (lf 9076897040647423164430) (lf 17114816703) (lf 17114816703))) (node (node (lf 84628054252200188107210772) (lf 9371765728147973521432) (lf 129749620506674) (lf 84628054252200188107210772)) (node (lf 2105535) (lf 891801246301208588) (lf 2105535) (lf 2105535)) (node (lf 14967070927) (lf 882780298319118344) (lf 14967070927) (lf 14967070927)) (node (lf 3211559) (lf 1126007667169984532) (lf 3211559) (lf 3211559))) (node (node (lf 12215238823) (lf 9371720695450234617886) (lf 9224434997425697816650) (lf 12215238823)) (node (lf 1486237360290627659) (lf 10805198870) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104127590573) (lf 747674507313201164) (lf 139104127590573) (lf 139104127590573)) (node (lf 3490135) (lf 129749620244502) (lf 3490135) (lf 3490135)))) (node (node (node (lf 22541129293829) (lf 9371657637358869921808) (lf 1098989367538040868) (lf 22541129293829)) (node (lf 168229171806259) (lf 9298122878036193493036) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948497) (lf 1107993271278157892) (lf 16174948497) (lf 16174948497)) (node (lf 13872528070710259286072) (lf 91268994875406) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 113261375783055) (lf 6715371531134182948888) (lf 8707746001783609655338) (lf 113261375783055)) (node (lf 1126004373065261226) (lf 9372026971011221946454) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 16711885001) (lf 9076437670186895654920) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 91262015537172) (lf 3293443) (lf 3293443))) (node (node (lf 119859250970780) (lf 8043744270026546003992) (lf 8707755023276515573828) (lf 119859250970780)) (node (lf 1459212463588810756) (lf 88520215674894) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 106390194915959185433296928) (lf 9127477256) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309875) (lf 134148203888660) (lf 3309875) (lf 3309875))) (node (node (lf 1342104577880981547) (lf 7896134291938117009438) (lf 9224480052113669275756) (lf 1342104577880981547)) (node (lf 59928551710789) (lf 141303082745892) (lf 59928551710789) (lf 59928551710789)) (node (lf 139654084772046) (lf 76971317280780) (lf 139654084772046) (lf 139654084772046)) (node (lf 3178861) (lf 1107994367903711254) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1006739467) (lf 7822230214356251344912) (lf 7231889380094826070054) (lf 1006739467)) (node (lf 31339772796967) (lf 9371864822732938641460) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400518164) (lf 1098989370558283850) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 9372081034555501134042) (lf 9529868302) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 7674566190327676371080) (lf 7822194189957278826520) (lf 11409178666) (lf 7674566190327676371080)) (node (lf 16980091061) (lf 725157614459142152) (lf 16980091061) (lf 16980091061)) (node (lf 1810525) (lf 765686706262425608) (lf 1810525) (lf 1810525)) (node (lf 3440913) (lf 91264968343572) (lf 3440913) (lf 3440913))) (node (node (lf 999903581619609742) (lf 8043492070646436053020) (lf 9076861041537218084932) (lf 999903581619609742)) (node (lf 4899528711) (lf 1157560353694859278) (lf 4899528711) (lf 4899528711)) (node (lf 1925349) (lf 7231763265011608305676) (lf 1925349) (lf 1925349)) (node (lf 3547567) (lf 108856349065238) (lf 3547567) (lf 3547567))) (node (node (lf 59927477723173) (lf 7822320299542938452008) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886871693) (lf 11141390374) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846348531) (lf 1098955282677645324) (lf 16846348531) (lf 16846348531)) (node (lf 3252619) (lf 1108015258624950294) (lf 3252619) (lf 3252619)))) (node (node (node (lf 42333143932933) (lf 5829873772398985314328) (lf 7305793449980110340134) (lf 42333143932933)) (node (lf 3825655861) (lf 9298122883533751631926) (lf 3825655861) (lf 3825655861)) (node (lf 65426781003847) (lf 16510099574) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067180221) (lf 9076689875064563744782) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 30238650343447) (lf 6862999526919656341528) (lf 13153894450) (lf 30238650343447)) (node (lf 12819325103) (lf 1125988426656464904) (lf 12819325103) (lf 12819325103)) (node (lf 16980353237) (lf 1107960283042971656) (lf 16980353237) (lf 16980353237)) (node (lf 3375389) (lf 107756703334420) (lf 3375389) (lf 3375389))) (node (node (lf 1315079681179164676) (lf 7896134290838605381660) (lf 135253218738246) (lf 1315079681179164676)) (node (lf 12101460473106039095304) (lf 270356) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1925323) (lf 76968230043660) (lf 1925323) (lf 1925323)) (node (lf 3244363) (lf 1125991174495322134) (lf 3244363) (lf 3244363))) (node (node (lf 25841409253391) (lf 7896017206044386557996) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027448519) (lf 11408850977) (lf 14027448519) (lf 14027448519)) (node (lf 9298276040563618382004) (lf 909805195020632078) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 3391869) (lf 891806189405683748) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 1098971775351734308) (lf 90117)) (node (lf 96218744414351) (lf 9371756731943835041836) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966972619) (lf 1098971778372239402) (lf 14966972619) (lf 14966972619)) (node (lf 69827109511255) (lf 1107963581577723918) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 112711552966797) (lf 6715317487938654404632) (lf 8707755006783841157158) (lf 112711552966797)) (node (lf 3825639449) (lf 9372080996614564446262) (lf 3825639449) (lf 3825639449)) (node (lf 65426780905495) (lf 1157560360003092588) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513899808129212) (lf 9002920913168100835342) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 30238650327047) (lf 8043591147639215128600) (lf 1062958370958917682) (lf 30238650327047)) (node (lf 12819226783) (lf 141296639574028) (lf 12819226783) (lf 12819226783)) (node (lf 6376087639) (lf 91268592222216) (lf 6376087639) (lf 6376087639)) (node (lf 3522845) (lf 129749620244500) (lf 3522845) (lf 3522845))) (node (node (lf 3691323431) (lf 9372080982320913285148) (lf 13556662346) (lf 3691323431)) (node (lf 114912455614601) (lf 141303619682324) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941613) (lf 9395421196) (lf 1941613) (lf 1941613)) (node (lf 3490125) (lf 93463991631894) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4764803079) (lf 7600761199080276983824) (lf 1126007667169984548) (lf 4764803079)) (node (lf 11879702673) (lf 8043699245025388494892) (lf 11879702673) (lf 11879702673)) (node (lf 5436416017) (lf 137449758998578) (lf 5436416017) (lf 5436416017)) (node (lf 140204310192311) (lf 78070828793870) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 43433863536651) (lf 7526983234382605828120) (lf 909820588183666730) (lf 43433863536651)) (node (lf 67624059232307) (lf 9372081006510169096264) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973385241) (lf 9076428662987640897544) (lf 5973385241) (lf 5973385241)) (node (lf 1056889) (lf 93461307113492) (lf 1056889) (lf 1056889))) (node (node (lf 118757994471560) (lf 9297996766251510611992) (lf 16375513138) (lf 118757994471560)) (node (lf 1515697) (lf 10805673996) (lf 1515697) (lf 1515697)) (node (lf 14967038111) (lf 1098953083654127624) (lf 14967038111) (lf 14967038111)) (node (lf 3244331) (lf 1098987168514752532) (lf 3244331) (lf 3244331))) (node (node (lf 31338833158153) (lf 6715425577628246376478) (lf 16778215506) (lf 31338833158153)) (node (lf 120410416455883) (lf 141303753916438) (lf 120410416455883) (lf 120410416455883)) (node (lf 9298240007368015970476) (lf 7231889365801174908940) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3539291) (lf 909834881834975254) (lf 3539291) (lf 3539291)))) (node (node (node (lf 79790579942186610048679940) (lf 7379472327789397770256) (lf 134148203888676) (lf 79790579942186610048679940)) (node (lf 64324987412501) (lf 9372026947921477763116) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505596499) (lf 108862456348742) (lf 185823505596499) (lf 185823505596499)) (node (lf 1153058410180837560) (lf 7305676343195658960910) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 26939175854093) (lf 7822176175558769311768) (lf 891806190211219498) (lf 26939175854093)) (node (lf 4094074925) (lf 9372081016405773746266) (lf 4094074925) (lf 4094074925)) (node (lf 67626341195859) (lf 74770146295816) (lf 67626341195859) (lf 67626341195859)) (node (lf 3449251) (lf 111055640756244) (lf 3449251) (lf 3449251))) (node (node (lf 10478164998020239958028) (lf 9371927857734559154200) (lf 111063828348996) (lf 10478164998020239958028)) (node (lf 125908377247941) (lf 882794047180668942) (lf 125908377247941) (lf 125908377247941)) (node (lf 1826977) (lf 135249057988616) (lf 1826977) (lf 1826977)) (node (lf 3522871) (lf 16778215444) (lf 3522871) (lf 3522871))) (node (node (lf 129205167038635) (lf 9298122870339612098590) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928551661581) (lf 137449758998564) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 9076680866765797359628) (lf 1974385) (lf 1974385)) (node (lf 3285391) (lf 1098989367538040854) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033517067) (lf 9371765723749927010320) (lf 8707628905994274553894) (lf 5033517067)) (node (lf 65424633258023) (lf 8043744285419708792884) (lf 65424633258023) (lf 65424633258023)) (node (lf 134155184308437) (lf 129749620506657) (lf 134155184308437) (lf 134155184308437)) (node (lf 2072701) (lf 7305793436785970806798) (lf 2072701) (lf 2072701))) (node (node (lf 46731190542357) (lf 6862972505321892069400) (lf 129753781469226) (lf 46731190542357)) (node (lf 4228341815) (lf 765700456466169864) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 1107960283042856968) (lf 6241820749) (lf 6241820749)) (node (lf 3277077) (lf 1125991174495322132) (lf 3277077) (lf 3277077))) (node (node (lf 270353) (lf 7600833263271384809500) (lf 111063962566726) (lf 270353)) (node (lf 12027664488512367419398) (lf 91262015512596) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15906676933) (lf 9002650696090946486284) (lf 15906676933) (lf 15906676933)) (node (lf 3293509) (lf 134148203511830) (lf 3293509) (lf 3293509))) (node (node (lf 103915460059277) (lf 9372026945722454507560) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854109071898132676) (lf 1125991177113255974) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727329169461) (lf 137448349712396) (lf 68727329169461) (lf 68727329169461)) (node (lf 3449251) (lf 882796790993436708) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1409359877) (lf 5756068777307456864272) (lf 108856349179940) (lf 1409359877)) (node (lf 11745419407) (lf 7527109346167288709164) (lf 11745419407) (lf 11745419407)) (node (lf 13893165199) (lf 1157562554597195818) (lf 13893165199) (lf 13893165199)) (node (lf 8523800663) (lf 78068681195534) (lf 8523800663) (lf 8523800663))) (node (node (lf 112161730035853) (lf 7600761203478323494936) (lf 111061815083046) (lf 112161730035853)) (node (lf 8120639513) (lf 8043699252721969889338) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101254) (lf 1126035157578367094) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 14093889002893577470046) (lf 1098956382189273102) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 10256777031044749778950) (lf 7527091320773662916632) (lf 111056177938482) (lf 10256777031044749778950)) (node (lf 1056825) (lf 747686058225090572) (lf 1056825) (lf 1056825)) (node (lf 6376054863) (lf 7231889363602151653384) (lf 6376054863) (lf 6376054863)) (node (lf 3490079) (lf 891820483057057812) (lf 3490079) (lf 3490079))) (node (node (lf 3154436103) (lf 7895963155152276619294) (lf 1126010965704982602) (lf 3154436103)) (node (lf 972891882211819716) (lf 141304022384660) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 68726792233005) (lf 891789696731217932) (lf 68726792233005) (lf 68726792233005)) (node (lf 3227987) (lf 1107978974740693014) (lf 3227987) (lf 3227987)))) (node (node (node (lf 2617434119) (lf 9371648630159615164432) (lf 1062958370958917668) (lf 2617434119)) (node (lf 11879653521) (lf 7896134299634698403884) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 107762944720964) (lf 16174948559) (lf 16174948559)) (node (lf 1144050661371592886) (lf 1107963581577854990) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 81605370723245044522893318) (lf 8043492068447412797464) (lf 1098971775351799850) (lf 81605370723245044522893318)) (node (lf 11585104751533025091634) (lf 9372081008709192351820) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384981) (lf 6272532570977943535624) (lf 14564384981) (lf 14564384981)) (node (lf 2105593) (lf 111055640641556) (lf 2105593) (lf 2105593))) (node (node (lf 1302685) (lf 8043681219631762702360) (lf 1126029657402867762) (lf 1302685)) (node (lf 2105521) (lf 1098966829160628236) (lf 2105521) (lf 2105521)) (node (lf 778333) (lf 7453376393276635529224) (lf 778333) (lf 778333)) (node (lf 3506477) (lf 13556596756) (lf 3506477) (lf 3506477))) (node (node (lf 101166882300070) (lf 7527091324072197799966) (lf 134156257230956) (lf 101166882300070)) (node (lf 128656686547147) (lf 107762944606244) (lf 128656686547147) (lf 128656686547147)) (node (lf 17114734799) (lf 93467883945996) (lf 17114734799) (lf 17114734799)) (node (lf 3375457) (lf 1098986069003108374) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110512261177481) (lf 8043555114444149587984) (lf 16509747236) (lf 110512261177481)) (node (lf 12617973941) (lf 7896125293534955274286) (lf 12617973941) (lf 12617973941)) (node (lf 64327672045651) (lf 1098987171535028294) (lf 64327672045651) (lf 64327672045651)) (node (lf 68727731871803) (lf 9002776797980024717326) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 26939175837705) (lf 9150341748868272947224) (lf 9076689890457726533674) (lf 26939175837705)) (node (lf 8389107741) (lf 88520082333708) (lf 8389107741) (lf 8389107741)) (node (lf 12765696389844770185290) (lf 9126969352) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3383707) (lf 134148203511828) (lf 3383707) (lf 3383707))) (node (node (lf 1302559) (lf 9372062965723380514840) (lf 13154009156) (lf 1302559)) (node (lf 125358554284229) (lf 88520216166414) (lf 125358554284229) (lf 125358554284229)) (node (lf 1810593) (lf 9076897037348888281096) (lf 1810593) (lf 1810593)) (node (lf 3350935) (lf 1108019656671526932) (lf 3350935) (lf 3350935))) (node (node (lf 128655344107691) (lf 7379508369780556333096) (lf 128655344107691) (lf 128655344107691)) (node (lf 130306155323595) (lf 91270270042150) (lf 130306155323595) (lf 130306155323595)) (node (lf 1657395039200477232) (lf 108861046964236) (lf 1657395039200477232) (lf 1657395039200477232)) (node (lf 3482023) (lf 129749620506646) (lf 3482023) (lf 3482023)))) (node (node (node (lf 42333143932939) (lf 7896134284241535614992) (lf 909818389160411174) (lf 42333143932939)) (node (lf 93696104730989123407757334) (lf 9371846809433940754486) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 135250735710290) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 9076680867865308987406) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 29139004465157) (lf 7822203197156533583896) (lf 9003074050948594499626) (lf 29139004465157)) (node (lf 4228309039) (lf 891801246032773128) (lf 4228309039) (lf 4228309039)) (node (lf 6241755165) (lf 882780298319003656) (lf 6241755165) (lf 6241755165)) (node (lf 3277079) (lf 909820588183601172) (lf 3277079) (lf 3277079))) (node (node (lf 1319057) (lf 7600842270470639566876) (lf 13288226886) (lf 1319057)) (node (lf 14362935495) (lf 10804936724) (lf 14362935495) (lf 14362935495)) (node (lf 974887) (lf 76969169551372) (lf 974887) (lf 974887)) (node (lf 3342663) (lf 91262820859926) (lf 3342663) (lf 3342663))) (node (node (lf 1062952877965025450) (lf 7600842279266732589100) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 8707854107422429315212) (lf 882798994110578730) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576213) (lf 78066802130958) (lf 139104664576213) (lf 139104664576213)) (node (lf 3187075) (lf 11140382756) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 2483134469) (lf 6862873421732043227152) (lf 129749620244516) (lf 2483134469)) (node (lf 3288719377) (lf 7896107278036934131756) (lf 3288719377) (lf 3288719377)) (node (lf 5436465229) (lf 10805198898) (lf 5436465229) (lf 5436465229)) (node (lf 13798732086666477617206) (lf 78070828679182) (lf 13798732086666477617206) (lf 13798732086666477617206))) (node (node (lf 25839664226315) (lf 9371648634557661675544) (lf 1125991174495682598) (lf 25839664226315)) (node (lf 16711622839) (lf 9298086856935755857978) (lf 16711622839) (lf 16711622839)) (node (lf 135254830145734) (lf 630578716099051528) (lf 135254830145734) (lf 135254830145734)) (node (lf 14093889002893308837950) (lf 137448483930126) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 13745439023113) (lf 8043600154838469885976) (lf 1107996566926999602) (lf 13745439023113)) (node (lf 1564857) (lf 141296639819788) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 8707628889501600137224) (lf 8523603999) (lf 8523603999)) (node (lf 3260709) (lf 1062957271447273492) (lf 3260709) (lf 3260709))) (node (node (lf 100067236446375) (lf 7527046288075924013086) (lf 137452510462026) (lf 100067236446375)) (node (lf 1663051) (lf 141298653020182) (lf 1663051) (lf 1663051)) (node (lf 139104396091621) (lf 1098955282677268492) (lf 139104396091621) (lf 139104396091621)) (node (lf 3391829) (lf 111055640870934) (lf 3391829) (lf 3391829)))) (node (node (node (lf 22541129293831) (lf 7600770206279531741200) (lf 111056177938468) (lf 22541129293831)) (node (lf 1378133375436881971) (lf 9371900847131911159852) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 14027432081) (lf 1062957272856887364) (lf 14027432081) (lf 14027432081)) (node (lf 13872528070710259515480) (lf 7231871352502177021966) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 113811198828687) (lf 6346436649659320827928) (lf 7453367404769078444074) (lf 113811198828687)) (node (lf 12819325099) (lf 9372026969911710318676) (lf 12819325099) (lf 12819325099)) (node (lf 14564368585) (lf 78074452492296) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 134148203397140) (lf 3227907) (lf 3227907))) (node (node (lf 1532063) (lf 8043708241229526974488) (lf 7453376426261984362564) (lf 1532063)) (node (lf 46734412161093) (lf 1125988426924900364) (lf 46734412161093) (lf 46734412161093)) (node (lf 761937) (lf 9002920909869565952008) (lf 761937) (lf 761937)) (node (lf 3195187) (lf 1126010965704917012) (lf 3195187) (lf 3195187))) (node (node (lf 101166882300040) (lf 7896044219945569435678) (lf 137455463252086) (lf 101166882300040)) (node (lf 44535388921925) (lf 1318948) (lf 44535388921925) (lf 44535388921925)) (node (lf 17114685615) (lf 9224137725765430362124) (lf 17114685615) (lf 17114685615)) (node (lf 3490145) (lf 13288128534) (lf 3490145) (lf 3490145)))) (node (node (node (lf 109962438246537) (lf 6715398548333900709904) (lf 1108019656671526948) (lf 109962438246537)) (node (lf 16376103093) (lf 7822257255745224917044) (lf 16376103093) (lf 16376103093)) (node (lf 64327135043605) (lf 111061479604298) (lf 64327135043605) (lf 64327135043605)) (node (lf 1702429936633724986) (lf 891790796242960398) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 82209907429036952849055752) (lf 6641602569237720039448) (lf 8707773023381373927466) (lf 82209907429036952849055752)) (node (lf 16980091067) (lf 141304022384673) (lf 16980091067) (lf 16980091067)) (node (lf 138003676356811) (lf 1125974681820758024) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211535) (lf 91262820859924) (lf 3211535) (lf 3211535))) (node (node (lf 10551960982613844549654) (lf 7526983236581629083676) (lf 135253084520516) (lf 10551960982613844549654)) (node (lf 5302198343) (lf 1098966829294845966) (lf 5302198343) (lf 5302198343)) (node (lf 2105553) (lf 639588115316588556) (lf 2105553) (lf 2105553)) (node (lf 3473729) (lf 93461307228182) (lf 3473729) (lf 3473729))) (node (node (lf 59926403964965) (lf 7600878305864728363048) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 909818394999078950) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153054011597390000) (lf 9002920912068589207564) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 3309941) (lf 16509747222) (lf 3309941) (lf 3309941)))) (node (node (node (lf 24740957921293) (lf 8043744265628499492880) (lf 1098969576328544294) (lf 24740957921293)) (node (lf 135252682408119) (lf 9150539923744552026166) (lf 135252682408119) (lf 135252682408119)) (node (lf 65426915254295) (lf 17248911468) (lf 65426915254295) (lf 65426915254295)) (node (lf 139105067245805) (lf 108861181181966) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10182981059645284720644) (lf 9297942723055982067736) (lf 891820483057057842) (lf 10182981059645284720644)) (node (lf 8523341871) (lf 10805641224) (lf 8523341871) (lf 8523341871)) (node (lf 16980353243) (lf 9127100424) (lf 16980353243) (lf 16980353243)) (node (lf 3473689) (lf 1098971775351734292) (lf 3473689) (lf 3473689))) (node (node (lf 10773132750418941878276) (lf 9371765730346996776988) (lf 1126008766681727046) (lf 10773132750418941878276)) (node (lf 48933166964805) (lf 111061479538708) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 1062926485121302540) (lf 15906726091) (lf 15906726091)) (node (lf 3539273) (lf 1062940778772611094) (lf 3539273) (lf 3539273))) (node (node (lf 1062952877965025420) (lf 7527082324569524437036) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 12322848423588720623686) (lf 909820594022334506) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 139104664461525) (lf 78068681179150) (lf 139104664461525) (lf 139104664461525)) (node (lf 3309947) (lf 1125991174495322148) (lf 3309947) (lf 3309947))))) (node (node (node (node (lf 4630814725) (lf 9371630615761105649680) (lf 107757643005988) (lf 4630814725)) (node (lf 7583703081) (lf 9371846803936382615596) (lf 7583703081) (lf 7583703081)) (node (lf 5436448841) (lf 129753177489458) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672183) (lf 765690004797423630) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 43432789811215) (lf 6641539518842936737816) (lf 137450094542886) (lf 43432789811215)) (node (lf 16711622825) (lf 9372080998813587701818) (lf 16711622825) (lf 16711622825)) (node (lf 8120901719) (lf 630578720125583368) (lf 8120901719) (lf 8120901719)) (node (lf 9445881521099733975230) (lf 9224470993237368012814) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 84628054252200188107210760) (lf 7379535382582227583000) (lf 134148203888690) (lf 84628054252200188107210760)) (node (lf 1548473) (lf 891789700690919436) (lf 1548473) (lf 1548473)) (node (lf 17114587355) (lf 891787497708077064) (lf 17114587355) (lf 17114587355)) (node (lf 3424553) (lf 909835981346619412) (lf 3424553) (lf 3424553))) (node (node (lf 1384489) (lf 6715398556030482104350) (lf 9224480033421971603530) (lf 1384489)) (node (lf 12175256455500821782538) (lf 17247649814) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 139104127393965) (lf 7453232280287582666764) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359067) (lf 134148203626518) (lf 3359067) (lf 3359067)))) (node (node (node (lf 40133315338245) (lf 6715371526736136437776) (lf 1107996566926999588) (lf 40133315338245)) (node (lf 1482805) (lf 9371909854331165917228) (lf 1482805) (lf 1482805)) (node (lf 50033618231379) (lf 1126007669787672644) (lf 50033618231379) (lf 50033618231379)) (node (lf 13872528070710125068344) (lf 9002758783581515202574) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 927837191354318991) (lf 6862945483724127797272) (lf 9002893906963499352106) (lf 927837191354318991)) (node (lf 1548349) (lf 9298276023513268551766) (lf 1548349) (lf 1548349)) (node (lf 14564270233) (lf 9224011622776840503304) (lf 14564270233) (lf 14564270233)) (node (lf 3318163) (lf 93461307228180) (lf 3318163) (lf 3318163))) (node (node (lf 1286173) (lf 9150548914451132366872) (lf 9002902928456405270596) (lf 1286173)) (node (lf 1459212463857246212) (lf 88520215789582) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1827037) (lf 1062924286098554888) (lf 1827037) (lf 1827037)) (node (lf 3326259) (lf 137447141425172) (lf 3326259) (lf 3326259))) (node (node (lf 1342097980676988938) (lf 8043708244528061857822) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 42336231399437) (lf 134151224066084) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654084772014) (lf 9395650572) (lf 139654084772014) (lf 139654084772014)) (node (lf 3244397) (lf 1126008766681628694) (lf 3244397) (lf 3244397)))) (node (node (node (lf 2885787659) (lf 7379517363785671557136) (lf 7305676356389798494246) (lf 2885787659)) (node (lf 31339772796951) (lf 7822347327737772490804) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704738771141) (lf 1107996569813041226) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372081034555501134010) (lf 1062927584633176078) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 7674638256168252850316) (lf 7895981166252251250712) (lf 1062942977796227114) (lf 7674638256168252850316)) (node (lf 12684992669) (lf 88519813005320) (lf 12684992669) (lf 12684992669)) (node (lf 6241869909) (lf 74770146312200) (lf 6241869909) (lf 6241869909)) (node (lf 3457297) (lf 11140382740) (lf 3457297) (lf 3457297))) (node (node (lf 1318945) (lf 9371657643955939688476) (lf 9224434994127162933316) (lf 1318945)) (node (lf 5839118407) (lf 1125988427059118094) (lf 5839118407) (lf 5839118407)) (node (lf 1990885) (lf 7305550241306580729868) (lf 1990885) (lf 1990885)) (node (lf 3178821) (lf 111055640756246) (lf 3178821) (lf 3178821))) (node (node (lf 59926403915789) (lf 7896107275837910876200) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 11141128230) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007157) (lf 1107962482066604044) (lf 2007157) (lf 2007157)) (node (lf 3277175) (lf 1126029657402867734) (lf 3277175) (lf 3277175)))) (node (node (node (lf 42334217805837) (lf 6198808653873847435288) (lf 7453367402570055188518) (lf 42334217805837)) (node (lf 3825655849) (lf 9150666024534118629430) (lf 3825655849) (lf 3825655849)) (node (lf 47834326425623) (lf 17248993398) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067049149) (lf 9224263827654508593166) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 47830836387863) (lf 7379508360984463310872) (lf 1126007667169984562) (lf 47830836387863)) (node (lf 12819325087) (lf 1157562552315494408) (lf 12819325087) (lf 12819325087)) (node (lf 14832803997) (lf 1125974681820889096) (lf 14832803997) (lf 14832803997)) (node (lf 3391773) (lf 108856349179924) (lf 3391773) (lf 3391773))) (node (node (lf 1315079681447600132) (lf 9371900838335818137628) (lf 137452242026566) (lf 1315079681447600132)) (node (lf 12101460473106039078920) (lf 1318932) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1925291) (lf 765688905285681164) (lf 1925291) (lf 1925291)) (node (lf 3260747) (lf 93461844148246) (lf 3260747) (lf 3260747))) (node (node (lf 11142112670088899641358) (lf 8043591158634331406380) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 114912858267791) (lf 11409563690) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298262528114529304756) (lf 78070828662798) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 3416479) (lf 909820588183601188) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 90119) (lf 3473791) (lf 1107978974740693028) (lf 90119)) (node (lf 11745452199) (lf 9150404810258172526636) (lf 11745452199) (lf 11745452199)) (node (lf 13893197967) (lf 1157559256062263338) (lf 13893197967) (lf 13893197967)) (node (lf 69827109511223) (lf 78067741671438) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 94568470151309) (lf 6862891440528599253016) (lf 9076689888258703278118) (lf 94568470151309)) (node (lf 8120639541) (lf 8043681238323460374586) (lf 8120639541) (lf 8120639541)) (node (lf 103367511432038939215052822) (lf 1157562559026380908) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9445872510601273245884) (lf 9224281842053018107918) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 47830836371463) (lf 9150395792063801491480) (lf 1098987168514752562) (lf 47830836371463)) (node (lf 17114325151) (lf 141296639590412) (lf 17114325151) (lf 17114325151)) (node (lf 6376087631) (lf 9076545756577952743432) (lf 6376087631) (lf 6376087631)) (node (lf 3359007) (lf 134148203626516) (lf 3359007) (lf 3359007))) (node (node (lf 2751782919) (lf 6715371534432717832222) (lf 1062960569982271562) (lf 2751782919)) (node (lf 119310502125705) (lf 135250735710228) (lf 119310502125705) (lf 119310502125705)) (node (lf 68727060930637) (lf 765688905285795852) (lf 68727060930637) (lf 68727060930637)) (node (lf 3457359) (lf 11408850966) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1543626759) (lf 7822122127965194256400) (lf 909835981346619428) (lf 1543626759)) (node (lf 16174686383) (lf 9150503889449974857772) (lf 16174686383) (lf 16174686383)) (node (lf 7583965201) (lf 141304022384690) (lf 7583965201) (lf 7583965201)) (node (lf 1144050661371822294) (lf 9529753614) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 43433863536647) (lf 7600770210677578252312) (lf 93463991697450) (lf 43433863536647)) (node (lf 34638576115755) (lf 9298140910026889052236) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120901705) (lf 639585915219591176) (lf 8120901705) (lf 8120901705)) (node (lf 1056881) (lf 3355623444) (lf 1056881) (lf 1056881))) (node (node (lf 118759605141657) (lf 9371783742546483036184) (lf 16509747250) (lf 118759605141657)) (node (lf 1515681) (lf 17248124940) (lf 1515681) (lf 1515681)) (node (lf 17114587343) (lf 7305793433487435923464) (lf 17114587343) (lf 17114587343)) (node (lf 3260715) (lf 1107994367903711252) (lf 3260715) (lf 3260715))) (node (node (lf 10920724719606218145800) (lf 6862999530218191224862) (lf 1099008059235991634) (lf 10920724719606218145800)) (node (lf 129207314784459) (lf 91270269943844) (lf 129207314784459) (lf 129207314784459)) (node (lf 9298226494919463764140) (lf 7305676342096147333132) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3211615) (lf 107757643005974) (lf 3211615) (lf 3211615)))) (node (node (node (lf 79791760605869319544422404) (lf 7527046280379342618640) (lf 137447141425188) (lf 79791760605869319544422404)) (node (lf 64324987297813) (lf 9298276000423524368428) (lf 64324987297813) (lf 64324987297813)) (node (lf 1744981) (lf 141300532396102) (lf 1744981) (lf 1744981)) (node (lf 2056315) (lf 765690007481827342) (lf 2056315) (lf 2056315))) (node (node (lf 44531361898509) (lf 7895963151853741735960) (lf 108863060230186) (lf 44531361898509)) (node (lf 4094074909) (lf 9372063014101892137072) (lf 4094074909) (lf 4094074909)) (node (lf 67626341195851) (lf 882780298318872584) (lf 67626341195851) (lf 67626341195851)) (node (lf 3482023) (lf 5503221780) (lf 3482023) (lf 3482023))) (node (node (lf 85837127663781805736230924) (lf 9150666008041444212760) (lf 8707773037675025088580) (lf 85837127663781805736230924)) (node (lf 1026937276964864197) (lf 1157532865903755278) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1810649) (lf 137448081276936) (lf 1810649) (lf 1810649)) (node (lf 3359035) (lf 1099008059235991572) (lf 3359035) (lf 3359035))) (node (node (lf 129205167055019) (lf 9372026940224896368670) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939109294114947084) (lf 141304022384676) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722499121) (lf 9224254819355742208012) (lf 62129722499121) (lf 62129722499121)) (node (lf 3375473) (lf 1107996566926999574) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155085) (lf 7896044212248988041232) (lf 9076563787469136674854) (lf 1155085)) (node (lf 65424633258007) (lf 9298239976024551850036) (lf 65424633258007) (lf 65424633258007)) (node (lf 134154915848388) (lf 129753177489490) (lf 134154915848388) (lf 134154915848388)) (node (lf 68727732084845) (lf 882783597793673230) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 29138736029701) (lf 7379481339386699038744) (lf 134151828045866) (lf 29138736029701)) (node (lf 4228341807) (lf 765686712101060616) (lf 4228341807) (lf 4228341807)) (node (lf 8389369941) (lf 747672307484622856) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 93461844148244) (lf 3293461) (lf 3293461))) (node (node (lf 1319071) (lf 7822194192156302082076) (lf 8707773038774536716358) (lf 1319071)) (node (lf 118211393167559) (lf 91270269943828) (lf 118211393167559) (lf 118211393167559)) (node (lf 16443547845) (lf 9076437672385918910476) (lf 16443547845) (lf 16443547845)) (node (lf 3342661) (lf 135247849357334) (lf 3342661) (lf 3342661))) (node (node (lf 130303739125901) (lf 9372080988917983051816) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 93469293297706) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1675407239156768852) (lf 9003074034455920082956) (lf 1675407239156768852) (lf 1675407239156768852)) (node (lf 3473785) (lf 891803990382395428) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 2483101701) (lf 5829855753602429288464) (lf 111055640870948) (lf 2483101701)) (node (lf 7010555477762724118670) (lf 8043618180232095678508) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966972559) (lf 107762944606258) (lf 14966972559) (lf 14966972559)) (node (lf 8523800631) (lf 882783596853772302) (lf 8523800631) (lf 8523800631))) (node (node (lf 918828892453732493) (lf 7822122132363240767512) (lf 8707773021182350671910) (lf 918828892453732493)) (node (lf 12416639157) (lf 9298077849736501100602) (lf 12416639157) (lf 12416639157)) (node (lf 122060287959238) (lf 1157562559697469558) (lf 122060287959238) (lf 122060287959238)) (node (lf 14093889002893577470014) (lf 129751902421006) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 10256777044238889312262) (lf 7600878297068635340824) (lf 13556596786) (lf 10256777044238889312262)) (node (lf 1056817) (lf 765700456734605324) (lf 1056817) (lf 1056817)) (node (lf 8523604055) (lf 7453250292487068925960) (lf 8523604055) (lf 8523604055)) (node (lf 3522847) (lf 909834881834975252) (lf 3522847) (lf 3522847))) (node (node (lf 3691307015) (lf 6420241643651337650206) (lf 129755928952906) (lf 3691307015)) (node (lf 7969930299079227113608) (lf 10804822038) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1639378441600868396) (lf 909804095509135372) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3277139) (lf 1125993373518610454) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4764917767) (lf 6346391609265000529936) (lf 1098987168514752548) (lf 4764917767)) (node (lf 16174686377) (lf 8043708252224643252268) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 13154656324) (lf 14027448465) (lf 14027448465)) (node (lf 1144050111280234678) (lf 1125977980355772430) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 96217938927759) (lf 9150296712871999160344) (lf 1107978974740758570) (lf 96217938927759)) (node (lf 11585104751533025091626) (lf 9298140911126400680014) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564384969) (lf 639585917232857096) (lf 14564384969) (lf 14564384969)) (node (lf 2105585) (lf 5503107092) (lf 2105585) (lf 2105585))) (node (node (lf 1532061) (lf 9150485864056349065240) (lf 1108019656671526962) (lf 1532061)) (node (lf 2105505) (lf 1157559254048997388) (lf 2105505) (lf 2105505)) (node (lf 778329) (lf 8707754990291166740488) (lf 778329) (lf 778329)) (node (lf 3359023) (lf 1062960569982205972) (lf 3359023) (lf 3359023))) (node (node (lf 96768366002312) (lf 7600878300367170224158) (lf 137454792163436) (lf 96768366002312)) (node (lf 128657491853515) (lf 108862456250404) (lf 128657491853515) (lf 128657491853515)) (node (lf 17114734767) (lf 8707628891700623392780) (lf 17114734767) (lf 17114734767)) (node (lf 3408225) (lf 1126007667169984534) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110512261243017) (lf 8855211853688846254096) (lf 16778215460) (lf 110512261243017)) (node (lf 134153036562613) (lf 8043708253324154880046) (lf 134153036562613) (lf 134153036562613)) (node (lf 64327135158341) (lf 1107994370789785670) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243499579) (lf 9076563774274997141518) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 44531361882121) (lf 9297915701458217795608) (lf 9224263843047671382058) (lf 44531361882121)) (node (lf 12685107381) (lf 88520216551438) (lf 12685107381) (lf 12685107381)) (node (lf 138003542139083) (lf 1062924286098046984) (lf 138003542139083) (lf 138003542139083)) (node (lf 3211529) (lf 135247849357332) (lf 3211529) (lf 3211529))) (node (node (lf 34636696838159) (lf 9372080980121890029592) (lf 1062957271447388228) (lf 34636696838159)) (node (lf 125358554316997) (lf 10805690382) (lf 125358554316997) (lf 125358554316997)) (node (lf 1777873) (lf 9224470989938833129480) (lf 1777873) (lf 1777873)) (node (lf 3375425) (lf 1126034055449444372) (lf 3375425) (lf 3375425))) (node (node (lf 128655344124075) (lf 7822230227550390878248) (lf 128655344124075) (lf 128655344124075)) (node (lf 114912724082829) (lf 141298384650278) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132188794928) (lf 8707754992490189996044) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3506545) (lf 137447141425174) (lf 3506545) (lf 3506545)))) (node (node (node (lf 42334217674763) (lf 8043708236831480463376) (lf 91264968441894) (lf 42334217674763)) (node (lf 135802102669479) (lf 7896125297933001785398) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 141303753916498) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792889672658288700) (lf 9224254820455253835790) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 46732801187861) (lf 7895990173451506008088) (lf 9076861027243566923818) (lf 46732801187861)) (node (lf 4228309023) (lf 909815644542287880) (lf 4228309023) (lf 4228309023)) (node (lf 8389369885) (lf 891787497707962376) (lf 8389369885) (lf 8389369885)) (node (lf 3293463) (lf 93463991631892) (lf 3293463) (lf 3293463))) (node (node (lf 29140078370853) (lf 7822230220953321111580) (lf 1062958370959016006) (lf 29140078370853)) (node (lf 14362984647) (lf 107762944606228) (lf 14362984647) (lf 14362984647)) (node (lf 581671) (lf 882782497342128140) (lf 581671) (lf 581671)) (node (lf 3424585) (lf 909818389160312854) (lf 3424585) (lf 3424585))) (node (node (lf 1062946280693907596) (lf 6715425585324827770924) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898083468) (lf 1157532867782803498) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104933028069) (lf 78067741655054) (lf 139104933028069) (lf 139104933028069)) (node (lf 3219847) (lf 1062940778772611108) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 4630618117) (lf 7526956208386795044880) (lf 137447141163044) (lf 4630618117)) (node (lf 7583703087) (lf 8043681230626878980140) (lf 7583703087) (lf 7583703087)) (node (lf 5436465225) (lf 409633) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672243) (lf 9529638926) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 43431850270731) (lf 6198817661073102192664) (lf 129753513033766) (lf 43431850270731)) (node (lf 12416622761) (lf 9371873833230728282170) (lf 12416622761) (lf 12416622761)) (node (lf 1777753) (lf 630578717038575624) (lf 1777753) (lf 1777753)) (node (lf 17114816759) (lf 9003074035555431710734) (lf 17114816759) (lf 17114816759))) (node (node (lf 31337759301653) (lf 9150404799263056248856) (lf 1126010965704917042) (lf 31337759301653)) (node (lf 1564849) (lf 882794047046451212) (lf 1564849) (lf 1564849)) (node (lf 105785658223678075989245982) (lf 9002776794681489833992) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3309861) (lf 1098986069003108372) (lf 3309861) (lf 3309861))) (node (node (lf 11678318759) (lf 7600833264370896437278) (lf 9003074068540780544074) (lf 11678318759)) (node (lf 50033081294923) (lf 17247387670) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057823917) (lf 1107962482066227212) (lf 132507057823917) (lf 132507057823917)) (node (lf 3424597) (lf 5503336470) (lf 3424597) (lf 3424597)))) (node (node (node (lf 22541666164743) (lf 7895918111459421437968) (lf 13556596772) (lf 22541666164743)) (node (lf 168228903354419) (lf 8043744281021662281772) (lf 168228903354419) (lf 168228903354419)) (node (lf 16174948553) (lf 1157554859760517188) (lf 16174948553) (lf 16174948553)) (node (lf 13872528070710259515448) (lf 7453232281387094294542) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 95668115996815) (lf 6420223625954293252120) (lf 882798990956462122) (lf 95668115996815)) (node (lf 16845889723) (lf 9372081013107238862932) (lf 16845889723) (lf 16845889723)) (node (lf 16711885013) (lf 8707502788712033533960) (lf 16711885013) (lf 16711885013)) (node (lf 3252619) (lf 135247849242644) (lf 3252619) (lf 3252619))) (node (node (lf 1794207) (lf 9150512885654113337368) (lf 891820483862380612) (lf 1794207)) (node (lf 1459212463857270853) (lf 1157562552583929868) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1056861) (lf 9076707886164538376200) (lf 1056861) (lf 1056861)) (node (lf 3227955) (lf 671764) (lf 3227955) (lf 3227955))) (node (node (lf 1400875) (lf 9371846796239801221150) (lf 9076897092324469669996) (lf 1400875)) (node (lf 59928820162635) (lf 2105380) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772278959) (lf 891789696731332620) (lf 15772278959) (lf 15772278959)) (node (lf 3514795) (lf 1062958370958917654) (lf 3514795) (lf 3514795)))) (node (node (node (lf 109962438312073) (lf 7527055287578597376016) (lf 1126034055449444388) (lf 109962438312073)) (node (lf 134153036562613) (lf 7896044232040197341236) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762089264516544363790356) (lf 17248632906) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140204713140443) (lf 909805195020877838) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 79724190736521) (lf 6862963498122637312024) (lf 9002920928561263624234) (lf 79724190736521)) (node (lf 12685058221) (lf 725156514947497992) (lf 12685058221) (lf 12685058221)) (node (lf 16846119115) (lf 74769206788104) (lf 16846119115) (lf 16846119115)) (node (lf 3244303) (lf 882796790993436692) (lf 3244303) (lf 3244303))) (node (node (lf 10551960982613844549646) (lf 7600770212876601507868) (lf 137452107808836) (lf 10551960982613844549646)) (node (lf 5839069255) (lf 1157559254183215118) (lf 5839069255) (lf 5839069255)) (node (lf 1712289) (lf 6272532573176966791180) (lf 1712289) (lf 1712289)) (node (lf 3506497) (lf 3355738134) (lf 3506497) (lf 3506497))) (node (node (lf 33538124898317) (lf 7896026211044618059816) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960629963) (lf 91270270304294) (lf 130306960629963) (lf 130306960629963)) (node (lf 16577896691) (lf 9395912716) (lf 16577896691) (lf 16577896691)) (node (lf 3342709) (lf 16778215446) (lf 3342709) (lf 3342709)))) (node (node (node (lf 42333143965709) (lf 9372026932528314974224) (lf 1107976775717503014) (lf 42333143965709)) (node (lf 1107989974287311014) (lf 9371900852629469298742) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641470535) (lf 16375881844) (lf 52232641470535) (lf 52232641470535)) (node (lf 139105067245757) (lf 8707754993589701623822) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182981059645553156100) (lf 9371729699350954491928) (lf 909834881834975282) (lf 10182981059645553156100)) (node (lf 8523341855) (lf 17248092168) (lf 8523341855) (lf 8523341855)) (node (lf 14832853149) (lf 1062924286098178056) (lf 14832853149) (lf 14832853149)) (node (lf 3490073) (lf 1107978974740693012) (lf 3490073) (lf 3490073))) (node (node (lf 1315079681447624741) (lf 9371846795140289593372) (lf 129755660517446) (lf 1315079681447624741)) (node (lf 40136939708425) (lf 10805198868) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906726059) (lf 1107962482066096140) (lf 15906726059) (lf 15906726059)) (node (lf 3162443) (lf 1098969576328445974) (lf 3162443) (lf 3162443))) (node (node (lf 1433647) (lf 7600869300864496861228) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 93469293559850) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298276040563618513108) (lf 882783596853755918) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 3342715) (lf 93461844148260) (lf 3342715) (lf 3342715))))) (node (node (node (node (lf 1006706695) (lf 5829873768000938803216) (lf 13153894436) (lf 1006706695)) (node (lf 7583703057) (lf 7600977387255553949740) (lf 7583703057) (lf 7583703057)) (node (lf 7583965261) (lf 141303619682354) (lf 7583965261) (lf 7583965261)) (node (lf 140204310421719) (lf 78068681310222) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 43433863553039) (lf 6715326495137909162008) (lf 9076861025044543668262) (lf 43433863553039)) (node (lf 16711622809) (lf 9298140907827865796680) (lf 16711622809) (lf 16711622809)) (node (lf 5973401625) (lf 76974940848136) (lf 5973401625) (lf 5973401625)) (node (lf 2105473) (lf 9224480000436622770190) (lf 2105473) (lf 2105473))) (node (node (lf 84628054252200188107194376) (lf 7600896311467144855576) (lf 135247849734194) (lf 84628054252200188107194376)) (node (lf 1548465) (lf 909815644810723340) (lf 1548465) (lf 1548465)) (node (lf 14967070879) (lf 909801896485994504) (lf 14967070879) (lf 14967070879)) (node (lf 3506473) (lf 108857154650132) (lf 3506473) (lf 3506473))) (node (node (lf 26940786663461) (lf 7379481342685233922078) (lf 15838576722) (lf 26940786663461)) (node (lf 1486230763086635018) (lf 1318934) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9298240007368016167116) (lf 747674509460684812) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391835) (lf 135247849472022) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541666230281) (lf 6420241635954756255760) (lf 1126010965704917028) (lf 22541666230281)) (node (lf 31339638579237) (lf 8855419034664868462636) (lf 31339638579237) (lf 31339638579237)) (node (lf 1522266157846528083) (lf 1157562556342026308) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153058410315284664) (lf 9224119712466432475150) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 113261375897743) (lf 7379454317788934766616) (lf 9076680883258471776298) (lf 113261375897743)) (node (lf 4094124085) (lf 9372081014206750490710) (lf 4094124085) (lf 4094124085)) (node (lf 16711884953) (lf 74768267247624) (lf 16711884953) (lf 16711884953)) (node (lf 3326211) (lf 3355738132) (lf 3326211) (lf 3326211))) (node (node (lf 10478020867438799912972) (lf 9298122867041077215256) (lf 9076689904751377694788) (lf 10478020867438799912972)) (node (lf 117111747322053) (lf 747686058359308302) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827033) (lf 1098953083654389768) (lf 1827033) (lf 1827033)) (node (lf 3391797) (lf 15838576660) (lf 3391797) (lf 3391797))) (node (node (lf 1342104577746755594) (lf 8043735266125826129950) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 59929625469003) (lf 141303619682340) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957100495022) (lf 7305793435686459179020) (lf 131957100495022) (lf 131957100495022)) (node (lf 3260781) (lf 111056177938454) (lf 3260781) (lf 3260781)))) (node (node (node (lf 5033271307) (lf 7527091316375616405520) (lf 7453250308979743342630) (lf 5033271307)) (node (lf 34638307680295) (lf 8043735278220454035508) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206597) (lf 1157562556744679498) (lf 134705007206597) (lf 134705007206597)) (node (lf 9372081034554964132026) (lf 1098956382189010958) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 7674638256168252850312) (lf 9371720692151699734552) (lf 1098971775352061994) (lf 7674638256168252850312)) (node (lf 16980091053) (lf 88519813136392) (lf 16980091053) (lf 16980091053)) (node (lf 6241869901) (lf 882780298318888968) (lf 6241869901) (lf 6241869901)) (node (lf 3490065) (lf 1062940778772611092) (lf 3490065) (lf 3490065))) (node (node (lf 270367) (lf 7379454319987958022172) (lf 9224471022924181962820) (lf 270367)) (node (lf 47834057990151) (lf 17247158292) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990891) (lf 639588118403596300) (lf 1990891) (lf 1990891)) (node (lf 3195205) (lf 5503221782) (lf 3195205) (lf 3195205))) (node (node (lf 90673421238059478307602444) (lf 9150485872852442087464) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121509793800333) (lf 17248337958) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727597867093) (lf 129751768203276) (lf 68727597867093) (lf 68727597867093)) (node (lf 3375481) (lf 1126035154961088534) (lf 3375481) (lf 3375481)))) (node (node (node (lf 81000834017446539126980612) (lf 6346382606463792283672) (lf 107763280150566) (lf 81000834017446539126980612)) (node (lf 3825655833) (lf 9372026953419035902006) (lf 3825655833) (lf 3825655833)) (node (lf 65426781003799) (lf 17249026170) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664527037) (lf 909805195557945358) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 30238247673863) (lf 7600869289869380583448) (lf 909835981346619442) (lf 30238247673863)) (node (lf 12819292335) (lf 725157614727577612) (lf 12819292335) (lf 12819292335)) (node (lf 16980353229) (lf 747672308289945608) (lf 16980353229) (lf 16980353229)) (node (lf 3440925) (lf 111055640870932) (lf 3440925) (lf 3440925))) (node (node (lf 1368103) (lf 8043744272225569259548) (lf 9224434995226674561094) (lf 1368103)) (node (lf 114912455614661) (lf 1056788) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846250187) (lf 76969169567756) (lf 16846250187) (lf 16846250187)) (node (lf 3293515) (lf 882798990016725014) (lf 3293515) (lf 3293515))) (node (node (lf 97318524510375) (lf 8855247897879028072492) (lf 97318524510375) (lf 97318524510375)) (node (lf 122609439695047) (lf 17248370730) (lf 122609439695047) (lf 122609439695047)) (node (lf 9298276040562678857908) (lf 9529622542) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 3506557) (lf 93463991631908) (lf 3506557) (lf 3506557)))))) (node (node (node (node (node (lf 141837671120900) (lf 3506559) (lf 1125993373518610468) (lf 141837671120900)) (node (lf 11745452175) (lf 9371765739143089799212) (lf 11745452175) (lf 11745452175)) (node (lf 14966972615) (lf 1107978977626996778) (lf 14966972615) (lf 14966972615)) (node (lf 8121147479) (lf 747675606019391502) (lf 8121147479) (lf 8121147479))) (node (node (lf 112160656195725) (lf 7379400274593406222360) (lf 9224263840848648126502) (lf 112160656195725)) (node (lf 3825541145) (lf 9298059835337991585850) (lf 3825541145) (lf 3825541145)) (node (lf 135804250415303) (lf 1157560360539963508) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 9530130446) (lf 2089087) (lf 2089087))) (node (node (lf 47832447049751) (lf 6863008534118911098904) (lf 1107994367903711282) (lf 47832447049751)) (node (lf 499769) (lf 88520081571852) (lf 499769) (lf 499769)) (node (lf 8523604059) (lf 9224119709167897591816) (lf 8523604059) (lf 8523604059)) (node (lf 3440927) (lf 135247849472020) (lf 3440927) (lf 3440927))) (node (node (lf 30239724199943) (lf 6862945487022662680606) (lf 1098989367538106442) (lf 30239724199943)) (node (lf 114912455598217) (lf 141303753916436) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930605) (lf 76969169682444) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162451) (lf 1062942977795899414) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2617368583) (lf 7895909104260166680592) (lf 108857154650148) (lf 2617368583)) (node (lf 11879686313) (lf 9298077842039919706156) (lf 11879686313) (lf 11879686313)) (node (lf 14027448525) (lf 891820489163980868) (lf 14027448525) (lf 14027448525)) (node (lf 1144050661371822262) (lf 1062927584633061390) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 43433863667727) (lf 7822131139562495524888) (lf 11408916522) (lf 43433863667727)) (node (lf 67624193450035) (lf 9150666036628746534988) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 639585915353808904) (lf 5973286937) (lf 5973286937)) (node (lf 2105599) (lf 107756703105044) (lf 2105599) (lf 2105599))) (node (node (lf 972878685320454280) (lf 7600959361861928157208) (lf 16778215474) (lf 972878685320454280)) (node (lf 2105529) (lf 1062938032141598732) (lf 2105529) (lf 2105529)) (node (lf 14966972575) (lf 107761266884616) (lf 14966972575) (lf 14966972575)) (node (lf 3309867) (lf 1126008766681628692) (lf 3309867) (lf 3309867))) (node (node (lf 97318121824393) (lf 7822230222052832739358) (lf 1126029657402867794) (lf 97318121824393)) (node (lf 129207314800843) (lf 93469293232164) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007367613317292) (lf 7453250294686092181516) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293535) (lf 13153894422) (lf 3293535) (lf 3293535)))) (node (node (node (lf 92919001391241) (lf 7600833256674315042832) (lf 15838576676) (lf 92919001391241)) (node (lf 93089501971846011145191444) (lf 9372080991117006307372) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 64327403610195) (lf 17248600134) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827377979483) (lf 93468018163726) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 26939175854089) (lf 8043537104443686584344) (lf 8707755008982864412714) (lf 26939175854089)) (node (lf 8389107765) (lf 9372081028500401651824) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694859) (lf 909801896485748744) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 294932) (lf 3514795) (lf 3514795))) (node (node (lf 14832345229) (lf 9372026936926361485336) (lf 9002920942854914785348) (lf 14832345229)) (node (lf 116561924391109) (lf 891801246435426318) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810641) (lf 9003074032256896827400) (lf 1810641) (lf 1810641)) (node (lf 3506491) (lf 1108015258624950292) (lf 3506491) (lf 3506491))) (node (node (lf 1053944579064430763) (lf 9372080983420424912926) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 100344827939107644646129676) (lf 765703206922960934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657395039200706640) (lf 7453376395475658784780) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3408241) (lf 1126010965704917014) (lf 3408241) (lf 3408241)))) (node (node (node (lf 15944059559947) (lf 7600977371862391160848) (lf 9224137740059081523238) (lf 15944059559947)) (node (lf 65425170161687) (lf 9372026952319524274228) (lf 65425170161687) (lf 65425170161687)) (node (lf 134155184283844) (lf 129751030005842) (lf 134155184283844) (lf 134155184283844)) (node (lf 68727732084829) (lf 107761669537806) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 46730922074117) (lf 7527055291976643887128) (lf 135251339690026) (lf 46730922074117)) (node (lf 4228341791) (lf 88519813251080) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 765686706262540296) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 882798990016725012) (lf 3326229) (lf 3326229))) (node (node (lf 1319069) (lf 9371720694350722990108) (lf 9076707920249398837318) (lf 1319069)) (node (lf 117661570236615) (lf 93469293232148) (lf 117661570236615) (lf 117661570236615)) (node (lf 134156258156740) (lf 76968230027276) (lf 134156258156740) (lf 134156258156740)) (node (lf 3211591) (lf 137447141048342) (lf 3211591) (lf 3211591))) (node (node (lf 130304812884109) (lf 6641611587432091074604) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707800064226900869260) (lf 141298653085738) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1675405039931916340) (lf 9076861010750892507148) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 3506553) (lf 909818389160312868) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 4630585349) (lf 6198790635077291409424) (lf 5503336484) (lf 4630585349)) (node (lf 3288719405) (lf 8855274919476792344620) (lf 3288719405) (lf 3288719405)) (node (lf 8191291231262545068174) (lf 108862456250418) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826975031351) (lf 891790796242731022) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1171471) (lf 7895909108658213191704) (lf 11140743206) (lf 1171471)) (node (lf 12416639145) (lf 7896134307331279798330) (lf 12416639145) (lf 12416639145)) (node (lf 135254830153943) (lf 5239505895649074839560) (lf 135254830153943) (lf 135254830153943)) (node (lf 115457138711704186634616894) (lf 134149948997646) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10256777044239291965446) (lf 7822239225953552613400) (lf 1062960569982206002) (lf 10256777044239291965446)) (node (lf 96718788214909369626001440) (lf 1157518572118163468) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376054815) (lf 765686708946944008) (lf 6376054815) (lf 6376054815)) (node (lf 3178789) (lf 107757643005972) (lf 3178789) (lf 3178789))) (node (node (lf 10846928735012546469894) (lf 6641602572536254922782) (lf 134153975529546) (lf 10846928735012546469894)) (node (lf 972891882211819656) (lf 17247272982) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1639371844329504812) (lf 76971317166092) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3293523) (lf 107756703334422) (lf 3293523) (lf 3293523)))) (node (node (node (lf 4765048839) (lf 6715326490739862650896) (lf 1107994367903711268) (lf 4765048839)) (node (lf 16174686353) (lf 9371873825534146887724) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 17248583748) (lf 14027432137) (lf 14027432137)) (node (lf 2039929) (lf 6272640660667535507470) (lf 2039929) (lf 2039929))) (node (node (lf 113810124972175) (lf 9297870665461944008728) (lf 1125993373518676010) (lf 113810124972175)) (node (lf 138001394393259) (lf 9371927887421373104206) (lf 138001394393259) (lf 138001394393259)) (node (lf 16711885015) (lf 7231763262812585050120) (lf 16711885015) (lf 16711885015)) (node (lf 3162371) (lf 180244) (lf 3162371) (lf 3162371))) (node (node (lf 1794205) (lf 9371846792941266337816) (lf 1126034055449444402) (lf 1794205)) (node (lf 9445588753034933305504) (lf 1107974028415385612) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056863) (lf 111059801817096) (lf 1056863) (lf 1056863)) (node (lf 3522863) (lf 1098989367538040852) (lf 3522863) (lf 3522863))) (node (node (lf 101166412513416) (lf 9150404802561591132190) (lf 135256305746036) (lf 101166412513416)) (node (lf 128657491869899) (lf 111061479538724) (lf 128657491869899) (lf 128657491869899)) (node (lf 16174932143) (lf 9002776796880513089548) (lf 16174932143) (lf 16174932143)) (node (lf 3440993) (lf 909835981346619414) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92369178460297) (lf 9150359758868735950864) (lf 1108015258624950308) (lf 92369178460297)) (node (lf 134153036562613) (lf 7896026217641687826484) (lf 134153036562613) (lf 134153036562613)) (node (lf 46734814781461) (lf 1126008769299300422) (lf 46734814781461) (lf 46734814781461)) (node (lf 1702429936701104186) (lf 9224137726864941989902) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 82209907429036952849072140) (lf 9371702677753190219800) (lf 909820588720734250) (lf 82209907429036952849072140)) (node (lf 12685107373) (lf 17247649825) (lf 12685107373) (lf 12685107373)) (node (lf 14832853195) (lf 1098953083653881864) (lf 14832853195) (lf 14832853195)) (node (lf 3178765) (lf 137447141048340) (lf 3178765) (lf 3178765))) (node (node (lf 52228882882575) (lf 6346391615862070296604) (lf 129755526299716) (lf 52228882882575)) (node (lf 1630279) (lf 17248141326) (lf 1630279) (lf 1630279)) (node (lf 2105561) (lf 639588114242846732) (lf 2105561) (lf 2105561)) (node (lf 3408193) (lf 1126035154961088532) (lf 3408193) (lf 3408193))) (node (node (lf 1417261) (lf 8043591156435308150824) (lf 1417261) (lf 1417261)) (node (lf 121509793849541) (lf 882796797234806822) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177937) (lf 909804096046317580) (lf 16175177937) (lf 16175177937)) (node (lf 3178869) (lf 15838576662) (lf 3178869) (lf 3178869)))) (node (node (node (lf 15944059559941) (lf 8043735258429244735504) (lf 11140481062) (lf 15944059559941)) (node (lf 135802505322663) (lf 9150503894947532996662) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426915254355) (lf 137449758998610) (lf 65426915254355) (lf 65426915254355)) (node (lf 114852675792889672121417788) (lf 7453376396575170412558) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 46732801122309) (lf 8043564126041450856472) (lf 9076897056040585953322) (lf 46732801122309)) (node (lf 8523341879) (lf 88519813513224) (lf 8523341879) (lf 8523341879)) (node (lf 14832853205) (lf 909801896485879816) (lf 14832853205) (lf 14832853205)) (node (lf 3408153) (lf 11408850964) (lf 3408153) (lf 3408153))) (node (node (lf 24741763391493) (lf 7527091322972686172188) (lf 1098987168514850886) (lf 24741763391493)) (node (lf 1646665) (lf 107760797122580) (lf 1646665) (lf 1646665)) (node (lf 1941739) (lf 76971317035020) (lf 1941739) (lf 1941739)) (node (lf 3457353) (lf 91264968343574) (lf 3457353) (lf 3457353))) (node (node (lf 8707709976289488486540) (lf 6862999537914772619308) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1695823) (lf 891806195512819754) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 747675606019375118) (lf 139104933028053) (lf 139104933028053)) (node (lf 3244411) (lf 1098969576328445988) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 2483200005) (lf 7895891089861657165840) (lf 891820483057057828) (lf 2483200005)) (node (lf 3288703017) (lf 8855337969871575646252) (lf 3288703017) (lf 3288703017)) (node (lf 7583965263) (lf 1318962) (lf 7583965263) (lf 7583965263)) (node (lf 136905775538359) (lf 1107963581577740302) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 43431850270727) (lf 6346391613663047041048) (lf 134151559610406) (lf 43431850270727)) (node (lf 12416622745) (lf 8855419042361449857082) (lf 12416622745) (lf 12416622745)) (node (lf 5973401685) (lf 6272523563778688778248) (lf 5973401685) (lf 5973401685)) (node (lf 17114816735) (lf 9076861011850404134926) (lf 17114816735) (lf 17114816735))) (node (node (lf 48929945346069) (lf 9297978751853001097240) (lf 671794) (lf 48929945346069)) (node (lf 1564833) (lf 1157532865769537548) (lf 1564833) (lf 1564833)) (node (lf 14967070935) (lf 9224137723566407106568) (lf 14967070935) (lf 14967070935)) (node (lf 3326245) (lf 1107993268392067092) (lf 3326245) (lf 3326245))) (node (node (lf 12215189671) (lf 8043555122140730982430) (lf 9076861044835752968266) (lf 12215189671)) (node (lf 50032947060747) (lf 107762944606230) (lf 50032947060747) (lf 50032947060747)) (node (lf 139104396091597) (lf 1125976880844144652) (lf 139104396091597) (lf 139104396091597)) (node (lf 3424599) (lf 409622) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13745036271621) (lf 8043492064049366286352) (lf 1062960569982205988) (lf 13745036271621)) (node (lf 168229171789875) (lf 8855401020266358947884) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027399313) (lf 1098986072023400516) (lf 14027399313) (lf 14027399313)) (node (lf 113643749955258445950812216) (lf 747675608972312590) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 113260302041231) (lf 6641584554839210524696) (lf 107763548586026) (lf 113260302041231)) (node (lf 16845856939) (lf 9150666042126304673878) (lf 16845856939) (lf 16845856939)) (node (lf 14564368537) (lf 9002650693891923230728) (lf 14564368537) (lf 14564368537)) (node (lf 3260675) (lf 137447140933652) (lf 3260675) (lf 3260675))) (node (node (lf 1794235) (lf 7896161310237346398232) (lf 108864805060676) (lf 1794235)) (node (lf 1459208065542299652) (lf 88520215658510) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 729169) (lf 9224281838754483224584) (lf 729169) (lf 729169)) (node (lf 3277107) (lf 129749620506644) (lf 3277107) (lf 3277107))) (node (node (lf 32438613270539) (lf 7600977379558972555294) (lf 9224471044914414518380) (lf 32438613270539)) (node (lf 51132458688581) (lf 129753177489444) (lf 51132458688581) (lf 51132458688581)) (node (lf 17114456239) (lf 909804095509250060) (lf 17114456239) (lf 17114456239)) (node (lf 3539297) (lf 1098987168514752534) (lf 3539297) (lf 3539297)))) (node (node (node (lf 900812294652559497) (lf 8043564121643404345360) (lf 1126035154961088548) (lf 900812294652559497)) (node (lf 1499191) (lf 7822338320538517733428) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 1062960573539254346) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139105067032763) (lf 78070828908558) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97316510998665) (lf 7527046284777389129752) (lf 9076707904856236048426) (lf 97316510998665)) (node (lf 12685058205) (lf 1157502079175065608) (lf 12685058205) (lf 12685058205)) (node (lf 1126021967399051466) (lf 747672307484508168) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3408145) (lf 909818389160312852) (lf 3408145) (lf 3408145))) (node (node (lf 12819095695) (lf 7895918118056491204636) (lf 9003074065242245660740) (lf 12819095695)) (node (lf 47833655336967) (lf 1107974028549603342) (lf 47833655336967) (lf 47833655336967)) (node (lf 9445732885817342951584) (lf 639588116256112652) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3522881) (lf 107756703219734) (lf 3522881) (lf 3522881))) (node (node (lf 59926403964941) (lf 9371765736944066543656) (lf 59926403964941) (lf 59926403964941)) (node (lf 121509793849485) (lf 11140382753) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846332147) (lf 1062926485121810444) (lf 16846332147) (lf 16846332147)) (node (lf 3211639) (lf 1099008059235991574) (lf 3211639) (lf 3211639)))) (node (node (node (lf 42334217707533) (lf 9372080975723843518480) (lf 1125991174495420454) (lf 42334217707533)) (node (lf 1515577) (lf 8043744286519220420662) (lf 1515577) (lf 1515577)) (node (lf 52232641470487) (lf 17248977012) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067180253) (lf 9002902898769591320590) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 17044108140551) (lf 6715425574329711493144) (lf 107757643006002) (lf 17044108140551)) (node (lf 12819325111) (lf 1157559253780561928) (lf 12819325111) (lf 12819325111)) (node (lf 14832804045) (lf 1098953083654012936) (lf 14832804045) (lf 14832804045)) (node (lf 3522841) (lf 1125993373518610452) (lf 3522841) (lf 3522841))) (node (node (lf 1315075283132653572) (lf 7600977378459460927516) (lf 134153707094086) (lf 1315075283132653572)) (node (lf 12101424440460528091144) (lf 8657715220) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2056427) (lf 1125976880844013580) (lf 2056427) (lf 2056427)) (node (lf 3195211) (lf 1107976775717404694) (lf 3195211) (lf 3195211))) (node (node (lf 26941189349391) (lf 7822230229749414133804) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912858300559) (lf 141298653347882) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040563618513076) (lf 891790796242714638) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 3375485) (lf 882798990016725028) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1543577607) (lf 6420169578360718196752) (lf 1098986069003108388) (lf 1543577607)) (node (lf 11879702701) (lf 7822338316140471222316) (lf 11879702701) (lf 11879702701)) (node (lf 5436448785) (lf 135250735710258) (lf 5436448785) (lf 5436448785)) (node (lf 140204310421687) (lf 891790796242845710) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 25840603750411) (lf 6862900447727854010392) (lf 882798990016790570) (lf 25840603750411)) (node (lf 1531963) (lf 9371927884122838220872) (lf 1531963) (lf 1531963)) (node (lf 5973385289) (lf 8707493781512778776584) (lf 5973385289) (lf 5973385289)) (node (lf 1056895) (lf 2416099348) (lf 1056895) (lf 1056895))) (node (node (lf 119309428007049) (lf 7896044216647034552344) (lf 137447141425202) (lf 119309428007049)) (node (lf 1548449) (lf 88520081948684) (lf 1548449) (lf 1548449)) (node (lf 14967038159) (lf 9127215112) (lf 14967038159) (lf 14967038159)) (node (lf 3162411) (lf 13288128532) (lf 3162411) (lf 3162411))) (node (node (lf 22542605918217) (lf 7895990176750040891422) (lf 16375513170) (lf 22542605918217)) (node (lf 1486237360156401674) (lf 2105366) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 9298240007368016167084) (lf 91268860657676) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440987) (lf 137447141163030) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40133852274697) (lf 6641602564839673528336) (lf 671780) (lf 40133852274697)) (node (lf 29140480991253) (lf 9150666019036560490540) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823237144659) (lf 909835987185123398) (lf 185823237144659) (lf 185823237144659)) (node (lf 9445854497302812229816) (lf 765690005334343694) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1187857) (lf 7527028270378879615000) (lf 9224254835848416624682) (lf 1187857)) (node (lf 4094124077) (lf 9298239996915272777818) (lf 4094124077) (lf 4094124077)) (node (lf 1794139) (lf 74769206771720) (lf 1794139) (lf 1794139)) (node (lf 3350935) (lf 107756703219732) (lf 3350935) (lf 3350935))) (node (node (lf 10478164982626875768844) (lf 9371909843336049639448) (lf 9224263857341322543172) (lf 10478164982626875768844)) (node (lf 125907840344261) (lf 765700456868823054) (lf 125907840344261) (lf 125907840344261)) (node (lf 1827025) (lf 129751499767816) (lf 1827025) (lf 1827025)) (node (lf 3424565) (lf 16375513108) (lf 3424565) (lf 3424565))) (node (node (lf 1342104577880973322) (lf 9371900839435329765406) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 59928551710733) (lf 135250735710244) (lf 59928551710733) (lf 59928551710733)) (node (lf 139654084542638) (lf 107761535320076) (lf 139654084542638) (lf 139654084542638)) (node (lf 3309933) (lf 13556596758) (lf 3309933) (lf 3309933)))) (node (node (node (lf 2885804043) (lf 7600878292670588829712) (lf 765703201621360678) (lf 2885804043)) (node (lf 34638307680279) (lf 8855392017465150701620) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098999269854716100) (lf 1318994) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9298289549712696230074) (lf 1107963581577969678) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7674638256168252833928) (lf 6641611576436974796824) (lf 1107978974741020714) (lf 7674638256168252833928)) (node (lf 16980091037) (lf 747686057956655112) (lf 16980091037) (lf 16980091037)) (node (lf 8389369947) (lf 891787497707847688) (lf 8389369947) (lf 8389369947)) (node (lf 3522833) (lf 1098969576328445972) (lf 3522833) (lf 3522833))) (node (node (lf 270365) (lf 6641602571436743295004) (lf 9224480030123436720196) (lf 270365)) (node (lf 5302181895) (lf 10804822036) (lf 5302181895) (lf 5302181895)) (node (lf 16242262244) (lf 78074720927756) (lf 16242262244) (lf 16242262244)) (node (lf 3227973) (lf 294934) (lf 3227973) (lf 3227973))) (node (node (lf 97318390292621) (lf 9298059825442386935848) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 1107976778603741222) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867061) (lf 134149814779916) (lf 68727597867061) (lf 68727597867061)) (node (lf 3408249) (lf 765703198936973348) (lf 3408249) (lf 3408249)))) (node (node (node (lf 112710479126669) (lf 6420169582758764707864) (lf 7453376409769309945894) (lf 112710479126669)) (node (lf 8120639543) (lf 9298276005921082507318) (lf 8120639543) (lf 8120639543)) (node (lf 65427317907527) (lf 1157559260491448428) (lf 65427317907527) (lf 65427317907527)) (node (lf 9445872513900345131228) (lf 111060204470286) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 47830433718279) (lf 7822230218754297856024) (lf 108857154650162) (lf 47830433718279)) (node (lf 12819292319) (lf 88520081440780) (lf 12819292319) (lf 12819292319)) (node (lf 9298154428528259072156) (lf 7231871349203642138632) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3473693) (lf 5503336468) (lf 3473693) (lf 3473693))) (node (node (lf 3154452519) (lf 9371927859933582409756) (lf 9076897071433748742214) (lf 3154452519)) (node (lf 119310502125765) (lf 2105364) (lf 119310502125765) (lf 119310502125765)) (node (lf 16846250155) (lf 882782497342144524) (lf 16846250155) (lf 16846250155)) (node (lf 3342667) (lf 891806189405683734) (lf 3342667) (lf 3342667))) (node (node (lf 11879702699) (lf 9150395803058917769260) (lf 11879702699) (lf 11879702699)) (node (lf 13893198023) (lf 1062942981353209898) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 1062927584632930318) (lf 2023543) (lf 2023543)) (node (lf 3359103) (lf 11408850980) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p34602 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x227444f85351135248635685d2920b02fc0068009001624141138031036523a6005800d059e1eca470c09d01362672452c4ef09e20d32440c5d9242d1ece5b08b5f065d1d3e1d1840e8e8b15ec2dd45f1914a02644744303800211ec1b142fb885217c42ab42e1913a0264470425b844206ca09fc03b006e00e406380c90016003c004800d0062497412d812b027d0b363479259061d04fe04781650626056429485230a3a14ec28083270636058c166887b119e231c462869f09c2099c09f88c30df21bec36586c10f361eb429c921d0936132446586450c8e49bc46642cd811e059418981590a52149c291853f0a7a058c14a828f24ca04cc440425b82560b34182830305fe0bec18c82e124ba059401d80370072031c0b1800b00121ecc45e887b119e22ec45c88b50d3e0b0404e813d11821be437d852708521b2c36087450e9e0c3c13f825b11960aac25c864d0c92155c46384f311991ece16680310f65246e2ea8626910349ac49745f186fe103a29ac2790a690b36095808f02ca056429485230a3a150429d850124ba00dc01c80c902c6002c00780091102246c43d88cf118e231434f84e104ce04fc46186f90df61b2c360879b0f5a14e490e849b0992232c322864d0c8e17c445d88cd059a1a0248dc08f02ca056429485270a4614fc29e925d007600dc018891b0d3e4994497491b811e05940ac88810a52149c291851d0a02497401d803702c6002c004803112422494493926912352496018808f02ca056429385230a7e14f4932491b9252221c495892f1236242430784e105d2193409f868f24ae1be2490c08f02ca056429385230a8214fc29e82cd065e088449049238bb21892440c08f02ca056429485230a3a140492e803b006e00e406380c902c6002c0078009001a00c49368925110222dc43d88cb118e23141629274910300dc92e808f02ca05642948031001a0024007800b0192031c01c803b24da2494291851d0a8214040b180bf0266248c44049258d3e1a8c4a54923811e05940ac85270a4614fc29e925d007600dc0189269124349944934885855208e2440c905247e0aec44082dd110a091c48c89151106245c174924a910b22144908907124a248c14282ef241924160428d669103240c4408901120a49d6270813d24e7126c92f52718d921eda936c08f02ca056429485230a3a150429d850102c649b445b887b119e231c46282c5027a1a7c27086f90df6099c36586c111861e6c3d6921d09921914326864711762334169926f8bde1a02936c08f02ca056429485270a4614fc29e816302664994493892f24d249ae34f9266a4d306441385267921223ec123891aa4cb0db41c7525d82ca023c018925d0626056429e8122a3c3065c10646e9a3c21ba2931c6c30fc1498609f925f8a721bec3fd87aca4bb0594090426789b6099a91bd23702791ece18a81b28e7b136427a84fb1156229c133c5030f65091e171824684931a8c124873d0d821d3c3ef830f04ce18da3d9c497087614e422a87838f5a1fec3c946c78d8e1ecc29c472b8a7a103a274c33d1d7d0776274858b03ba0f2439587b50f05496e187920f24b31d3492bc8010ffd49563f686e8a4a71a7435386a90d5622c445788ad05e649461638285249f177c928492791ca02744934247857a09e4118830f249e091a928c249061e493e39e87fb0e9d493635184590f261b043d687df0a72120431b524b850a4832924c4350ba5491e2b885a4a48b2c24583832e8a6b0b1429a4bc583d60f7c75f4bc397862f14197524382d248a42a7832ea48317642af453584620b8c29a8246a47f089c197523d82d2048291dc33d072148e62b8855e930f261c14c889ea46f1c0418786c70ea9277e466812713bd48d60b28169112948ce5f38be5065d2f265e38bc9065d26764ce8127113148c622191f7a3ee1ba2917c7c30e4948b65b38b69065d473e1ce91cf037948ae2b1855e824f05a425d8126a45305a40935227a3ea1e2a912c57f0abd488e2c0855ea44315ec2af46d58fb21b5290fc581075d487623b84710a71486e34a85c0a43320043a252178aee157a90ac6950c59484e34a92118aee16e2349c69f0a221a4a907c69f0d25483635084ed061e05143a7920b8ff61bea904c6a50b960c3c3e487cb0ea5481e3c587ef8fb21fba902c4410d771e3c2f486bb0fa51ee63f587b88e7f473c8ea45358e7a1cfc36086c30e9e1bf4187853502891bae3e186ea8ed31ea43b45203a3ae0e82359c6b3000d480603183a1239e06fa8ffc05f03f206fa8fec5f708c51afe35f8728a3f71c9c8fcc0070d761ae2369c7ed0da547de3f68788a3eb1f643bc4723803605ea35ac72302ee1ad438847178d7e1c5a8f3c6ad0d52479a8f9c70f0e3d47c63ad8786a387001c8e1817a8dc31fac37051ef8bbe17748f6c23723c611028f5c7a90f1d47a63e1878ca3cf0f442ce51e5888608e48f1c78f0f521ce28f0c7ed0e6503a60748b82a3bf09845d151dd8e621c3e3f5870ea3b7090411b46cf8fd61b3a8ecc7c30e6d475e00387790fb21aca8eac063073d474e00d8176a3a3472c19b51cf8e4e47363d4877ca3971dd43adc7eb0eb5472606a80b8a38f05e48e2c00723871c3c3f586aea383005c0bd47678fda1d9a8dfc7d90e451c663f68718a37b1ab435382050b7546ee210821b0b95) (ReplayFast.packedGroup 6 0x1ab4354856f0b39099e221825b800e1e343e186b684931ab43539210848f06fc8df878a83bb09148e0413f898e110209ec6ad0d5215d42ce41218d4e14942ab40c989c2140c01c40c7861e18e49318750807710bc9244039a4be051201bc03b006e00e406380c902c6002c007800d006204fc09e8121064e07741238895117a02640a6814f013622d44608905058a10a4193816709f612cc2ab82eb0a4a147c46388cf118a041c45c8293051a232c45b8603059a04b445d424783ba058c14a828f0536096c16b814d029e026c123892d0d4604b4933424785360a3c14a8277048e0a5c17c8267113e2444480893b0942178412482c3058e236c49e82e1057a070448f42e1853624ec147891106460c6c2db81e903d618ac49f80830b3218141a69020852f041c48a86a3025e225a123c29b051e0a5425982e105f20a5c488890112761a8c123812d123d0be614d828f052a23f448689350d46091c096891c85c312cc27d829b051e0a541938167020e243447b891508520bac2ab89130a4a246430182cd025a241a16bc29b051e0a540b1889b113a22b43518247025a261a12dc28f03ba0be417085f104b6026408388e511da099e256829684b7077417c85f1051e0b8414d8295064e058c450889b115a1a8c123898704b6229c16b84ad1152099c09888aa85af10a414b82eb1152099c455425b85f217c4214828f05c20a6c193816709f612cc2ab82970a4a22a4458860f110d07760b382990522096c0ee89d1020e276c258812284b70a640b3887f131107760b3887e824304f409f803b006e00e406380c902c602fc005800f00120034018825b0242225445e8099029a026c45a88c103ba2d8448282d7058b230c16284ad118a099c09788c685af0b5c214816709f612cc2ab81490a3e231408388b905fa0cbc10f923b0111077645b81dd0d3a1aa435589df24a2232a0eec8b7117a059c48281dd11860b1424a84ad097223144658107050a178445c924d05fa139446682df065e080413842c5918610a41758297118e099c46241dd917a12cc45e842902ce13ec2ab851f118a041c45c82fd03ba0cbc10f84fb02ce13a4044814883bb22f415d82db05be22cc4ef81dd09d222fa12dc13d027e00ec01b803102420b14450809904b62392162c13d09ea0b1244fc90f020e24da44bc107121e099c48947838a721e0c22c487b8d3e136c326853910f61a3a445c539241e21ee92b87aa89eb0b5c12542eb82ce13d2162c031001a003c00580c9018e00dc01d813f027a0484175825b058913d627a923e858b02640b188e111be0b1425684b9096623b447888eb0d46099c09788ee858b10a404c814f029a058c44588f10d460a1414b88ed020e0b8443d82c50d5223cc163924e858b059c162855690f713d427d88ef04ce23aa162c2850d46146429288ef11ea180c16688e310f6089c16288d08fff1b2c3ff920e859b0a1435182cc911710a404c814f029a059c0b1808f0d56190c14b86410722176c47685ff0aca041c17d82e111de186c47a869f04ce23ac2f7888b11e50bae018800d001e002c06480c7006e00ec09f813d0242096c175473d844206440d842eb82c6023c470899d05d612b425c84b3115222b445386a304ce04bc45542eb9136494c2148167052e22a439e8897115a1a8c17548978852190c1c886410bb615942ff861b05f622c4455869f0a0e0bcc13388a70bde22bc445c2c709be191c347866d0ffe20043fb48878852059c2ab85250c563b3239ec199035d0bae175873d0aad0bae14286a30a02146429288ab1162180c17982eb10f6227c166c2bd0c9a0b3243dc16705a20bdc19742eb85e60a143518227112e0b16161925a852f10a4925412182ce048209ec13f007600dc01c80c702c6002c004813d04ee0b1417588bd1312257414b829d029a272c46489dc85d709dc14a8299053623ec450888711d224b2162c13d06460c4c13b813f006e00e40638163011e002c004803105d6222c44a887b0132053404d88b51182241491b82c1058a0b2445d88b711660a340e091e0920b1a7c2db88ce91170c9443fc4bb02450bae09e8277027e00dc063800b001e00240068295051e0a6414d82eb1ace0a641478295064e0c940b180bf011e0214043887f03823afc09c8925067e026c17d888a90ff0c8c18d8bc485d7058c170887f01320bac43c889b119222b243fc89910fe237c47888e9829a232616286a3246d0be604e809b113104f609f803b006e00e40648163001600240188905027a22f44c4895d2452053c24a84b7097a27644ee84e70d46498209ec905027e00dc01c80c702c602fc0058009001a00c40938895013205340a7809b116a359c0188127112a23042148087027a22dc464831706320be417e81391172146427881070aae12b446248c9810a0b5410f87b3801600343d945358bae157a09ec87b0016002400682c5027a1be436587ff11920be417e88bb0a6a22e2464c085043e021c460887b0016002400688e9027222ec28c84f1074614d445c84d70b5e16dc13986451192233c2ff86a50d1d492e1b2838ea4930cf41c6523f8a32155a906c4b308c5238647085f085f710a428c88a505f6155c1d18b1789660d324a5c6ad249124be58a8b17065d24a62a08543065d249e19e84f707c9222e44588fd123a14d4486492590f2)) (q (ReplayFast.packedGroup 6 0x1fdc26f86ad0d4e153c1968327024a2c0c2d389468fef1ab4353854f065a0c9c1908125128e038448246cb8bbe093c53345f9824a251a2d3c6a70d561ab4562828b09521aa456382cb09da057c26f869d0aa60cb419581410df61b0437787ad023a14e401880cd11910be616584ed0cda0be431b44f58d521a9c3568ac7059613b43558ac50d3a0c9c19086cb0d821fe42fc858309ea19c42d38a668bf317e426f8b048bf317e435386ad09be0c8419581f31486076c5c745f98d4e1ab436586c10ff21aa456382cb09da1aac562869d09ea19c42fc8a6685c30b84533479382be050a3b1c15f02811b5e35386ad0aa60cac19684df01be21d43fc87930df61aa456382cb09da057c3558ac50d3a15242ee84a10ce2160c36b88e308b201d419883ed114d1b5e35686a70a9e0cb419380e30252251a365c6a70d5a057c26f86ab158a154c196832b0dde23f44a384a90516046c01880df10ea17de01e86d713c5137e35486a70d5a2b1c3558ac500ca23f44a3816109520a2c45a8a670bee1d8c2fb86a70d5a241c4e288fd128e058409684df15321fdc09782e70d962b04382850902a5137e35486a70d5a2b1c3558ac5116a299c2ef82c70d3a04b454c812f1582137c325866c8bef1aa435386ad0d5622d448389c511fa251c193831901f603e455c821b04e6188407488870aca17da46dc16111b5246635586a712352456187811b0ea21bc63f186f0921b154c196832b01620372483c3270632241c4868272921f2ef45c1823f1839221e35586a90a9e152444380e8921b1a9c35685ff0d562b1447e8947051612a40b080650d522b1c34e812b130203a427682cb0bb6050c1618636920f1a9c35688fd128e1aac48386270baa03a635486a70d5a2b1c3558ac50a9e15241938321049e118c0744907920e086a3b1c98109da038447187630231241e35386ab0d5a2b142a78541120e18242478ab8920f1a9c35688fd128e153c2a08ba3091e040455c40e9956603a453349058496299a3f4c1ab009d1d1635686a70e891d0e3f4826b0d921d0a3a0c8010e8123f619683270a9e049247ad25f028523ce3da86f491e315bc2cf48eb8d5a1a9c10585ba91d31ab4353856f0b7123961d8827691c70b2c0a244f58bbe13d245fc8bf185d1b6e37887e30f5d1b1636286da91c3200438248df8ade16ea46dc11d0ec60512468c7ed0fad233e35586a90d4e175431286270bee11ac12b823b119b10fc8f182349183021c0f948bf917e2bd245dc6ad0d521a9c45d88c1158d232e263828c9193037c43a48c3891a1892460c589148d218e35686a906560c8443185a291771ab435388ba917f0dd462348bd9842477c5f048bb8b0a162c52140e98bbe03a245ac3270642092a459c33b05af0b5c0bc48ad8d921b7a453c6a7064e2ed41908b7f0496306411f8a589143095c11a4897882e4822443c46109d121fe2bd91bc90c7158409e81e88f930cdc3e3c2d702ed1dbe35686ab0d5215842fb855d0b391d8e37d87fb0ddd17f636287c88bf30c9c19085a78bb609522d1c5a70ab2168a2f8c63b06f61f942f0c7cb0edd13a62fe855b0bf10b86193832104a9086e10d82e10a9e1524231421b8d4e1ab453e86a9150613a43558a81043629ac639858514e2161c50385db094a153c19683270bc20194040808310c625cc2f887c68bc31a9c3568a7d0d522a0c2748c730b0e178450342e18d4e1aac540821b0d522a0c53a85dd05c20d2c2b28c7685c31a9c53a85490aa613a435386a915061ab453e821b14d60b8453883ed00ca1aac540854f065a0c9c6398587140e0204041886312e6225c2f8c28b024a2462170c585066630d210dc4e90d4e1ab453e86a9150617c435386ad14fa1d8c4eb821b00621aa4541854f065a0c9c43f8587140e0b84431803d110d227e00783368f8f1aa43538a83059613b40b186ab15021a743e348978d521a9c54182cb09da058c3558a810d3a177425087c78c76225c3ef4763843600c436bc32b064e06ca2f0c32b064207ca10dc4e90d4e1ab453e86a91506154c2a4887f0b0e16145038a710f8e086c3b183ed00ca0204041886312e6058c10e84ed0596178436b88978d821bec0a147c78d4e1aac540854f065a0c9c14587c7110f04a448c421b95ea1a9c3558a8114ea12843548a830bba1a7431d87e10d861b643568a7d10fe16145388587140e13a41958321043607cc2f0c0650102218c0b185e090ff13a463947c785120a2c4eb804d1231086e10d821d13ae012c431476389d21a9c3568a7d0d522a0c19e85f194e2161463945e1884a034a274c6a70d562a043548a830a9e152427485630ac231dc2ee846914e9166608e85990ddd13a62b786a70d562a0435686a90a9e15242ce84e90942129453a8a6b0b9b0cf423045998d821bec0a044f5858e19c2274c6ad0d5215bc2ce859f0d4e1524196832109ea13a44b98083029113a62c186a70d562a043568a7d0d522a0c34e854f065a0c9c27682cb0ce213a43fc830905120a2c36089d712321f1c09485cd009a108453544f58d4e1aac54086a91506153c2a485db0bba118c53a44e9859613b431d867105f31f7c175c7fb0ff10b862a9832d0656020406f42d78e2a0b363d48762858b1b2437b42c3a4161f7a15ecc01165207445dc42978aee197214ac06107390a3615491e484ef) (ReplayFast.packedGroup 6 0x8fc76d49e588fa3dc24f1c2390e6e06f24efcbdb0ef21df43ec87a90e6a1efc11a823d048208fc84b89d90bae16444eec6630cbd27661de89d893b7170c1f785bc93b30ed45b18757861e14e493887568e9b1d3418749d7847206fc39bd22f0e6d272e205836c938f035404449c58aee1974331858d0b8616ea396c8010e5926861e981f2933b15a464649898aea07940e5486593662a3c04d88648d6f1adc003491f84060662386c2b70d521a9c386491d923a24b435486a7123d261e06080a893071aa435384d50bb219624c0c24102e925ce43f8bdd12bb15b462347db8f861f6a3f8c7c30fe125362ef890e928f311c63d847918c124fe2a4854109ad24ee35686a901d22afc3248a96926b07042cf48bd926a2e4445e8265179924de329920708851ca639486530e961fd249ac8bd04c609a45ca492d8c9a192c0944925810e04ac05a491f923a2abc3248aac923b1aa43538a91152a191c549491b8d52229c54686471515241e03191ce920b2cd41df8c8491c7004403e485590aa219c053883090af238c41b80a710ad238e04d809d13411bde0af80e3050e047231bc11d06f218dc37b48c98bd617cc2af48bb8452036a3a7c4270e9d13c621784f10aad172e35285ca910f05a40ac4877886e036a0a4c167029121d62b1834890c7158c1a647f9895a147c21485568fef15bc2e043c98666106c1e4414182be0b040a047e1893a03ec08c47c78482091477d46db8a721b6c08c477389620492386c5d90cb51c161a3834b0ac60fa237ac203039918263e38338825304a463b8bb50d521a9c19383210c111b7e1e980868dbb12a4212821d02c600fc069837b0dbe18de3ac87728c6b038c27388da8c132dfc12a824514d117c63e687b50db90cb610e8425019d04a635486a7065a153c19387e10a920cb409486fb0bb61aa435386ab159203a434e854f0a820c9c018812d025604bc54d89c71586049430482e702ba14244a685ff0baa0a2c25486370bea1f74230880106621c142f88153154603ec1c087f6825304a435486a70a9e1524230870d156904a635386a90bb61aac56480e90d3a0cb42a78327066218d45518129006217c41458125129904a635486a716fe0cb42a7832702522bd437a894c8c6b1a9c3548983065a153c19386350fc304a44a68b7f15ea1bd60898b9e8c6b1aa435386ab159218d4144828b13ca01344a646358d521a9c3558ac90c6a253425483810062057c2ed80e90d3a153c2a08b7f18c218ec07187e10fce2ad43f187b5067a1ebc37a8aab02361074275921d0fef123455e4635870200c40af86fb0bb61aa435386ab159203a434e804910ee08742128c61188e1fdc63d86350baa1f842fa87e3067a1b64555807501a51fde35486a70a9e15042ff847909162af22f8c421094a17c237dc5650d521aac2a78549064e0c8423086fa8e1b2dfc617844f18c11c060e98bb48c131aa435386ab1592153c2a083270632123c1398abd043618240838ba28df7092c27446ef87020d2236bc5d5119e11142fa46cb8f6a1c02364c5d50abd1b061c080548ce315942af45f98ac207ca0a1c6a90d4e050a2fbc6c90e19169e35686a90ac2167a27ac6ad0d5215842ba859e89bf0e0402944818d5a1a9c2dc40e98d5a1a9c2a4832d0642137c074814913010b861c08050828715c432e40e989be1a9c3568553065a0cac19383210632050c06f924310ea251c07488a700ea17dc56b40e98d4e1aac3568ac506420c9c3548ac701d21b2c074855309be1a9c356832b06320c8419381432486251c19680df10ea17dc57b40e98aa6137c074854907d2160c35386ab0d5a2b14195831906420c9c27a81432486251c14584a9065a037c43a86a9158e0b2c276815f0d3a153c2a085db0ce21fe436087ad0fbe18dc2ff848f157211f42408b2115e2033429c414381d213d435486a70d5a2b1c16584ed09be1aac562869d0aa6153c2a485410062169c55988fd128e12a414582e10bb6050c453892707d2160c33887f90d821f7c31b85ff091e2ae423e848306d631120a1c15f0d521a9c3568ac709da0b2c2fc814309be0cac190807b148607cc26f83b110c60b8635486a70d5a2b1c27682cb006223f44a386ab158a12a414582e10b3117e635486a70d5a2b1c27682cb006223f44a386ab158a12a414585990bf2176c170c0e105c117e637d86c10fbe1a9c35688fd128e1aac56284a905161a7431d459982be16622d3c6a70d561ab456286a9158e0b2c276854f065a0c9c2fc40e98d521a9c3568ac7059613b43558ac50a9e0cb419380e90062169c55985f98bf21b0e250815f0516038c2cc45a781d21ab435385a7158213d435686a70a9e15242a0832d064e0c6409a812508c2118c4e289470aca03e407d821b157209cc24686210abe0e041d2834881d31ab435385a7158213d426f85530a9e1524196832b064e0c8418c80df248621d44a386c3156604d40748461138a159407c80fb04362ae413986210abe15cc2c083a7074a07bc55880b7114e22ec04d8b508d871a9c35586ad158a0cac18c8321064e490c4a3828b0952154c19684df01be21d43548ac7059613b40af854f0bba038c36b81410d821bf437786c3023a1e5401f845915420cc41c845a78d4e1ab42a78541065a0c642d385050a12140c55889c515720564200848c8b4f))) (q (q (ReplayFast.packedGroup 6 0x340bb49df84ae06624edc2570462064c0cd81748f6b0e84309c46b07de0db22c7c5690c26440430987b50b1d276691391d4938b0da43c5898387de1ef68fa83a08b1f1ef4808857700c6074c45d87e11306163c1ce875f07de0da41b7833721f1260e1dc90f891a3007c8fc48bb802e23423ded0110aee19c40e991231e0211440ee843f0f7747ac38a46138ad21eec13286132052074c3de47eb841606523dec8971e3d1ebe1dc87bd0036163c1f7875f0d2f0da41b783368c271eec13287b50fd6184c3d7465d88160da22c7c063237e47d43d281bb073a163c0fa89da8c2715dc03183930bfe074c4f1829f112e22ec46887e1073e0e7425f83ef06da0da430984ad0c02123c29d853f0d2e0f8c330865d1452175c493c2dd0cfd234600d8f1091770ee47884897847e005c3f647eb8f7609943da85770ce21fac8248ec71003114412188cc8fd715dc33881d3117617fc2bb867103a6225c03189e3053e005c3f5838106d20fbc1ce87750ef620043dc91e90b2210fc2ee8f3e912f0ec444b88bb8fda090411f8f3e912f1fac1c0836906d60d1c20384ab091d1eee2b487bb1f651f6e12b86b58332065c0fa819b0d691f3e3f6817b04ae1c440cc91bf03ea06ea3ddc7b500c61eec12b8199032e07d40cd87cf0fb61eba43dc36f07de0da23edc1d3112e1ad635a81ba8f9f15dc03186711ebe074c0dd871f0e1e26047e847bb8f6a21ec3dd8f5f03a61f6c2bb836f06ca3e9c03183b90f9e1d7c8df87a50376163c0fa85c30b79225e00d8fa690f73d7c2bb867100c621ec3f5838106d20fbc7e88241046a1ce48e691eb073a10fc443c3b1088a0d1a43dc1d30ff63f423d7d01d07723b1c3d6c44f0f59184e2bb806313c6184c14f836910021eba3edc36907de1ef47d3461386ca12b4309843512420e4410081a70329184e2de85b903ea1a1c0dd86130fb61c923ddc7bb07723e9a43bc01d0182002435986d100f920063bb87750ef61dfc46887b923d21afc309844303761a1c25f81f513891fee12087ed846a1f8e8ee817a8f6b15a4308847d0c0e1ed48808f5f08d615dc031836d06d60fbc205836f0fc643e41c086712246074c03187eb0fda001c70a801d19c11fb638781dd1e011fae00b800d19951f8e1dc839d23961f3a3dec1d300c60ee400d87e107391ed6235857700c61ef43dd902903a6278c14f87e322ee090411a87390e6247343c787b48fc7074c03185d70ce244dc00d87e123aa12fc21d865f0676198c3af87a50b211f863ba877f0e1e1afc3ecc1770faf06ec3e8c19b03ea06523ddc06306da0dac1f7836f073a1dd43bd875b23b208d43e787bb04823d7a3e7c3370f97006c7af47c3802605da3dec3b90f763ecc235806306da0fbc7af8241046a1ce439891cd0f1e0e8421d85e68f7715dc7d38fd10ce3175c33847b78d8e201a3dac5e7087647523d8c01906751ebe1f7839c814b02947f547ad80321eae21f86e9a3e20cea073c00101de039c11a86e9021908be1df839c814b41bc84a822f03a6018c05281bb0e4a47645034637894e18da01cc15f00711ea60af92368193057c06447a185d221ea17cc6a105f118d625186348d87139c36146f789461bda3acc1610fc10f2627183c88d230a3c934463b8d4618ea31cc6a30c7118ce3518632828b057c0a2468f8d3e1a3a346c69f0d211a2e34f868a82c71a7c34640d382c6034a067c163019d171e35285c6823b058408e411982c2046208dc161023519b6350866c8cdf1a8433745c98d4a17223a4c7590e911cbe3ac872e8e071d6438147998f6a1e823b8c7b50f311d2e3da87708e171ed438546bd8e961af239dc74b0e751b9e3a586e68a2b1ea428a46ed8f521bb2372c7a90dc91e163e587848f031f2c3c047978fc61e5a3cac7e30f291db63f1876c8f3b1fec3ce479b90021e6a3d3c7c30fa11b8e3e186e28f4b1f643dd46d18fb21b423a9c7ed0ea51b363f686cc8f1f1fac3e745398f6e14e23c6c7b10a711df63d785388ef31eb429c47558f5614e228ac7a70a291d4e3d28514861f1d5418746af8ea60c3a003c6af000d1af635e80068d631ac4003415382ba054a0aac15d02a903460b180d08ee715f44c147518a46221a3a7c5190e9d1c6e0b588ba8d7305ac43b469b82d21dca196c163065905062708140807712cc01d4685885e249a06fc16b01bd03660b580d881bb05ac06e40db82d6036a0acc16502b11a0e35291ba824705a4091412582d20492340c57323cd19fe35486848c871aac32146418d56190231fc6ab0c7d18f6355863c8ba71a9c34d45378d521a0a152c6a90d010a86354867e847b25cc5f841f7834a07dc187422f84ca3dc20fbc7510fc61c6a052c1f50ad242045ee857713ca029471c840b017216f41b48437045e174a052ca43098212fc03181d313c60a94150829f0aee2f6c5eb81f503ee1de4052843f0f1a1e3c3e187a90f7a1ce43be82350a6e08f41209209212e16342eb89dc814b2f6c5eb81f5088a029435886bd0d721fb43a587a90fae1f04523877c814b225c68189d9073a0fbc0528369000e0e0400d907c93b30ec41dc907d07020d1a44bc00d003a001a3bec7390f7e08d411e823f13b2163c44b839c8ef315dc3bb87790efa277c3f687d90f521f5c3c587bf087e291e4e284a10d0e184a521c4430f1e1ea439c8a07846a) (ReplayFast.packedGroup 6 0x9dc54e859e8e7f1aa435386590cb612fc14f92008b4f2d8c0194173806605cc2b188bf11d200cc1b7868111be154c2a0832b064e103c05885a70356014a2d3c6810aa61504207856f11d505ce46f81f50d5a1aa42b788e904ee167c1f783b1039e2a2494e413d848a05e2019c56f0d0231540198bfd00c624d44728c610ac6237c0fa86ad0d52169c2ce8671039e0ec463e81bb098e1cfa019c93511ca31843408c550ac625cc2ba813d09ea19c45da83b107be073c63e8b25125a131c02e801307021dbc1cf8af504761dd43bf86cf0e1e1af403e803302e5239663b88e911ca2ed449a8563027a0f7c592868118aa017435686a90aea167c0e783b107de2afc3ba870f11e12afe340839d18a923c60ee8b7e91cb24d42b188e907de23941ef827691cb2ff459288e5126a158c46f81f50d5a1aa43bf86bf11e249c2472c68118aa2ff449a856311ca4a1249acabf0d02315449a8bfd24ee1d7c3888c2f0d5a1aac3548bb500360cdc19c83b1088a168c0e7817b04764a9c2748c76a54f114c5bf527780c6237c0fa86ad0d5246fc8fa81bb24ee4a12478c1cf11e11f2600d87c8926b24d4952c5750d021ab435485530a92158427a859d254707941f252a18d02315435686a907620eec2d181e516492f9e63d856b10fe2f7249acc2f176a006c3408c5518c24a0449a833918fa1d8426391e908811c362a485410e1a135a55fc3ef11d1233e35586a90baa17d42228bf7119e2f9a544c06315112a7e2b0855e926b15c434085530a9224d41f282b713112a761d88063039e2a2655f839c8edf1aac354876f067a13a2543c32106320ae2542c56f0abd24b6322868111be1aa435385490a8213d40e084d7150a24b45434a858d521a9c5428a9f0c922a72543ca890c8e2a1a94dc75b06711a0694d86810ee54a5623c84428ee7311c63e85690ee631ea340d2950d024a6c2b986ad0d524a842d1859d039e156c35586a7188e2ed42b4801b18f6189c12b87fb18314a8694d929d0d0215cc46f81f50d5a1a9c1ec8c47164a16e4202801500b62d3c0148c1905524a7e8fd81bea53b25cc5fe46818d0230ba94dc573252d4a660cd91d2a52f1ab435383ff0b714a5694a8c768e531ca40df52958ae6120494a83ff12e54a562b986a90d5a15842ce832107b2169c19581e8926b237c35686a90d4e168c2ce81c10ab6196a0a1c8df0d5a1aa435386590286156c49a529395621d82948c71502ed4a3e39c8238a51b47ac166844d0672479c21e528b8aea07940e45277839e49da944c3b125094a1e26384428c43188493d528580c60e72941c2b703994a06630844d18ed291e02c8a4690ef016443b527f8662006c66b47c58ffe1f1293ec3ef073149ee193831904e549e626389d8979315b45e452778762168a93ac57307b20eaa938c05b037549be23d87aca4db016c15489e28d03158c340526b95ea067c5ee48df8d5a1a9c46f52698ae60eaa933c04d053248a2932c37f06952d165a18b450aad498605e80b70446037a66fc0210056337a92fc1f513bd49760888054973f0dbc1b54b9d973e2e74197525b84ae065a92cd1fb0379494e0fa825713ad296600f8a58a4a3009476a524b8476492a927cb21163e0cba926c44d0bd1492e1318234a49310c44905211889a3b7a5c1d2110ebe47d41ce83ef17060db2921c0070eb646f291fc4b7024948ee215836894fb008453e523788fa2b22917c01915461ec290ec4bf0881477e23e91de951f11f45475211866a0dbc1b58b8388d62e0a904c1d700f9481e21f91e786de11ac1b551e187620d3255fcabf0efd477e1328a90a39f003c6724699851e1a6413951c1801e007c35951bd87720cea8ddc1f5037d3b563598b6123ea21ea67fc23919d7476435b4cd799ae003c0058ebe99af33ac00c8cbe988b0fe455c4bdb8cc21964169867e8f5f064435a42db85b6021a2c7c265047102962c780a50f5e029481f47af8ad22f6c2bb81d322d61ebc8a54bdb988a2f6a642c2570ff53116622911693b706ec4ed8234988b09040e9806317e21f3a578c36915e20daa60ec2570fd9276e0fa89da97e3005c79a4be1837a1cde39b823697b715dc338919e97af0e041b54bcd810e087c16dc2db03d52f16551833a977b1c9c16691cd066e21ee43d839c9773005c76a4b8f8aca0d222c7c0a50ad6423a052c0a50b06163a5c1c43f0f161e1c8fa875b073a21ec19a4b6386de0da24ecc9d908852d86551833696a3007c00586b6960b0e84913844095ef15dc3384af1880e123a56bc0251ab12b26228843e958f489c1d04ac584ca2aaa561c25b087d2b061a6844508812afe35f81ba957b0a2c3ab4ab986fa0da24f2c19f13c92ad60118cd6956700344684ab1a3d2110a3c2c7850f192abe25f8442955b006c0068cfe9557090411a4aa38eb6001a052c5830ad60292550c1d302f52a6e0fc81ba95331edc34649dd853e277254bc257152b066c0cb4a93803a1af2548c1130016007c375c10d0dd61ada547c26510012a2e00e91f8950747e439c82349503198c2c84a7d80161af20abc199032a055c538c28f04e50ac61588a7094eb090c11a4a71856a0cba535c2350bce29a63c7873094cf0f741a64a59801647e244fc3b9113d291e060807c948733540078f56945311e423e8f58940f10ac11689208f630ee422787b093cb)) (q (ReplayFast.packedGroup 6 0x53c01b86d9059613b43c986cb24160c3c2e287788db3259c040882a806f053c0128c5500c212a40b085530a9200cc48e88a707c60cc41f480650ede04a407486a70d3a087421286dd01360e743bf84e50f1a1b1406980370d79139627684e512ea0cf44bd4621866201944cc895b01020b2c27688390f261b7436589b50ffa0cf433685dd137d054603f80330aa6152448e88a707d2019407481290b0e1a9c0a8899912b6020416584ed1072086e3c9832d0d8a1bfa0a8c4a9051605842a985490066247445383e900ca03a4094869d01f2086c2fa80810c420874212832d0db21b14931863b0cd619a435781510f191886254828b0aa61524019891d114e0fa403281290d4e20ac16584ed0f2649ec37e85ff24c618e22fac5530a9200cc48e88a707d2019407481290b0e1d14353854f12ce0b2c27687930d961ff433685db0bba118c519407f8aa61524019891d114e0f8c19883e900ca03a40948587071e04c435586a90d4e020c03f899911ba214407c80fb0dba086c51d8a1b0c420d9419e85f5145e02dc519809b0bba2d52496c28b09520be248ec03318e5229e3b788a6920f0a2c25486390b9623ae2fe87e48e8b315463084c70d4e1ab44758bfd0af616e41f78745040e2d3c03083a10ef647a48ec81310abe21fc5ee8441088a241c63b845116fd241e35586a90baa13a463d924b18311b5e09886ab0d521b5a3dec0610f79050e1d083ef02860db2309c613087924163f791bf037a162c32848eb98aa018c1c78131120e0fbc1b6846b123a24b448283b1069a1114630891b087a1e2c8df88ea920b315448e8063120a0e7a496c91d071e241c1f7836906de00cc6398c5500c630bc1dc839f0eea1d6c4618bb4923b247462a490798aa018c48383a1123b131c630490798aa018c482c77f0d7e246c475c70103790e3e4ae890512e62f745fe87010aa6150420788eb0aee31f462a897317fa082c0198c7307de246c48383b107720e3c617491b855230621c7c19904ae06544b98bfd026200cc2a9854f06560c841a4838f009607ac0448b2524da3062482cbdd120a09244b98c7d127e2a1c48e4905988e315435686a707e216fc1058b4e91eb003435a48e9930a275407d88b88e7f098411a470d859a0ce237dc131110118ae2bf9282847b1aac3538327063209c43154131847a3154098887f0d4e156c3558327063223a45f381308b1304b404541318ab21ab435385bb03ea16e41f781310b120ec43808a888b131bec01985890e1a159a1a1c8df154d04c6019832b064207ac2a9823d0a9200cc2c4834307c61cfc0988bf718162a1c49f84c711e90d0e193832106560c64916803318021ab435485650e1a2ea40f58c0504aa0d0c1228bf708a2297c530858713ed23d635488a7154a192448d473f806630042c483b107722fb4386c321065600cc0f585650ab21ab435385bb0b7208f42a9854f0a921504044890d0162103c1c08463068d04c62ad85590d521a9c32c865b0262022a2c4c5590d5a1a9c2dd81f50b720fbc2ad86a90b12196c39f870d056e2c3c1df83190ab21a9c35685b907de156c2dd81f50b121cfc190832706561aa432d82b72466196414f84bf047a00cc2a9854907d21aac45383990ef6476411c82570c1a189c604470d80660adc600458980661c3448288f10aca162463f83bf165916260198c7311e2159433283bf06320c84193832b248a00cc0f986ad0d520954581824514021624532470d847a00cc2a9854907d2229c190832b03e6156435686a70b7607d42dc83ef0d5231f46398bb5164a076c5138a890c8e2ff4511870d17cd23c6195832706420c6447883bf125e0ee4478c033186a0eec59448e984e2189a472c70f02f1237e35586a91552161c512413d802e04f2461c01b066d1dde931877c8ee7476411a423d8ab21a0411e4721a52e1dca11ec23d06420cac01981ea847b156c2ac8721252e25cc11e87770ad23022390c559252e1c823e2c70f02f51c86623855b0eee00cc3e287210ab61ddc0e9856917811c862a0854f0ab61ddc2458721128e1a9c2ac86ad0b72156c3548a371476230c2c28a210746196451a86471339230e01987c58ad2320a390c5590d5a1a9c2dd86a90d5a1c0452086ab148a04a42ad85590d4e153c2a081f50eee122c51c86030b7210145ac83ef0e411dde35586a70a9e1504461470180661c046394721825200a402f81bb0e421b4c05580a90ad20bd4289821d084a1f142e5476f81d216140944681a52e25ca2d3c5851415167e1e983aa89eb07ac042437787621bbc1bb44df8bb2123a15ec2bd09be2ea40eb8b0889bf074c0ed8b0e86ef31741dc8c3c8593057c164807b11e909de905879282e7054c2fb8538828711ac22140338d0231543b781730b4e102c2b783ef069e00cc34088df03ea160c35686a904ee2ff45a7887f17ce1c340308295176a2f740a187770eea009c6308c7d0da61c3c3ad84c7015202fc21184df0b8e1f343a584f50662158c1bb859f039e279227ad2a511c9137e195832703562ed446f86ad127627840e0926b09ea137c47242778ede0ec413b856317fa4a84617476f82e6169c1f786ad0d5249dc388875f0ede158c2b08c2f176a31dc00d92a706760ec42d181cf11e123966178bb5250222fe00d833a8edf15bc0b985a707de237c0fa86ad0d52) (q (ReplayFast.packedGroup 6 0x1704503819486870ee4942432f80361822195c57d07590a4e1498642864f12bc32043218a420c0431185d286330f4493442fb85ba166c29b42f9897a0492177c4bd0c850b5e1ef83488563022c043822901b900ce01982b0857b00cc278427780661fe2129c03305f50946019855683c300cc197413184a60c6c1284037806607240ca819903c20a3c1974033806e00cc2be86450e4100ce01b81310aba4a5c019929c84eb0dbc1b140e983a623d2019c033123631f2019c03318e600dc098855d252e4a74074803306560c840f587010262157435686a70b7607d401b8481080a4a5c0748c7d06420c640dc871f0e4a1ee43f8827507621d3c2c882b91422191c50642758262157401b80e918fa1ab41908319075a12fc32882b90b4e283a126c3c30f5904c601b8131049315e42af423da3d61f4a0b1c17b02a31eec220412980360b5c19c40e9806e16043404037806e054203fc1d724e100de03f803717262e5401b8c55123a1aac3538b9b16ba02945d185d90c4e08f436b825708d620045d0407f806e04c491285d9174621fc2b58b90806f00dc07486ab0d5204a403f8abb0262058a074c12900fe2474074803702621ab43558585156e058e0b19216825303a401b891d0e8a0e3c098854f064e0ddc9148afb02521ab435586a9049901fe3a2824908fa01fc638424d928a16144a4407f923a03a43b782490c1e11cc23e85ff0a1a31541de83b5006e1d14355869d064e0c6456786c7100e01fc13989af05ea1a32124c46b0e8a09242388c71047a31b2124c74508d6092448e80e90ede143462a83bd076a1a7436388070d1509265698ad1047b1aac353892282c7153c2a084de8253044c5c540e98e8a31f42a98549006604a41f1838f02621aac354854f0a8203a41b5834b091e176445a91fc81d30c9c1c785530a9200cc09483e306560e040d98321006e03a40b181eb047a0d94124423d871e0db435486a7047a06544868621010908f601b891d064e0c6411e8275117a1ab435586a914f629fc2c38a0482c7154c2a4803307c600dc1c781310d561aa42a78541064e0c8418c8151244a17642eb8273091e09341b5887f067a22f45398a7f14a2178c48741298e8a0c841958033123a00dc35686ab154e237c0f58c7d006e04c43558327063248942ec827314de21fc45e40e9923a00cc35686ab0aa61524195832107d207cc1a14083889a1eaa01bc037025218c404182f918aa247407480a50df6153c1938125006e04a431882bd01060be403287450d52150418c848f0cda09cc6108b870bba0bbc13b85df02c624f407c89c28bbf255c07c888e82c71d1416584ed0f261be492b816284ef0bbc286810702021a3c457887910060b2c27682768bbb0af40328631025200dc3a286a90bba14342fa85df136203ec48b45f592a203ec44145df8e8a0b2c27687930df2495c34545dd94f225c44888801125903a65b480e90c023022074c31906420c9c195923317ee04c435586a70bb2233c3138625180a095c2358800810704c4074808309cb1764912408381d20af40328631025200dc48e87450a9e15241938321127e31c427281391716309414f86d71912093c231808308a2090c33591ef0cd21e4c4d385070df20bd492b868c81d30c9c18c8273006e1d1407485410a9e123c43f803702621aa41938321244a15fc45e85d7056e093c0e581cf0bba180c53c894d149d17766108b87190e2f0400b87fa857b04a462a81310066154c2a785490a820c9c18c83e9057a177491285d70bb2123c139887f117a0494231834d11e2242c4d580fb14d9177601985530a920fa43a28c55166a0174318893f02521d14272813918e230945c5829f0bea1ce411b82390b1e177c12b8c8d1232322215ec63102520af417cc93f150e04e215ec32b064200cc0f786310aa615241f481290e8a177415e82f88bbb00cc2a9854907d2247462a8131077e23c45908b0f16260d341a480a5241a1b5c59842f98a9e0c9c09286a90a9215041908961144e264c46b828b095203ec510848f0bfe0be42ed85dd0bbe118c12789f68cdb315448e8c6d014a2fda318c1510d521a9c310c12f025a0a5a2fac91d0e8a0e3c62a8131059a296457d86ef0f6230f22e2c09b01322a22272c0370e8a1aa42a78549064e0c845c58c71184a139436b8c89049e118c121845114c1139663886a90a9e15041938319091e3234139847d0c0a29e2196c0d500a105463a28c7c825715fc15b81ca82531d1403f8c7c81d3180464640838a9e15242318c890bba177c4b6407f8d521a9c09a8133052d00de2a08319025223f401b815901060b2c03f40838066154c2a4891d114e0fa404783e30662019407481290b0e1d1462a86a90d4e1a74095808311261b640b084a9026a04cc21286dd065a25fc14b84e5115a31c4260853882571a9c095896680ff00cc2a98549123a229c1f4808f00ca04a40748745027613b43c986ff0d961b143fe832d0cda176c2ee807f010217d203fc6a70a9e15242318870806f00cc2a98549123a229c1f4806501d204a42c387450d4e1a7403f80371162224c46e815d059613b43c980810dfe1b2c905881b0d8a1ff410e8425065a19b40a6814f061e18c43bc403780fe00cc2a98549123a229c1f4806507c603a409485870e8a1a9c34e8161051612a40a88621029a) (ReplayFast.packedGroup 6 0x245a4bdc009148d0c8e2548a34835f15cc4bd41ad835e0c8c0d649318af624c2148c29102491a7634e86ac914f176490a438f8bb20e3a335c2050cd51a4617e8690860b16041d642ef860a229a14ec29d05dd0b5e2b182d685f30a7417c4a658b020732528c4bb24cd29360288a4585320492157c57f055d29060bc8241047e380238ec5470a9a10a41a483470aca118a2f8c3d30dbe04bc1d645c98e961c72067c425019e17c42e44a3b894a18e251cc4f3054928de10a85ca8443088417e8191041928d614586388c8317fc320491589520a2c48a4a338ade25b235dc2410d7610fa517c6950cc10e2e1c58050937716dc14b486d82d605944dd886d0132293249dc405127509ae07c827d04d5289e20283ae8b9308742e44a2589522af2511c57307b20eb2510c16502ce04e2504c03f1411286e8fd9270942308140ca4a0f839e072a0f7c165063e15542a5832907d207bc4c940c7851612a40634a0d8fce18ea503c5fd092528162bf865e8eef1a8c14584a90eee18e2500c555065224824f0c16b02ce0c7c19488c093a316dc33049c388f22b2227ac329063e059c0b584f4843f087c0f949bf86d20db41b7846b111d26d64da8ecb089e407a4dac44d08a23afa4d8c1d102ed26be02f8a9a935b145c24649a182c2057423d810a933b080c0ca45bd8af616f24ccc4990a1614e24bfc05501b911762c083aa88b7116c22e825092f70f441d6497583a6237c0de49738af6081c0e64971a3e605ea16ac2d5049525b62ea8a9e92cf0eb421383ae92c3018c921495d8ae2175c339865e86271d44258831302491aa600786a892b7113c19c876123d2251a4abc7650f22000c2278947072e0cea4a8c23f129b05ec11b81cf12970a7c0e549498afa2f6a4a3c44f088124ee2bc83ae922f0c6428c83ac905f175c2b09224812b152c2a1809509ae20bc24088b58afe081c941448182d6059405b80b50816082c240482f8a96150c04a84d702d6059c2aa88f10256028c04381e507c60254478854b0a86317c26b812b182e073c2bf84bf105e018459b8b3b02c611443388b52905f2dcc5d7816308a219c462c40a3814601640308b1c81472d2402e8afc812b20bc04a83a302d6059c04380a2905f101404a40a38a86025449d834f074e317c2a88325062e217c48b8137039a12342db820504e222d402c882f01461754316494582ce05a446980e312bd24fe0b5816511fa153c4304163800608fc0b1493b812a0ffc49d493d95fe016459b493b812a0e8c48c8405106524660b58167010d02560b58165016e0252430cbef00b62c6204ac8610aaa0ca448c8b4d00b22c8c93a89211262305c192831f06520c5c5ec8271173a098404a4935853e08da498c2050b7924be0b5816900a124660b58167063e0ca442f927509e921860b58167063e0ca42b98581074a243c42f81eb0119217e48c8b0d00be2bf2417c05910c1028623e91e4812b05ac0b2809510be02444d6409582d6059404a80a1105d21865a08b570aa2150c192816b02ce0c5c2478b3904e611f41328860925b15b42b48bde924715442a185550a962d1402f8be88edf000c3b7491d8482246e332920481472d1c0518b3c9233016c02c8b3e922305ac0b2816702d22442419cb1900b22d1a051cb5316722cdc04fc47b04c22002049c16b02ca027c05180931065245e5888059168124462ef806703e1243e0b58165016d24362b68bd4921305ac0b4804e817705ac0b28207080a02ea47ec16b02ca100405b486190c2019c4b848f598860dd40cf87c891e323c40318061167d23c65f9805f1691237e00187e3046d233e49085bc916b15b45854481890222d245ec8cf1179237611f8236919f018c02d8b1c917b2c3402e8bf2916b0c9418f8329062e2f245f7448180c6120217ac51305ea0552458c405016d216e172830e906b05ac0b489d1121200f442d4817864a0ca40d5465787b2168c32b83ac83e320d407c881683db07b418e81f08c1300a41f886090d6522be02a804f095a10dc1284493843a10942e54491892614f424848ad8aaa15441c548a987660edc3be473d851e1cf2453c52902b1224e25984ab06d5223e21f91f10671220e20083aa8b7f0db42de85bf0aee0c8243fc94b2476248243cc57d248121c62bc8851880a0eaa41cc47b087d20ae3738764903710dc06e47f98522065a3dcc4b90c490bee27e82fa8edf11342a9474f8b020bf417b81cc8e8b0a5c33085d70cfd0bee17d853705a6072a292c5250602174a390c5b90e03170411289208df716041d5921f0deb0da41b686698a2e19a2377c6650bd11b762638b048db307d40e446d78af607220a4c4fb02911ab6105819887d713dc12843e787d6151c1f346ab87a22682354c375066d011608980448d4f131c323469d840615ec2d3c5a70de91a2e0e682cf03911a060fe822d032919b62bd81ca8cd715ec2e04669895a0af2323c3a1244e110a318c57f040a4a0a157c2af039518863af8609a3ea0a52300c44f1d7917d61e7837f04a117760e685a7832a072417b828f0b090bfe17f852302b1161e2c081ca8b0b089c16781e08aaf05ac0b2854e8aa7150419d454f840602d22a4c05f0d7915068f8844089e3081c0b581650169137e0b5816502d224c440b809b1151120661f856d17a50ef61028198871f1a5431243778b76))))) (q (q (q (ReplayFast.packedGroup 6 0x22c16a84e905ba14da5a7c559075a38f40e78b4e9c7b006c6fe8e59089e08fc584871502f538ee2ac88508be315642f880d512fe38366628a269beb006c227823f116533161d18135016d25fe1d6812f010d17c62ac8e250be239dc6fb8e71166a22841e98e628be338945b485591482167c2f883d305da05ac06b83ad097e146409784cf04a2022c1c481cf068e111425b897f033605d438a91eb08823a1a520cc8d114238947288e691bea3834228801708f620e440091eb04c2290471949e193c23022646c8a11cc932262b48e6a990f1cec3fa4c838f7604f263fc03501e51aee1ba844d0d7531f61ba844f0d771aec19c4a4581aa291263dc4532349291e2288a4698ef15b47f54a45865a29140294bcd81aa2f344e3482b802e091422980f3105622fa639c559080a0eac1e681de98e3003400b8cc4919f1584380c5590d2a1c0490941df8ac2156410381df119d2aee1e98aba966b114400b83ad097e2cd42204c6d889a113c7914c6185860c8a62ec44f0aa5315620285538ab20ebc1d584bf0762154a623c02d04b620e261ec5ed0cb530d62558460985f14ec2a2848c92530784494855109190f861f082509307260c1b64c258e6208d243dc2cd239a21ec4614c21859a47ac60cd2070671302e741844d1cf9228609888a09813059c0b5808488cf066c2334c0583a61ad2600c73923b52ff601691f897ef131c48d4bed8cca19425aec55b16b92b465688e7297cf1cec5364bdda3c610fa5e4c56d1ce12d3e097808a91432aa44504a4196d21c5439c8b4f14812f066758236977b0dd45b04bb58efe0d4c1ce4ba9841206625bfc55916fd2e8e2ac868b040a077c0cc81cd05ee07825d0c19914e20652554ca8715510e161c2836a94ab08d408080f2949f14ec29e84689353151c2a68468934b1a5432c45b98ab615642dc85930cb1268e3b2833891ef293c4d180fb11ed23e652a89a501f623e2480cb9f135203e44804b9f820e040444d4b9b91fe03ec4d34b95824623fa2e7c3f90b9e16fa5b4cb691c0208fc72e4a4182f229045b48e5c865f006c19c87650e76156410281c9039a073c14f832f0472066c0c9c25703252e4e0bc8b918ee61c4a59cc4f305411a2e102868a923b39cc2b48e909143247459c88a11d0d2e2e0e7829f0b0d2e1e38b873b16a92dfe10285dc91433a3c19885671c4a006c5b48b7f0eca1c5c39d81790336065c4508e5896ff2da400d88bf06720ec41b7836b06d211ac2d18787087d168e387878f02f205ec2f4819b039e198c0ca85af0b452da612082451be52d8e1208b5496732ce47434a6994d217a25aec6950c4d2d6638a8b578e722d565a7817896a722fc35dc76123d220e22c5c241003610fc35d87870e1e1d6c0bd858b117d2d168fb810c96130b348f58b08967338941988465167237f47478e73048a006c5898e150e2e11ec0ee81cf16892d3e0cd925b04692d1658986e701ea04ec07985690f5a10fc1d884eb0f0e02343ad878f0672179c1a9841b0eee296c280842d081d2ce671283310ace0f6451184bf1d1e37f400d8947166b1e1c370870f14df09145374b318276022a596c55916531e1c3c8870f164b1cec4a84b21877248bc1b087ac954f1a545534b1380322c3e3c88765161310fc1aa833896070e0c1b44afb89de13dc1d64af587720e6248ec91d155d2b4e30385e6955f3a442b58e3895370fbc55783ae923b24747128a9b1d0d252e3b2894a959f2b3c1b64a9b950e38e473f8e8f1c2a2a6c72c4ab7848205e4552c70f0e62476a0bfc063000e47e4387872702fd2a8e5de818b037505fe03181d3037605fc0bb494b973e0ce2119c1cf129608ca54dc01b0056239439c82cd23d647e445f8a89872e1102536c18304692396120873e88cf2394398446588ce1514232491d923a2b44711801b1c6e395c7458a891ce20ffc93a8e1314da09843fd4971855225c2544c331157a159a536cab71c8925c60e9897112e9247648e869509aa2a9a48ecad1066215645368ad3153624742268a891ced2476551891d24ea0ffc7394aa38036156472e8e5307fe0eac1d78aa5076212fc45f876f154529b65688af5157a2a6c48e844d1cee2d4c536491d8ab2247425f83ad075e0ec41ff88bf1cee39ec73a8761048219943d3924c923b156422087870eb622fc1d883ab07fe39dc73d891d1ce92bd65a08a6d1ca52a9e5118aa695a738bc70c8e3b1c6238f42268241055208dc8f68739097e0b341d683b1117d2b462b68e388caf262493a928b03ca16bc32b4aa78ab6156455383ac959f16dc31642af839e225a0f1c1e3055d2afe0fa85c0957b0f644c481e50b112aee1ec8566956f074c7444aa99bf6114c7454aa787ae2522552c001005629e47074a9d87fe49d254dc3311c3e2a261ff92750acd2a1e226844f1c0129fe25f8a7294f70ffc1d586f58dea0eba53cc3ff137d29ce1d883ac94df03d40ee813b039e022a0ffc3b106de2d820efc1df03fe0722493c4f3124d29b61ff86fa948f096c22040378aea00da512c161144924560b08914818f05840634a3585ee09ca304c0610c110b2627582c88c6f058431b47a18a0e1e823bbc1610eed266620a89988caf15c432b45f586fa17d22eec5dd03311c7602d920885db109c38e40cf843a033a135c2ed04d526c600989b0934300b44d0491787a2) (ReplayFast.packedGroup 6 0x3e12197c56d015625fc6fa8b53065e169c728c44f16250cbe1a7832e96a700a48fc80591b0636fc2278b52966b15b42ac8eef1db613a6102868b0392065411381f2815702ac2748bf1207d13a627485651ca200a42b180ab24ba2cd402f91f90e2a446c807911903a6077477f525d8ab213a41e983ad0aca3944014856301562cd402f91f90e721c5492e84d5025e3cd40458243039e08dc8e182a9208949768219275234927864f090d89ca30d3c72844e989d202ac8a54b35966a4972274c0ab09d2445a92ec0ab21b113a6274834f24ba394293acaa11e7149a6121873ea4bb02ac59a84e9233e00a492e92690ada423a935cceb11c949a612184530ab6156493487390fa6482411b85e91ffa0a7c1548663208a135432f52698032499e01491f900be436292ecec51dda006c120805f23f21ce45ac82351db20984757525b8ada425a929c01b00323ae2925c241169d48ee1d88a6ea42b13541d74c73802e08fc0bc44e9815640fc1a7921509d202ac88b840518e648ea921c569234148ee05585610ab20ebc26a90d91e6a467489691a2a467066c05f8052a42b4854055903ea42b2cd40559214a45b074c38a87270faf1f5c8e952278e4e06f290bc1d323854856014856d211e452c79a911721b2482400d805f23f138ee0cd925c969f1c5439c8ad0966b02ac4f04b25912e098484749d18ab213541d7855b0ab213544e849e18ada423c62f8b7c935f1c9c4d7497f802e24be2ac87171649169e61685a720f910f61ec8b3482c745442b0914e815702ac1e98565087a15640b18f5f166a3f420b1c559087a02ac2b2856307a624bc1d6847b09aa058a497d047166a46aa0b1c0ab069e0f4c71d80290ab2167c1f783ad097e110c3c4876706c60dbc21e808f169e15941a38afb08c612dc02a878b0fde47ac90a856912fe035c2b189e1025e022c0f5831b0356485c59a892f2022058c8265217a246482482452158ad215b42ac80ab07a610f42b189e10aca06d45be892f166a425a546c56d20f902ae1a780ab151944b600b8e0d847e25c2055c0ab1f4e00a421e80ab1c1a44b45208017242a1e442a490b6a42b11ec22184bf1446453a904c017240f08fc5ac520180be42da8fec245238544b605590f9087a02ac89690b700be2ff48fdc017203944b621e80ab0e2a42dc80e8aa1802e08fc5504e0d8ada30b45be907c9beb1ce438a85591747005c4a84b7d9746081455dc199051e065221ec43d069e2a3671d84e90ada0f4c055907d080a383410587eb12b702e41158e3c887b10f42b4856d0bb602ac2ac8f111e022dec55d8eaf0ac62df41d6847b1e7a017c25f84cf09aa04dc2218f4305421e2c33282a9120a2a3221ec0ab03bf3cfc2b28f1082c70aa45f6411f880a3852055c43d069e077c2ac80ab075a058c00c84bf023e251c3c880290a9215b42b4875c887b0d3c0ef855901560eb40b1897f02d600a400c84bf089e047c23d843d0f2215242b4892f98ee412c8fb8ffe82c73b1c08fc34f03be156405583ad125e25fc0b5844f023e006c014856d0ad22c4c59a85490d7a12fc097808b039e058c896907323ee42aa497cdf51d5d047e2ac80ab125e0d3c0ef83ad097e047c227801b00522c4c4a385491f2e2cb47c2492f9d5e047e2b0801b0ab202ac1d683ab0a3212fc1a781df011e37d4227895b169e25fc1b7892f085a133c0978b1304a2022c38b811f039e4a6402a4df58036156405583ad069e077c23d84bf005215b42b484430f22099c2a4809516fb3b6c7a091f71ddd2de60cb925303291d767a88b8d1eca47dc7a94449822204321b9c01b0ab208fc6fa8951046a066c92d8f6881570ec41a781df00521d741b983710ada15a41a983550f5a3b1c757801b07621eb41ec83931e022dec79e8b7d16f23b6c7a091f71dde074c02f86bd0d661ac41338791237e02ac21f814f08921d543cd84cb055206f28fbcba3040a09b40cc40ab8da64954055475d87620d3c0ef80290ab247dc80888c30eba1d843b391e9153611ec7cb51f787620d3c0ef80290ab215b48fb801b11862d843ae87650ec2017c3b387170e7647a454d847b1d5e08fc6fa8951046a066c92d906095372a6c1b151f787623b1c3d691f388f63d7a055c0ab24be043a4e8c62b056e27428f8c5590e41478e08880f283bf38ec27491e303bd47be2ab85a78ab2080e10185a7123d478e2028e0d0ab20ebc25f801b07623174665837511861d848f48443203f11ec75743cd8e2e1cec568428d889a154a0efce3b079a13a47288559080a077c1d784bf0ad231dc808904b1ffe1ab44678f5f04ae413423d828c9c1b03542ac8e0c9ca32aec71d4e3d832a066414781b29c7738ec2744a41a03a158c823458b84da161229bc44d0b1513a62748e7109d2387c52085368f930144027836f03361f22520ce530aca398c2b08e751bee006c2ac823f089e29044a384bf075a0ec419d87650e2e1cec0bd895103a6390a520c23f0f0e2cb43878aa11c8514de27485590be2228473183d3169d13a6520855909d214dc5a74a418ab217c45a783d314812d3e1d683ab12fe10b409782b089d317c427485378a6e3a1a568c559129914de1d885651c4a0cbe73385611bfa39645688e3d0f5a113c74681d306aa0cbc72344e99d0e17c42b28e25169e399a08fc545096e047c25e84d5025e)) (q (ReplayFast.packedGroup 6 0x24bc6fa895723f14ae63ae837300822a5c8689035256f090c227892f165a268c6fa87650faa270c4a3843f06e21b9419d85e70a0613743bb80f28ebb1d7479a44578f2a115a93bd19d0ac2467a937c56121a91d7677783731b062ed4757844d188e01843ae4d839e7a158479f4bb580823caa55fcf2f0ac23cb254bd18d0ac2463a3aec56d24ed1c6e34a8abe846708fc38a8233152e31ca1b9c75d06e61c6a5a7cb610d7a2ed238dc3310b064acc81f80410e360ee45a787ad1b0611ec7b14b4f9b063b2a38dcd8d20663b0c7ad83c324dd0dce3ae871b256e0ee45a7805d06e6375295bc041256e43423aed2b9008240fc763903507721eb42b6856908f61d72119c5590e2a1ce4119817aa5734ae45a749a38036113c4bf89a2a573010495c90d100c20ee42b68da121b249bc77752b98ada010495b8061003649dc497895713c14ade00d8f2b1f7e460c596844f10714ad62c183312567176c2b352ab889a0d625a7c04125562d3c8fe90d0a55700a4017802d1b412d3e00d804123f22d3c11f8f2b23fb006c35e87650efe0ee41ce83531185362675f8d88a0370054955406983ae06f2020c069008240fa2e4d0430aca406a034c06900823f22055c01723f901a603485c880fb44842b0912280d300b4055807d048201a457dc01300b607448e1407d80822bec01680ab0082006c034805b17fa1c5403e40ab808202ac7e45233a12247bc7444b258e1e31ca140c1db238502ae140804121b215b402080ab2296158c274908e95f7467c2b2914a95371ce411f9209169e252611a87c384c2417a3a7c74f1dd901f600d80070eb61acc368919f0ac246741e181db16c21aa403e87c306de48cc69c428185021722035c01b048a01aa140c0690502006c0208949249643624a4c24100361b941668bfd00b201ac776856d0e9d01ae22980f500d60cea3a7cdfb23de3b62140c2810b93010488b428180d201048cf80410ac2006c0168f3521b2467411f81db164a470c8f780591d0d01a602080ab1ba9010602080691f2d09361e789488083093403480410ac643e2020c069008240420d2c791107101063a792b3005a11ec12685590ace2bec02d81d1002647e435886b30d7a470c38a87670da21e444d8883915360a04222849f06de0d1c1d8807d08460864020856d06f617240d2474f80d202ac2b6874ea5671594126806921f13afe00980111d7d4abe2b08565151a13a485b424d849a01a405592aea563113c95652af9e0236ec008844f00b64ab61ac86bd16252bee0348afaa55700646b3529d889a20e2126c069049941ce8558e5d23de41ca6d0d29d1f0936667728df323de3b4a59acd991b4247bc6ab474f8ab2305c853906f040a1a2c0cc84e90e9e00da1aac1db03b9093657d8015255609342b088250aa64ab47808b130d7a00a408f424d81562cd400a844f18ba2c4c95686bd00520d841268354a55b016408f52ab95f615b405592ab089e20947778edb0ac213a2955c015005a15b441c87910d7a016493dce59214e47bc8374afb815636ea1aac4051d190cbe370873080d34aac034927b036a0cbc0558a410b06075c0f68559203a3b1c2b281312092090c22889f715f6483423189f109560d544fc52ab80d249ec02d832f002a4a9c097835986c20d6444752a7889e3b1a93dc32f0156364292ec05f025d487602786b900a913a62ac84e8a3e7113c92e4965889e11347a24825889e113479f4069865e02ac6c88069002a0044520871b8b062cd2034c32f23e6290419780691ebd04be2ac8bc50d7a0ec43c8921d075901a6055832f1b060cc42328d910ab211ec01692a707620eb41d584bf025e0fbc22182670f1201b403580690ece0d8c1998965104a10b4202871aa3e702ac2c18c771ffe47cc6c19049166a49ec40052a78ada4a9c226833b0f561d9423d8f85253a0d84954c0590d794a9e79f926f1fa1360e2ac856118ee13a47ff432f865e004c00b8d82930308d414f82570396065c0e7819b130147762ac856d1b7e367c6d5856309d1360e0558d709613477411b432f8ada0cbc0559271065e02ac8f58b091b06016c8fc8bfd06c23f445648eae9b0735c46ef8d83254b114441c4b098aca1584584805b23f22ff41b08eaf1f9e09347d34b099ae236fc2278b08a4e34a943938715254e074493889b102f607d40cd8241032a425a953cd712412367a952c7270e2a158495281d124e226c40bd81f5033608fc0ca8edaa54b35c45508ddca54309045ac529d9ee247bc70a52978d2a08141bb435786ae10fa941c241047e3bca940cedf23de380293dc257077949de76d91ef1bf9169e63a85a7212d27462268b088b1708140e481cd0332065417b858a865f0cbc2b18565015615b459a8b5313a24394228927693a308fc2b280ab12fe37d43ea927b0ac615947e78fd113a211442f486651fa949ee41c8bfd08a2377c84b8c7500b2169e34e8e8e865f0cbc2b085a68e1b1c3492545a78ada169c5a9927b22a2114441c8fa6a4f715b45a9844f24ea49de41c8f848b4f3cfc78885a71ddd49d6227855912fe2cb43b2894714fe22fa92ec44d1de50dce2b6844f0f5a2c4c23d87170e760dca2d3c44d1612492a197c0ab0ab20cbc1d684bf0ada2cd42d38b53a3d62cb490490608b4f251c221847b1f4d0cbe1d8856701562cd419790b724de) (q (ReplayFast.packedGroup 6 0x23f404f46fb880223f437d4385870a2d4c4d19034985b15245e3c7910eca30624d1c38516a6113c00c89a3178e4342610c44f003230825e3c23f03a62a8444b87150dca47ac596c0f3020210fa4d1c23f089e00640208df513462cb437282cd06de10fc07a80f3117e11ac238847702020f041b58bc1912e2ed662082c896fb101470f4b5396a62dbc5bdc01907fe31725b7c04120512d4e22780190082156411f9275166a1c5439c9209154208d4130905b178e29ea5a7c02524b92cd616691eb156722fc3c2ca7f08810fce3c283f293c32eec53d49db87fe29ec1d5854b0aaa13d41f6498183a624be00d802500be001c359870f237e1f5a443c0250a910e161c28f2a91072e0453d479f890e0daa37ac1db10ed0e160208f1f0ab22dec53d4233890e0e1204fc88308021bd2020c233125e221c020879f005a027c03e89db21f2006c2268083253a0ec41dd87870f2215b44c086e10e1e1af4537806300c22cd24edc56322412606016809f00364a743c8856d0d7a018c0308d9892eb114422047db8032114c5e24041808208ce04f9010808324bc04f8041002e3c02020c2330082027c886802d0b0615b48378c1709d2429c3ed8f008467027c1198565224508ce119892f813e3e5a3edc245257108ce11987db0f3d221e04f91168fb70ee400d8609005a027c2b691fd24f51e7e04f80412219020e23d8082846743e404fc09f046640fa23ac24317810d5e1d889c68467027c1ab8a41046611ec23a8565013e15a482590491d8e1144952824310021e1c12b878f0bce17a43178665258111d604f8357203908ce7af809f88ea158c119809f1f9d11d604f83571f4d0ed68fc924a846708cc04f8fc886c3073c14f88de846708cc120809f008211d41da8fbf06c2005c3cf92b9005e3dc23cfc56d1ed10d86020809f0466090423a83b5002e3efc228920923d610fc7c28361257111d61198241013e06d41da801708a237d44bf8b2d088210fc37287d5138611d407980f50bd2179c27086650f3e132c1b091f900c215b46d0479f8f3e498c19143b5813e3aba119c233076a159492d43b584660d5c54642338466159404f8fd0846708cc95783570082005c5a790b703a6018c181c7db112d08ce1ab8583185a13a204fc3030466158c04f856d2129027e1198563110e005c1da809f060605f49048bfd00c6018491990da84670d5c5468887002e0ed404f8357046648245fe8063216908ce4438017076a027c1ab823323de2ff40308e64876b221c00b823f06060d5c0b18451258a0ed2443c30306ae3c442b18f3c8ed3066417b803682c7058c223c5650ac646aa04fc0412306111c181835700821da404f92a5110e47ac904444780820d5c1818446910f42342b1907a8ed301041818a968b4f49bc86944479e1a158c79643038b4e0c0c0168241125e005c95c83b521b2169c181802d048224bc00b92b9076a0d5c9258bfd00ba27848ee43b5802e11445a943038ada3cd476d830308f60ed449785a7048215647778063088e47ac221844b898e160c6fe8f43041602941bb86951e810c0e49783f100c20ed42d382410bb6160c01685671dde4ae42238769239a47ac181839d10720dbc443444783a61c54393873913b625d21dacf350ada3b6c23d892f0b4e160c1ab91ef130247ac41c8443088a112c22384c1076a2cdc27443b58dda26848e6876900c20fc45fe8ab306060e741b783b1076a0d1c1bd85e116de1e32497c5a700822ed44978aa10e2a47ac5be492f976a169c02090d1002e0104497879116fb4a948c149818482156438a87391302476a2d3d2af16fa00b411f80172572005c8fb90e51bea2ff4030856d0b4d4ae60e98063238547de1ab91f696fb01041ab8b4e89d32df427452af86ae077a8fbc5690ada15949578c2d216e41f48fb9152969f463c2b29142964340dc2b0903886af2d3c7af8b21169e4ab41ab8041206a018c01692b90032114c12186bd23f215a43ea87390bce08dc11a862f0552095c82592c196ba413295ccb4f1d8d4ab6823856120912c8695c92ad169e0d5c020903500c62c847ae52b99d5e4ab69568b4f207d4ade15481bea55b00b41ab8b4f00823b1c00c844f12c240d2161c2c30f2549c67e785611fa12d3e9568b4f1f9103c60af816101e148ee84a8561212d2d3e1ab802d00364ae411f92b700c6470c0e980070dc22ff439c8715255a49dc22988e5169e48ec93852b7a55a4ada95cd2ad1d5a4ab400d835700824ae42c18f2b00c62ff439c9277048223945ac908ea5734ae479e52ad86ae006c960844f255a4b1a52dc5a314b54b1e1ab801b258208fc22792c500823efa956c06325594b1662388390f0e1e44387873b02f64b0e0db8236a5833abc00d835700824ae46c1844d188e4af60318f2aa57300b41ab80411e5647f603191fc86af0d5c630c0190ebb006c76343739d921584765435786ae40fc95c83570eba0dcc93b90d908a608fc925892f0dca0b343ea80f501e60cec2f485e709da0b2c1dd87930ad2318282ed20920b91c36229870ca5730d5c95bc04123050d5e95c875d089e0d5c95b8fff1f0a2d4e04f8b5310714ade95b8f5f256e113c04f8c471fd601848f78e2486af4af42b092b90eba113c824835721c94afe8f58b58a57b4ae43ae844f06e6411c8718357a5762cb41ab89a2a577) (ReplayFast.packedGroup 6 0x10f6012812f00c2006c21e86bd06e615840208bc722ed033e1b98561025e0104067806300c2159c71291ef08963fe22b3c17d00c601842dc805d000a000c2b3873f0e2a1ce43d58b6312691eae02087c716b2394c8f790a08e7f000c16691eb15120cea2b3c17d0b7241cc2b38bc710561cfc77945678082159c86445b9889a113c94091f2819f31841b985610662033c4da87ab10b22f1c35e802523ba0dcc2b08331136a2f1c35e873b0dce16e47634883828e094242cc0cf16dd1eae1b985610662033c4da8041205a2f1c35e8025089638a2067c8cf087a0dcc2b0812f1106007c0678bc70e2e1cec3d58b6310b20eec49ac44b114121665c1812e8f571eac69180b91cb91eae3d5882b984248223d5c44b1c011cfe0da928112fe41ca067c12f06e610f4441801f119e1584098833108ca05fc02089350f8e1eac1d883bb0e7e394c6da8d1b01aa271c42c8595019e297a39fc3b100821f1c5ac91eb088210fc1ca81090e7e30923d5c0410f8e0cec3d582cd01fe2d644158efa926b01047919105047e482437291eb23f203cc07f843e919f10f41b9812f004a220e35e91f9000e220c5e24053949a014a441c3b10f220cc42b0846500822f1c22083950e7e3c8c90491048e7f158409887c714b5159e0208f23257644121b9c331256605fc2b3801b00320dca2dcc2431249159e2b385b9025e05fc21e89bf178e1b9c39d873f036a018c5c186bd07620eec00f8883126a249411f88ce924b03cc07e8234910737fc6b98ccd179a0354492473f8ace10f45e389bf0b7205fc4418c210e7e24d62058e5a8e7f1cec49a9001241208fc39f9062926b25fc467c40b1c4d220e7648f031de20f346c1456782fe01048159103008205fc79089610b7239d4097823f14aa0ec41dd8dcd0ace00ac00f90831a5a2d6406a86e5010e04ec07a4567808205fc790812f0ace4aec8fc8063218d1f5e35e8bc68b7316e40978061004a05fc35e8bc7089a19de2278d828be31224203836c8b7305fc020812f00c2009481591f90acf1ce40bf80411e42440c11f92090fae08d22a9c4d5075904be0978553003600642b38ec28b4f156c2ac86950b72196420383f90cee09422b3c01500360cc42ac85a70bb6159c54e8b0714f5169e0bf8559126a233c2b08abd1b25154e097817f0b4e154c2f88b211c4211343f045f1825e169c2a985f1152e1f822f8c17f1d0239542b08c0b1d062f1c12087170e7605e411a88e50336095c0cb8e34879b09041e645538aa605fc226844f23fa37fc2b091f68b4f04bc0bf80250be2220c2d38b211ff6113461645a7952e00940bf8c2d178e428c2d38eeb0e762394610905c926b28142b089e0910704bc2a985f1025e28142b0844f089a156444145f18be205fc55f8b21089a04bc5e3873b206e009480686bd00b236347618989048624d255fcb4f0be204bc0bf8bc70e2e1cec55f897f22192afe77e8ad104822afa5a7c5f1152f05fc2268a96919f15645db8a7a8be304bc21e855387fe154a21ec44f089a0a360bf8d82825f05fc020812f051a006c00a800f204a40ac6c58ced0ac217c2146c12f051a01048b1428d919e05fc21e856124ba0a3493d88cf02fe10f42b0925d051a01045be80410ab22cd4120873916a61d764729080887b010462a8e74825f04bc020801b00323b02097c75d0082458c4678b7b0ac200940208559025e2d3c02c8ff921923ba421e8da496f705fc0208b4f218d1f5e13090828ebb05fc02087d70eba458a4b0c44f18da1584790475d80824404020875d24ea40a2467c44d02fe0104467895b808245d23ebc04100360054812902b157a362a3aec0410ab21d7402087d7119f15848bb47d782fe0104790475d889a3b0477d8b35249505fe3ae90d316f61ec43af91f50772113c00c817f0b060cc402087d712c247541a1802b003e131c1f7906920ee33f41b480a5070641d446785668faf256c0bf90a68ebb2dec1dc90d30f621d7c3b28717237e256c227817f0fae1d745bd90d30f621d7c0bf895b237e1d9438b87d7255e112c71f47d780824284805806303a61f5a5bdd2af02fe2dec72a90d3008243f4884c44f00321f82309c6130731256e0bf90d316f64abc02092c107721ec43af87610f4a47a44a384bf098e256c88492c59b423982960c04121fa368472a52b9a54e428a957d0d3004a2dec0bf910d254f0184917527b880a396292ec04118aa39da4d7d1f9135d2dee92e8b7b21a549be1e18059178949760bf9250a4b700ac5e25251808244028fec559134547de2ac8b81013e38028eec44b1c3946ae06a8086a1a705fc7804d999b4237ca540c3310b06276a502c3310ab2276a450c8a11aad0e161ff8efc82ff0e141dc817f089e1ec452a875f0ec208fc3d291e9128e12fc2638a05008240a43ae8ffe940b0ee4826895b8ab60adc0958a05039e2a023f0c40b137d1d760318b828897102c10587eb12b602e6205820b0fd602e4025836882ff1d741c28ec70036112c015817f1ddd112e763838507723664869875d00360ee42ac8eef1db6074c03187e108964752869c06118ba2e0c00d92a6a0f7041c11c475d870a0ee46cc875d18ba37f46d0c973040e102c09980bc9b33010478f4c5d80c2494252ac0190f5a0cec3b286e70e76295217ec2fd04191e163c2833a96a7156459a8b589347)))) (q (q (ReplayFast.packedGroup 6 0x28163eb844f003228144df83ef08163d6c1dc87b10ebe47d414a8e04940b1f5c015844f003226fc2059035254e38924f0c70d03fe23f40138b3a8faf3cd43eb8fc8935f01840138ed489d315e4274497f8e1a07fc47e8025169507fe1ff85790eba0da40ff83aa926b317c38649158056460c1dc8ed500c6233e03090d91b423a1a3ebc0190fae40cc1dc88cf1daa1d043a7801f017233c2467c06300c23ff46d08e22917f0c5c19282728ddf090c37748a1803e018c76a485996be1c3476147fd89fa0fb2022c01f00891f8603180611c8916fe205820b0b7e1ab21a1d0891b420ee47b78c5d1c6d027e82f908906860ee404f42038aae080a3ebcbb10e191d3e7ae802b1fd11d067ae80251c451c362bc8a7a8bf700d4440423b8cc608ec2fd407d9fe613947f84035808201f401a8fb28ddb2cd47d74697848640b201ac03500fa3e5a2d1c71707b5162601389ae85830eec6bc403580fa3abc2c4823f0b460f6c39d8237046a0b8c38b8c73003205ec10b844f0dce03cc07a82c118421f4c4bf807d1f0a2a840db92710fae179c01a86a31229168e03e8fc88b1301f47af4515803226240f2829f046e1ce437282cd01ea1bb419d44c58032113c53c43e1853e08e21edc019089e2f1a1e6cb8d14f50f16121832d84c22a0a165c26119fd0a368f887010a42123a04fc3ef0d2d01f604f807d207d09ae1ed83e081e31eac91640cf83a606ea063c343239646f204fc0c7019e01f404f802b1dfe03c402090ff0bb60cc414690a500be018c1358934851b3bfc078804121fe0a346d08e56851b010487f855900c21d74885426ba3fa442a04fc26b008201f406390ff0ab20a34852805f00c6027a146c07d018e304c5bf906c84d701f40638eff019e03c4012804121fe41b42258e5684bf035452280870706220a078c453048a006c8fc800723862f1438a86e1076203d4537807b1b71031e067832d140a176c00d807d0662031c01588e50e7247e412f893523fa460c03190d8818f033c1968a050bb601f419880c704be03c449a905f23fa018c84440f18036033c1da87d504822d6416686e500fa27841968a05018e097c2ed8331126a47f414683cd08a603c403580f501e622fc19c85e909d6129c1d8836f08361a84165836b06d21e4c23583ef0b461be437f86cb24161cc43a087810ffa1de411b8235158a09ac1e2866f098a192428a43cd9e52018c3a7428da30a018c86d425f80c2017c2ac88ce818f01f484780cf018e00944f08a050482006c03e8b590dca0b3412f845301ea03cc45f8339124a03f41d8836f0e621fec1b4870f00f60a345378dd6876b1c5c39d8b6284bf112c6fd40c78482006c03e91f9000e470c38a87390fa62d643708179046e08d45628ed9042e0afc12f845301e617a42f386a1018d0cb6502801b019e176c03e83310ab20cb40158261076a1fec0e781c9079a1f848c1805d11410f362ac80610eba460a196ca05019e27842c48a050036033c92586e5079a1d940da89e10482176c03e833124661d3c386845306de03cc45f83690222044c14683b500d621648f78d01065a3672146c3b10036090422980f301ea249407e87310ff61c3c2d1807b0519162600d8025076a018402c83cd0eca01f45268f29230a373c229898903ca22fc1d88588949b006c01287e10769281603e804122d5278695a80ce92c3114c776493590b2016c72248cf97ea29ec86748a1840e21666468d5c8fc315643ae47c7847e08dc5bc873103362c923d5c3b910f51d7653d83ff012a0eba376c3b1166119de8fc92088b730ffc1b6443d89121026204836c86e70dbc32e40cf80fa445c03e80cf24ee0dcc01583b9003601048b58ed500c63cd411f82610056006c03e823515361cc437682cd0e1e230c639836f0336067c1b5846b021a044402a8d3886e7033c03e911700fa01042ac826122d60dcc44b81cf03b6460c6ea8c0914f50dce03e8f34825f135451140cf819e01f484740cf819e04bc00d807d222e3cd493b920907720b348e68c5d11863a1c1b791ef06d243641f78342825f006c03e812f087a018c1b98567804a47e2274cbd514f510f6020916f1886430c2b084e8813f304c885809f1cad0dce020916f1e3a43fc738856123de45b4861817f83a60c0a097c0411e3a482487f40cf80fa460c03e80410ab245ac62f8a7a80fb033c00c807d1d8d033e0bf844d00fa10f4067812f06e6018c39f87390ace3b1c93490108acf01047f28e191b423f7a1b9c17f089a01f421e80cf00821eac0158fe50fc238620bfc5b900fb04bc0bf805d06e6158421e807d089a1cfc39c80cf00c619dc47288a1003601046dd8567214e26240f2928b137e04b405880848cef113400d8677178e26fc3ae83cd1b4222823aec40b1c5d19de02090692496416a146cd9f14de3b6a0bfc28d005605fa146c07d089a006c067804123f21f5c39c856682ff01f4226801b019e0104837908104822f1c3eb87c71db501f61b98561025e05fc14680630cee1cfc03e8d831bea439233bc17f0ced0a36146844f0eb91f1e373873b12491d7600d80cf06e615840bf804122ee48ec01587d6887b1d7400c843d1d8d1d763ae844d087a04bc03080250f5701043eb90288ebb10f42dcc17f255910f60978061004a033c020801b0d7a47e439c843d089a2f1c2b3c75d2201) (ReplayFast.packedGroup 6 0xbee11f87170e762a844a441b9877201f4078823f00362e1c56787651c8a0dcc19b40c780fa006c078844f080206e43bd80c70f5641ac0158da11caa49bc01a83db0e2e1b9c1988db70af6157c0da85830ad6444c4408a5b14f611948888131048a199453782fb14c11eae6d081b501e200d41dc853716421eb4544847d09ca397a3bdc4010b0600d406387718af604a42af40c781e20f6c54d83ef0372102c227807d0036031c72a8025110e4ae2063c07d003614dc0638e3e837303c4227807d003608fc0dc8a5507620f0c1dc83db0e8f08fc37387170e7603d40bd82350276073c130808b1b3510062008fbd0e8e3e0c3b88fbd077201f400d8da1068626bc709477188023ef43a38f83077201f40788f95047e006c5c3877f0eca0cdc1b7836907de0a546d08e128e8f3e54078807d00c62a843d58714880303c403e8035089e10043a38f9307721ec43d6876116421e9c7cf84e5244a3e742eb86071f3609142f34747880203c41ed807d01e2006c38b873b0af62542200c0f1089e10047c983b91706018c7bd440180fa03c411f844f00360d3c1ed86e70e2e1cec0798aa102f608d411b8f8103b20b8c1dc8b210ef60ab43d685030e8e184424e8771090906e603e882b01e303c477f81b91da603c4752802b00fa006c0ff80f10f7e10047728ea51dfa14dc6cc440181e201f400d81d313c2162420041b981e23a9403e801b0372216477282031be6009429b81ff1df92166752807d159e2604200cefd134637ca0dcc0f10f7e3bfa094c3bd040a1774335861f140216ea078c12901e201f400d84011e5206e437d8b251bf506e607884011e5206e45404401825203c42008eed0a6e1cfe6d08dfa8a6f0ee403e801b18b9100603e89e1159e3b620dcc57b037203c477680f1154615e479441b981e23bb40788ed910b201f2094cead01e304a42b581290bfe01f407881b9080211f429b8ef30cd63b7a200c1b91d42252c75941b9806a10042af85d70e7e06e4078807d003622fc76b8ed10df61c340ff8025167922fe01a84010abe175c39f812901e217fc2c183310cd6276c775473f825203c42ff8b211dee3b8c335c5dd117e0ef20dcc0f1025217fc7518ea103723aac38683ff062e150c2e9866a83732c845c485dc81e306e40788b4f140906e601a84010abe175c0dc8b4f1e5506e603e8b21159e3b8a094c7bf02523ad403e801b037200ac39f81ff1e611cfe0dc87bf025201f400d83b9135e27847018da11de906e63df812903723cc403e801b1d6a268c5928e0283733b8401a855f1d6a01f400d83b916423d3c2eb80f11dea080c62e8e02825306e401a855f0baa176403e801b125e1cfc53c844d048214dc235836b06de0ce40948be70ec929e67798f2f0df6380403e801b1167009c0ff473f80fa006c1dc8b211e9a1134120873f11661ce4536492f837200d42af85d50bb201f44978b21140a29e422682410cca2cd43e9924c94f300d42af85d500fa006c7798a79006a157c2ea8eb30df601f400d8a87164b00940ff4a059dae3cbc4a5c44d129524be7a6844d12963b8a0dcc07d036a00d42af85d50bb2006c2c18331037227845028b24837301f40e980350abe17542ec801b01e22c944978b350e2a1c9c0bd91d30482066c7a68edf032a0aa40fa81b8925f00d42af85d5089a3b7c4d18a87125e3aca5a7c3310b0606d45024b259e663cbc120897081e301f41dc806301e248445c14b21898e1dea42cc859159f018c07847bf880215e456787bf0af63baa3dfcacf0f7d162602f8588959f2a8c2bc8f2a954701f44f0c1d300360ee40318aa31da9252e03e801b048214dc5c3846b1295100620087bf0af615e477547bf8ef6131c2bd85771ded1dee1dc807d00361efc1f783990eea1dec3ad91e9066e479c22147bf86d20db41b7846b2526230a200c07d003606d43df89bf07de031c42c8ed7080227845e347bf888a11343df88590af23b5a42cc07d0af23aac4c0844b1bf11efe03e81d30aba006c01a83b900c603c443d8edf0e2a1efc0bd823b0b211f5e26a847d075a0ec43d6407d80fa1f5c262885900f9293671588871ec929161988583140b15e44ed49e19d423b444438dee93b311f45ee858e9183018c0308e2e8c27113c522407d80fa184c74f48a18aee14d2309c07d0fae113c30983b915362e0c20580611c09184e7ad807d93c21f5c01a833100fa184c1dc88c11d7a3ae445080b91bda01845c1844d1d76281476784c7149a276412b8265136a3b3423581990baa2b3a502c0a51409230603e89e10b060cc475c85dd040a15ec194854b0aaa0c7c0b3816b03920f8c46046139d8601f64f087d7089e2afc1dc87b10ebe1d848fa91e90c26131c03e8a9b1706018c030840b1c3501f62278035244215743d68b8308fa018403e820315a32cec2ee4abf80322ebc7f385dd1ff62a6c2058e21153b221c1ed45dd840a15ec2ee48a186623aec65f8cd711412a6e00c844f137d2a5e1ff85790e1a0db42af83170652150c2a888fd041a123c30e85c08563051c1584a4d898e0aa45264a89a58a42ba53dc5d92229297e13083db0e7629d252dc5d50abe15ec868425f887a08cc12f4859872621624f0c9e11d8d293611c91e50e7211ac8e6927d06d928162bb88810abe175c829473f8e7e2e0a4f0c01913c22812522c24314a9)) (q (ReplayFast.packedGroup 6 0x3bc42b7844b078a1d3c77b8eeb1be21ba601280610ef507fe0c0807d0dd21d3c03e86e9075e006c3a381fe8e9f006c3d84747806a157c00d87470bae112c3a78f331bf20aa4012805f19d6163a3a7c47d04ca232c7a1474788960ebc00d8e01110e20945e341ff80fa00d47a58f47078a3d3c2258e03004a017c0ff877b1e611ba62b785790aee3d247a3826508fa232c79645159d5e3dc44158f5e878b15c429a43af803611341da8bc68757113c00c83ab075e0ec425f83c488cf009c2a443c58dd2251a160c2a90b1d0af601286bc84bf08fc5c3418183020af400c825f12fe0af4262825f8582460c1608181057a1d1c23383c50a2a060415e8019047e1d3c467825e8e9f1ce43a782350aea1f0a12fc01923f221ec52c802b004a0ec41dd8d0117aa367412f8e368e9f1c5439c817b046e08d40e7829f04c2072c82f451580323ff47f4874f0aea09844b690430486114c53a85150e72363c02e91f8878b119c3a382c103020af401a833b1466018c00c83c50bf6423a23ac57512d9119e160846708ea01843b844758582119c0c082bd003211d490491f9004a1dc622587419c8a2d2c2ee4475976217747fe44678e8e018c01a833b05820af4519844b0032468c1548475047e119a23ad0430e8211d23a3c2c103020af400c807d006a410411f8747110242448d3802b04c217ec11a90db0e7247e40308da11d111d1e03e82c1006a1d1c3b890da8e8f0af400c807d0582410411f806308ce0b0403e80351102469a233c2a916f2119c11b43c5a12646a401583c48bf7018c15482ca85830af40c082c10bf61ef43a38a330f7d1d1e2278019047e0f6c52a86e70e2e0ec407a817b00f61d1a3dfcabf14be40e23dec07d211a40dc13086bf847e08d439d83da8bf70b0415e818102fa20ac55f4343a3d6251a160c5fb057a0604160856f0d7e0d0a3dac03102262e5239fc23f048638a235fc06100c600648848e250e7e391a1a1c6bf089e00641a1802b07aa426a35fc82b08961ed403180610d7d1ed62278019068600941ea8e2c8d7f2b4470d4343803213a2160c07d05821afc03083428e7f08fc39f46bf80321afa39fc09f12ad0d0e1a18da11d190b0600c807d006a20ac3b890512002131c03186fb0582009467a80b91c4d1afe03e91ad212a4634015877a89d31af41ed44cf865e03ca1a1d18d00c6438a15ec343057a2dd43864383801e23421a1c2bd0686006c7624343857a3ca41a18eed057a0e0c030873e87070af403e8f370aea25b479c8ec503022dd46d085dd1bf63b64012926a86870af401a807d1e6e0cec79d8f2903020aa403182cb1db22de40cd83431e722adc7624343857a01f45198f36866b1cec5e342cb80560b2a15ec4cf00360d0c35f833524fe08cc5af82bc866b133c35f84e9006a157c00d834324fe005400185d9066a0fbc76786dd1d850cd611980350abe0da41b6836f070611ac244861d087e17043c5878703ea46fc3ad83350762359c3da8c091106022a3dac1cf03ca06ec75d44e9899e006c01a86bf0abe175419889b487ab13a44df42bd87aa0da41b683af0756122415e47ab889a2f1a267c6bf0f5606021eac3f507fa09441ea84cf07591eae3d587b1934607fc3868025166d1eae01a855f0bb217547a18f2b104a131c4df844107de102c3c587bd1bf91dee26386fb8d7a099c3bf87b48d7f15bc03e8f3c868701f476442c1803e099c8e0846b1305061e2268c188307018c1548cfe83031f2c7e480350306157c2ea85d9030e0d0c0c082c10cba08fc1ed873b013e08dc1548f848cbb3aac75984c7089a09048f6844105521e4404f8ea283033adc11f83db0e2e1cec04f8c7302f608dc11a8f8d030214de0db86bc86871afc32e86fb047e0f6c39d8b87068614da37dcea11d6611341208b35170e1ce43e98791046e493432584408d7f197435f823f07b61cec5c3809f0a6f14dc11b46bf9d423aac75984c7089a090495f84408cbb3de475b823f170e0f6a0c1c1870ade060a29bc2a91ed1060e03e8eb1047e0f6c38b873b170e31cc11a81831ee50f362638063158e251a1b9c0630741061e0c38fc88677176491c41878bf60f3401a85370abe17540c382c1898a268c4598dea830f3f5475783db06e63d6c35f844f098e061c4a387870eb63d4c7b18243067614541604537806a15745428372830f1cec03182a90d7a08e40c381be88030dbc94d43cd880217ec7a883cd006a157c2ea865d1eba3a7c1ed85371ea519765c685dc8a6f1cec35f8f67055208dc11c824304ae3f0c0cc8063237513a626383ef1609100603e856f1ec10dce03e8fce82530e0c1f18147010903c6122891a818f3da41329064813f1c5c39d894c80fb027c09480c700fa03c21a1c7170e7605ec5c5823680fb01f400d81ff005613a2078c129013e03c437d807d018e006c7b788b31c2504a604f803501e2488c2c08583025103c6522809e818f027c26280f0813f031c200809f221614dc72b807d1b420d0c83689e121490d0e6d0807d159e429217dc23f133a247c0cd825703732e44639409f81e2100403e80c70036160c01a809f0372433c3b88915211106e611f81d312e2225c8c582651102462204fc07d018e100400d8583006a027c3b889150685027e29b83b901e201f400d81b905f61dfc3b2809f066e27841b7865d1c89) (q (ReplayFast.packedGroup 6 0x119c03e8fe500fa3fe45d6858a88e3113c03e823f14aa1a2c5c392090f221d9427486e5128e10fc19c80f501e6131c2618471083604045e046bf8592225a345c23f089e01f482d809f0f2213a44a384c720fd119e15982610bfe01f401a83b50d9240b21dac44f048620043098a7508ee1ce439886e5059a1e3c07a80f30672179c275841b0eed0ace0158261089e01f411f889714aa08d40e783b10e721cec37291f9166a255c07a806d1662371a01bceaf006e17ec23d82b308ce15bc2bc8f03076a3bf232ec69f0d42193a233c2b30bf615b401b82a90bf611ec2b7857908ce197439387390472095c0cc86ad03ea06fc02f80631bf1197695e8bfc88cf3b7476b83b5877249e2159c5fb006e0acc01680350ad2157c78385d51e0a4a7404187910762221c35e8df300c6214477e42b3806e0aa42fd80350ad2157c159856d089a2744623873900be08e412b8edb0d5a37f2159c2b30baa3d02159c56d08f63b7c15991eb17fa110c02f8063097e38045138f2e85671c9c39c823904ae066435681f51c02017c0df40379dde15ec2fd80370ada0aca01bceef006e00d41da855f077a081430f8376876b3c041da86bf1d710ed62fd8035076a3a8c32e82970d150ed62fd83b50d7e0ace37481cd0ad23bd20e6c3bd040a07340ca82b314e10ed62fd80350abe175435f8467076a3bcc1de820504da09bc0e481cd032a2e042c244679da2119c76f40379d8e3c042fd80371d461974519868b8ad23ad201bc5fb0e7e00dc2b48ef5040a1a2c0e68b850ed100de1da8a33006e3bca1dad29d076a1e4201bca33077a0814345846704de2e0401b473f8bf61afc76884671dbe28cc374c5691dc11afe2b685fa8cbb1974759844d0cd70904308c09f09d117ee03e8f1e8a8315048de45cf8ad244c22b3c44d076a13a63b287911565131611f844f00361dc45894467a53a090404f879087ab15e436443c580fa44021c2c6110c160f1411c42978baa488211dc5d5039747643f8823704761942050c265014101f60c085cf0396119c0c0807d070a159c2628297089e0f6c6d0866b07aa444c2b5906a87ab0f5435e80611cbe15ac71843d5800a00ac1ea9076852f00d43a3862b056e04ac4c481cf153616dc27484d5060a166c14b44e987b61c5c6d085fb004a13a403080591b6d17ee72e81dd1c39159e0c081cb1f3a119c2b58c170bba3daa1c2c1cb03023c1c233866b0ad63b4a0e5c1cb0032006c0c08ebc8397119c03e818103960e1454d83ff2219072e01a846700fa15d44b68181070a113c27281b50396159c26389470f0e1b8438783d500c201742fd876f0762368470e8a6f1aad17ee6d08e5c8acf159c0478a88839704c41988465089e119c0c08f9f1f363d54263928d048a1c540bd8a5d039e04dc0e545679cc2009403084e8870b00d42ba896d09ca3c24782844d137e0e141ea80611b3101f60c0807d0ace0604233807d0bf641c435f802b0dd201846d08e5a8dd301f435e83db1e051afe03e8f988bf7060403e8c1b0bba119e0c086bf08ce428c5f2870c88cf060435f85fb0dd21afc0c08035152e41ac2338efc8dd301f42b3833107221ba42e7c0190b9d1ba67808a9d1cb11afe2fd81810d7e3b9400c8a9b07b6102c71f802500c21af235fc5fb03023c0400c8a9b07b6102c4438e588b9f006c75e43918816272c356820b01720da425685cf072117ee0c08f9688cf006454d83db07fe102c85184671ca9159e60d870d221d06060c080c6878b321c32943af804a07fe03091f8818f0f1406381ff075e423c157c57b077a081412b82af03910f1606383af1fd22ec42ee43af875e060606381810ad646821d7c0c7211e031c86c81ff075e031c1e28019241224d48c1844b00c6159c7434515928a27da1e2c0c7207d0ebe0638fc8866b112c74341ff9e6a031e0c080c703fe0cd428a82610d7e15ac6d083ae866b07fc0638181066a09842b586bf066a401403e904f04c200d452f83db20a61cec1e282390552415a19ac3350a6f08fc1ed87170e7629b463943358ad63d920ffc0c70ad600d403e81810bf607fc7a385750a6e0cd47e9801b1b421d3c70186e91e6117ee063856b018e145401581ff003605f40c0807d006a3bd454b8f3100c617ec35e87ab06691456063856b03023f4a0ffc0c70ad6060482540c7830201f406381ff0e7e006428a87b1047e0f6c39d809f046a15d4132909c8f63006403e8ff1174a3fb4132847d10023fbc4178ff31b421c3470c86e91fcd1dc62bd809e8e8f175c912473f83fe3b6a29bc01b089a090404f8bc6875f006403e904f1c560094274806100b240ec55e8d94866b3d1c7a583c51e9d07fe06381810cd5031e0c08515018e07fa160c26508fa2332063c33505823f7c06386be8583113c00c807d006a0b0411f83db0dce1c5c39d817b046e249429b42c19fe23fb4132847d100210fc7f78791078a1cec1608ff2866b006403e803510560cd48008ba7200a099423e880120060f14803844b0e1a386c3748ffa866b20ac2278019066a099423e843f0f221cec443858f046a0aa401a83af1142112c71643af88961cfa19ac82b0032112c52683da83ff14540c0807d006a07fc75c8ee11dba3b44132847d066a3b7c1e28ee311962a5c76b43358036113419a8ac483ff145476383af003601f401a81ff1de6) (ReplayFast.packedGroup 6 0x16ea345ca2908f640ba339d231021d1246248848f095a0da2335c72f101103ce089800b01e519761c78293114d19262bb89a48c2713bc255851704a106de22681b68c23066c5c943eb86960d2425583ea8bf70f4c1a445bf889a25822cac6d5130d162e0e885888aaf113408f416d84c200ac0b64045801601122a9c5790eb9150600a8ebe89d3105c51b44718ae6245a0b6c05f0d620cb438c81f9031e05b42c4446788ce11c2262c1f913ad0e462df87eb072208b6116887e88f316542dd44778bae15c454f44718afe08141de81950d320dda233c57f252d0f362ab869c878b0a7c1028a64878330f45ae43b5853e283c8e1407d889a01f21b8d1c513c901f62c0807c865b00ac196411f8f221d943c2407d803619aa01bc11f00fa00dc1b8407d806e01f47d943ab8ad63ee21cbc673248d0dc62b48fd286bf11e40db43438ad2378217dc56921cd097e2b49004836f006c4474055839e1f1201bc037003206dc01b80190bf500de02a825f006e00d4166c56905472204892425f823e01542b4856d0546113c63e8e5110721e1c3ad833906de097c82542b38afa154a12fc7170dce08fc12f8c7301e638ec68242a380aa06de2b4811f1e81045e2be921480ab01f48808055023e17ec01b807d006a22848178a8f2059015608f85fb00fa08fc02a8739046a4824132826121090156227823f14aa015403e86e5059a47ac07980f5067210fc2208117083611dc07f810123f2225c1cb8bb4823f00d4440803680ab015408f8037006a21e208fc07d1df600dc2be87d7220d01562fd80370afa13541d683b100fa00d42af88790c261eb42eb847d22fd00de01b80551fa901b690c82ac80ab015401b912680ab015401b806d0032113c623883923d641342278b130e761c5c00c856d006e08fc904817b046e13140db906680db00dc7a1406ba3f248b202ac07d006e40c403e80371e4e113c00c8c51006a08fc52a8055219a01ac2ae806d210e482437282cd23d603cc07a8339128e10fc08b81010836140c35f406d84c2225c54281d322f901ae03e80371e4e113c11f8a5500320acc84392090dca47ac59a80f3128e10fc8b480ff072e47e202ac07d006e3c9c227823f14aa01542c0857522d20ee48be405580fa00dc793823f00320acc035809f210e45a44ab920905f647e40128e7a806f318402a8f9705460aa408f8055006e39441af873b046e08fc7ad857900d90a8e03680550af63e1208fc06d00aa00dc227807d023e3dfc15485791f5e131c8f6823f1eb1047e03e85750b023ed41a18fae80db047c151806d00aa00dc7df835f9ca2018c1e6835f0d79047e151806d00aa047c01b43538ad23dda08fc44f1ca20eac1ac8549023d0a8e03682a900aa00dc03e8f59089e01f411f823723da1ce426386ec80db0d4c0368055006e0dc41518e5086e300dc11f806d089e027c589435380aa3d7a151c56d04be3da2036c055006e01f47bf82a300da3eba151c07d098e251c5948f5880db01f47ac806b889e08fc3084055806e113c035805500da00b441c87910d7a0a8c031857922190a8e02a806b006e113c2bc82a3068615ec85142a38ade15ec854406d80aa01ac01b844f00fa15bc88183430af243f202ac06b006e113c0368839188e1e4439d856d00aa0a8c154805f00c608e412b85791fce1ab471042a3889e0a8c1a185790af63fea151c56f0af6400202ac44f0ada20e43c4925513421e4439d87870eb61c3c370823f04be31cc63e8339046e05ec079819b042e0dbc15182a7022204540fb805515c101b60358037089e01f40368353068615e4812435380fa15bc8154343898e1502036c06b006e113c11f8a5500da0d0c154823723da1ce4398873509861b94166870f0fde03cc07a833902f619742384343889e08fc52a83b100fa0d0c1e083b907860d4c90486e523d603cc07a8947087e045c080813b0986225c16481cf01162c6a1a9d05b0b0241fa1a1c35300fa431c841858124120d0c8b2435380fa15d42b9905b218248241a1c4c7068501b601b844f047e29541d8807d04c200ac11a88970e72073c37282cd23d647e407980f50672251c03681170276106c261808b16360b22035c06b06a64042035c353006e113c01a83c508f600b441c8e510f5a1af43c386e70e2e0ec42b4875b00d60dc4892406b94de01ac6dd43718d92448a1a9c037089e00d423388390f221cec2b4835306e20aa411b823f0abe41242ea904a86e300dc233847b089e20e43c885690f0e1d6c19c836f0e1e1b843d68c7d09d2412c2278c7d08f61eb441c87910f0e1b84387875b06720dbc27480350bfe0d4c364904886a7113c41c87870eb60ce41b887910e761e3c370878908f6090c1da85e90bce08dc079864b0c92199c3bb80f906a61d4a274c3b1047e027c639817b01e603d40cd81cf00f6044409d808b00aa325a233c037089e01f423382a909d2162c4ec902e8b170aa401a86c9089e01f48bb82430c2647b41d884bf098e0eb48b144e9889e01f411f8a55046e47b439c8731098e130c37282cd166a1c3c07980f5067231040bd8471822e106c1644467806e01f4233847109d2162c0e68ff88b1701f47f244e980fa08fc274873b013e08d413290ca89d3113c03e879109d2251c21f84c708fa459a238c467006e01f42b582b3205d119e01b846708e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11d457e8b2b004a47e4600924480f305ac0b280790a9e0af41c180a923f21ce411b80c715fa11e40b2816708ba03e44a980e115fd0e0e0b5816500f2153c23c855d02d6059403c854f02ce2bf404681cf070511760b4816b102a05944518099040a239a038c0a10726117c037816b02ca059c0b48015077601e4038825708ba2224451881500e6235c0e083830132239a22ec16b02ca00541dd80790a9e11e42ca80f708b916560b58165002a0eec03c854f08f2059c418895300e60e0c2aec02508bb33fc15e438382d605942a78479168208e439c83830e9e2b62038c16b014205940378015077601e41c9845f08f2059c038855d01f220c44a9807308ba264a2aec16b02ce05a4444881500e6235c22ec1c1033102a623c816502d202a215ec47901762d0415e877e80f30c9418b827100f211e45e580bb0056475a038c47902ca05a44d5890b01ee1acc8fa80710177308c1cf84c7182501e623c816502d20b2c5f1807100f20e7c3bf86bd015303f408188a280f3131c5ea407188f205940b482391356242c39c80f723f101be23c832502d6059c18b8c0d015230a405d8271179e098422e845f053e0b2c0438b1500e22174037896e80e305ac0b3807900e2208222fc5430a961f1222ec05d12322c5205dc0a1040a02a4614816b014205942a78b4300c230ec60685430a9602ec0cc825709ae30ac51084c7053e050c94740bb82d602840b2854f168602a46148c3b0a8615542078c2b0a86152c26384d70f7d02a60508305015207d409b8a648153028418284bf08ba02ec04a83ff0151114e2ca86b2815311e45a1802518560fbc192816b02ce0c7c19483171252309c23d8267088615b43c48bcf010e1b4c1028b15015201c452543c381762d0a11dc31f065217e2050c0a1063e0c5c15c8551064a152c22f888f049e0f0c61b8be9187630ac5b682a908a208ea1e1c03718d231bc5fa8b750552114c11dc24314a5028618f831705720c9419487c91232223c050924f006e2c52050c54b0aa2118446a816b02ca22c4510809508f202840e7823b006e06046378bf518860aa45fe9226847711e45f48c3b16860aa401292588143288404a84bf08f20f0c5f48c3b168630ac1548025014222fc35b8c390ac208ea1e1ca21012a12fc23c8037006a2d2c6378bf5004a221c15486b70fea19441e181cb0cc631942ae85a4911f223c60648d5802a23460098baa919f497c44243c38786075c50548bf88f2288404a816502d230c40eb89e3132203e446a48b9840a1b5a41dc02923f1031e0638918906b15c491548178026470a12ac5db064a0c7c12a40c7818e30222f6c769010911e6192831f06520c5c5ce44678bda190a02bc05706d6205c2bf8325062e20d4139862308ce081423c81c8906b0ef402b48178aa2150c272848e80af05ac0b4881700ae2bcc1928317063e0ca445c8b9d102e305c192831704e221ec5ec816b02ca098441a89851076026c4e948b989e22d32459c23f176120d6192816b02ca0c5c0b4826104e222e44c2883b01f600fc4ea8365106908be02e822e913309945ef488f806e304a441cb33098e2c7a43dcbd9033e2eca3ebc16b02ca1f5a434c4bf04cd2156413884900f621a23f4c16b02ca059c3f4885510f627a4039896890f7026404e89b690eb025425f91d507420fbc3f441b9847e06e2436c3d110e9216659b823f1675215e006819f238d211e8ed800d19d50f8613391f9097e1ce41f08a20908b12fc510483d96da08fc5d545c587fe487a0f7c54b0aaa0fa43b4816b077e0e743bf883d03ae21142e281ee907b2d9c00886bc903f31645b987db18511fa60b581650fd2211c40f807b105a029c41e481f82d605940b3881f014e2072423c16502ce01dc04d8075129d1fa641180750fd1208e0b58167108e01ec411485398222dcc1218c5890a311ec2418c6a905f2bb40898b72872b0e5413348258d9a1ac2134c26104d2307a3f8c101020e22623f4c16502ce25ac04c89548faf2924429809b13351f262a1831f0a960c5c15c87c589ae28823e1c16b02ca102c05b47bf82d6059442b886c8ed31da4194831f123207a23b4c0c706520c7c0f581e907be30a45f480631756073c606876915d21ef45b68303802e0c0a3dec32502d60ca40b487e88ed3031c194831f03d607a41ef8bab001a031c0e783b1063e0ca40f581e907be2e5c6148be9003e018c35e91f90efe1c9c3b447ab864a0c7c19483170f551aae18f83290d55031e1d881cf0e9e031c3de803715de00dc5ea8c13030223d2063c0370f7a2e640be8037182600dc1988551064a0c7c2aa816916ea092c57780c71886044c11f838d06ea23ea3dec03717611d3e01b874f17611ec600d816b02d22d84003836f0e1e4a6402b437180420dc23d6c47b04cd0f8e2aa854b25460f8a324c5d90c911eae5a58877249d1e7600c801515fd1e16510831f062e0ae23b8c16b02ca1dbe10580b48ed347540de84bf053e28823aec02317791d6e03191d725091d4e01b8c528e9f05ac0b487c8828747ac8e681428e871d0c31c473f8456037a397c4ab09f20942314c6290ba51bb62308b8f08c513761ca84dd0ef21e7426546e98876132236ac2f102a91afe83d8266899f114412184cf14e91a7648088f689df13bc28d82508d33098453546618afe1982340c57b0d02) (ReplayFast.packedGroup 6 0x15442a1879d091a1f0c3a98169002a05ac2a185510f3a1234170854b09ae1d3c192806f029a1ebc0518c1718120b5442c8902829b05ac0b4881902ca22ac00a82e10bfe11e41928329029e053404d8099126623bc1b2892b0b5e16dc4a08943241e20142fe86830366231a3d7c04f0f57099c5a5475382d200540b585430aa21e7424682e10a96135c510829f08f205940b3831f062e0ae4075882f0ea6044c1e18aef15ce256407c91e48ea7013c23c816b02ca2dd45b5875304ce09840308b650a9e2cda1e1c4790226038407183c28f3b150c2a584d714420a7c23c832502ca059c18f8169127227044be80f90ea603841258a628ea72dd48f28b6a8e9f11e42a88543064a059418b8169091e24e44e080f904e629da369c01502ce05ac36f8b19009e11e40b2802500e20eec5a3854f12122fbc5d680b503a21eba328c069189116f61f882948a2b13c43b48c0884d311e4134889889eb145427a84788b3b21ec579451588f205940b488e889eb13d40838101246913d623c816502d2231407c898a84ab11e40b2816904aa11e40b281690fe111a600a831f0a96220432485650ac619fa1f2c3d10ae616720c8c5590d2a2d740c885ba87c72fbc8ea8c3e877711e4016801f15d5013e1dd801502ce05ac36f891907ca0f8c0b483290aaa0f7c4908469009e0644170854309ea1dc420785bc88d30f941dd801512320f7c1de84f487cb1ef41f1c3e315ba005c56d43e3864a0c7c19483170f650f0e57791ed15cd0eee5d9801316450e2e2228838802b005401b8c5e84772e143648b8081d711e40b581650056007c037854f15bd01be3288478802b0e2c00a83bb047603ac0b58bab001a2ba403784bf243e05a402883ff115903ae00a83bb047603ac4688b1481d7303403784bf14420a7c1dd8be9002a08ec60481cf037a1c948ec855102ce152c0b48b6d08c208dc07580e501de22321ddc16b02ca0e2c1dd88b112450eee1c583bb162a01641e143bb82ce01bc25f8c0d14420a7c0b58085039e2eac41e88de802b005423c816b02ca15542a5802b005a00945e78c27168623f42a7876918120f921c5c01502d6059c2aa854b07ca0f8c042423b80de12fc510829f23f21ce41dd8c0c80df30ac2a58555002a08ec03283e50aa2150c0b5816500de23f4613848d071602dc23c847b02d6059c1d180a112fa019c439438b8a96155400a806507ca23f42a8816b02d200241c58ae880df08ec4688b430476152c2aa801500ca0f94037823b00b211e40128a21053e14542348c0c8abb074443b423b802a2c5411d8c0907c70f8c3b443bb907a08da11dcb1504760eec28ac16702ca25640b488ab0aa2152c5b6846101c626f21ddc16902d608ec2a881670a962db42308c0d0776206441480e310dd0eee23c83bb1686009411d8a21053e02442348017175511a68fc87390d7d0eee11d8a21053e11e42a8854302ca05a447e8c27091a11ec49c89c101f24794606423b847600541ec84f5002a0e8c1ec832502d60ca40b48bab001a2ba40278a01126206aa12ac99f01f223b211dc015074608ec4878b4284770054037c3a3012a11e4012826708d611ec1b68c26802b01bc159801481ef01ec408407982d6059c0b481ef10fa01dc4054015802a30a4037847912322c5402e80790ed213c45a18025056e28846158b6d097e004435e82670f2211f42208c3908a2176461b823b244901e600a8c2912322c5403c85f900ba3034037847904aa30dc46a839718620efc0f780f901ee03ec1f08c2a84ab005460685510a96176c12a8b6d08d2090c28a4079802a01e42ae8be880f304ac037401580f2006c00a8919160d01e603782b300f102a623d80a1805a099a03cc0a1064a0c7c194831700f1028605480a107761d4a054c065012a017405488bc814311e405084f10ed207bc2fc80f70d7a1dfc2788037121e0fbc5fa928518a517e63a785f883df059c0b4879d1111028603787ab03de1b4c5b98479004a1da45b380a10efe1efa0f7c47900de1eac01287db0d7a1dfc3d8876903de0e5c60187bf103d07be3b48479004a1acc8df80070d9e07bc5f98c5703ae06ec38e80990bf107be3b48479004a1af43bf81ef17fe1efe94291d507de12fc3f48a2103ea0a7c94f41ef88f20094032922f03de2d841f783f106de0da462147b180de1eac369c479004a019409581cf006e1b4a3d5c03716951e760b5816911ae01cc40a474f82d605940b3874f12a601cc418474f82d605940b3807b00ee2072369cbb10f561ec457743978ac20e5a328c01f004a2b622fcc16b02ca059c4c9894f00ea20b22cac0a7253d15760e88baa88bf05ac0b38867143a01cc4bb445d88f2009402d929e8707059c0b4887d00ea235a15ec479004a016c41240c7839e496204ec16b02ca05a4053809d10190286443847880e311e4015802d17a101be050806f00e20a7c22f803714ca223c0c08c43040a2432038c0a100de01c4054809508f2150c2a58919026e00dc26b888f0f3a2994165820517a902a6182875280e301bc192831f06520c5c038805d00f3246401b924e80e301bc03880790036031c5834079814201c4037847902d6059403c83b90152246458882cb04722c2c39c854f23f2009457e40a9814201bc0638479064a05ac0b2831f06520c5c5888b2704c209945858b2f0a9e)) (q (ReplayFast.packedGroup 6 0x1ec413848f08d22f0a07bc091009e47e4393816502ce0d3c00284bf02720a7c1928317163a2c342638b33253e47fc0fa8b0b033211a41394043963e0254037804280f305ac0b481ef01ee01e2021c34f000a12fc0b2816702720a7c0b4801502d60b8402b804f17ea2bbc06082bd08ba07d40fc8bd5032a066c0228042812b0d3c00284bf020a01bc57e8095169504161598784812b015c048804f23f21ce43938acd167e05940b384bf02720a7c0ad8b490ed213042fc929f037a083c17886d503aa2d04470874d046e09e411c4057802a11e40b58169005a015a037c06f0ee201c623c801f005600540b5816900e20b8456f406f82ca02543c280eb02d602d4048804f23f21ce4105806e81ff0244027929f17c901be0b5816502ce025405b8139053e1e144388479064a0c5c138806f08d2303c2c78c4c81d701043b88881125901de0f780770705028e0b3845f104601dc03a8962812b150c43884bf000a0d3c3b88551064a0c5c3e4848d04e2229c496409390a20d8a048c16502ce0c7c18b80950272024448c8093117a0cac15c4093812a024448c830509e2028a048c0eb002a024447883d310bd024660b809102ca059c04a8139053e05ac0498085014620cc49e85150b0201040e480ff040a08dc11c855f04d2090c11f85d51775024e00a86ab012503fe23c873923d615a49528c790d9231d2049c16502ce025409c81c1012200542a183250aaa0ca418b840f01460f7c4908093126209c2049c165064a0c7c12585430aa20244246847902d21a7442c809304aa1f5a075c16502d602dc20284f101fd02463e1809080df05a400a816b05c215442aa854b00de0d943768704812305940b38095064a0c7c08285530ed2092c60b813903820d3c00280eb02d200540b582e1065206cc71e859d116e2254407809110b104160b3816b010a154c05140ff82d6059c2f688bc81d705a400a816b05c212fc5108479008a03ac08980ff105e131c0318b89056e2d9a07fc01502d6059c36f88fd127903ae0b4801502d60b840b380eb15da1b7c47e8ad500b22b62075c4bf1442131c0318af9056e2b8a022c47902122dd2002c005008a0254510829f020a03ac11c80fe8213044c57740ff808a001400a847902d605a46078b6b05c203fc0898ae681d70014022809502ca059c510829f08d6005423c816b02d21ce439d91cd01d60b8407f80fb12b220dc03383c315fe0db436f808707de20bc1d8839881ff0254082816502ce0c940b5831702d220644558891122602440338271021203fc2a7848081ff05ac0b4809510320594455809102ce2244033810901fe23c2084c01502d6059c36f88fd15f9041623c816502d2041c08088aa81d711e40028167008a310c23e8c4d16e200540b5879108821144625856501d61b7c14b886081d701143c88c4316e211042288c4b020a0ec43bf8c3f07c601842788b46808b001402280eb181e001402280eb16e20424002804508f2013c1928165063e05a4541824b173d042611f8bac820b00542b2834d088a110462140eb88d604140b4801502d60b8407541058b720db400a816902d60b841948e3d07de08142da804f002a11e42a8832502ca0c7c18b81690f9219c435e824f0cba1dfc139869d0742214a037c325065201ba07fc01502d205ac170832901fe081471e40ff88d603ae1928329062e09c4037c1b10b3a13d2022c005002a11e40b5816502d2041408480ff113a011417087c300dd011623c802502d605941dd8b4712121a4405a4005802a05ac0b380450dbe001409b88610da601140758137800a011409b801502ce05ac36f88fd10be05a4170806f0f5504de00a816702d61b7c47e885f02d20b84037804f08f2099c3a98bf516962c7c5ba80c10226206426a813718de0aa44094005808a00540b5847902d2001410682e10b8a1d4c3d586470f5e044c3d947af809e1bac23c47ab809e099c609464784ae011410688fd000a17143d78169002a05ac170875302ce1b7c027847904ce098458f8bd50182065c0cd8647022620940214647808a08343d985c5812a171228ac01502ce05ac36f8b4b00b22c7a106c045000a03ae00a816702d61b7c23c8325063e0ca418b892916321eac4888095106624fc1388a76800b00540b58169000a03ac17086d2808b005423c816b02d20834278804500af009403782e1168d0116106814d056e288404a87b308f2013c00a816b02d21ac43d586cd05c2015c3a9836f1522011412b819b032e21ea106c04f02d605941068515117a191c35e877f016e0fbc13383a118a51eae02787aa8c8f005423c816b02ca05a400f80b707de191c170877100e1191e577864715d91ece00a847902d605a45b887bd05c2007c56d420d841a2dc4478804f002a05ac0b482e100de1eca3dec04f0f67099c5ba420d88f223c4027820d168e00943d5c26718850836478804f002a05ac0b482e100de1eac0b4801502d60b8403788f1009e08341338bf4841b05a400a816b05c201bc47887690f660a7c604820c8f67013c23c86b124aa1d4c089810b0b2a099c62945958d7a1dfc2ca83a0841b013c478847902d200540b582e100de1ac436686bd0efe1da4194831714421d4c0898a9104ae1e746298b1f10ea030410687b1952a010a3cec04f04cd1d4e027826715dd1d3e0e88bae829b) (q (ReplayFast.packedGroup 6 0xb5423c816502d22a0c11b8b9f00f1015e00a816702d6010c36f80850ed20594038854f00ad01160b3816b0086021419282d5039e0244027847902ca05a45ba8bb1182608fc44b91c3020603f444d404380860ec4048804f08f20274016804500de11ec039807700f30a7c03c4077869e150c2aa84f1081e1544246847908f6013c01680910d7a1dfc8fc873902ca059c0b48077056e05340498c4707c208dc2ef80ed16e6131c5c44093812202ea03bc091009e11e40b58165144226cc43284bf0d7e2d02039c09d08f201bc00a854b0086155402283e90ac6013c016809123f21ce459183b101260a7c03b8571012a01cc608860901d62d02039c543069e1544246847908f600b4048804f23f21c9c0b5816502ce05a41f085df03e201cc0de409588f22f942c79241180d024e04e847900de11ec027802d012201e64348a2080df010c022804f08f2027401680910d7a1dfc1d8806f00f20a7c51084bf18a647545fa407980860ec404e80450a9615541f4806f009e11e401680910d7a1dfc8fc873900ee15c46298c1317ea163c942929f18d60fbc38d4077808601140278479013a00b404886bd0efe2c8c1d88785097e0e7c23c802d0122013c8fc872717e61d3c0de406f809e11e401680910d7a1dfc037829f009e11e4016809123f21ce4051406f8122288425f84f118a62d2c1f8839a808b11e404e802d00860054022829f144212fc26a809500f231bc1548bf50d56161a022c4790122013c022806f17aa0b2c609406f813a01144968479005a11ec03b806f09aa11a203bc01500ee159414b4045802a0274022858100ee01a42c081cc80ef013c23c802d01221af43b591f90e7200542a8854b00ee11ec03c84bf243e01041f7846306c60dbc1a54077982631a48ed8bb080d315943644045802a010c1e8804f08f2027401680910d7a1dac8fc8727164601dc0228091063e0c5c15c80410afa49042b48c0700d23202022c479013a00b4591804302d605a451084bf198a01e45a58aef008a030440940778a860d3c2a8848d08f200b400a832502d6059418f831702d201441b7833f0496024c3c282b9097e23e403c80770129024e23c802d022e15f41f79241012502760b58165013a01c43b78056813b05940b38005097e04e414f80430122005402784790aaa152c05083e90ac647e439c809d187e310c60784c70b1e313c19d8c4c813b013c048816502ce12fc35e877f23f21ce400a856302720a7c1d8847902d605a417080a701ee0adc2b8809d0b1e08dc07f823f23b608ea07fd241177d0276027809102ca059c35e877f02720a7c23c816b18222f945b580ff15ce4a140fa8113016a02745a040f7812203dc05dc0bb182103de0b28167097e04e414f8091009e11e42c782cb046e08e412b80f718b6131c64540f78f9205a400a816b05c20c94194847510a6131c0d9819717c5029e0b2816702720a7c051cc1316ea22cc11b40a1800a12fc048804f23f21ce40508785243e0ffc0b28167000a12fc09c829f0122013c23c8c0f04720b2c12b83bd17a10286048804f23f21c9c00a804307a205940b38005097e04e414f8b23056e02843288bee81430ffc08b406f8122013c4348784808711e40218005005a01bc03c8b1e808701bc021816502ce12fc09c8305056e220c58e406f808613c4037407988f211ec048879c80df0244027847900ae01bc5a580a102ca059c25f8139060a0adc5a484c716b501be02b8091009e005423c816b02ca059c0b4806f23f21ac439c86cd0146001425f8139053e0adc03c84c718462e2462782e1059608e457c8be304ae030408987b080f305940b38005097e04e414f8015066211e40b581691886304c5ba82e10b1e2bbc022823718d6030411f824300f231a42e481c30d91028e02780910d7a1dac00a84790aa2152c02083f1069a0d24231836f06c60a5c42840a184ce11ec002406f80ae024400a804f08f205940b3806f000a12fc09c8305053e30448fc8739046e0b2c11c858f10a62f4c12b8c5b0aca1b240e2819880df015c048804f002a11e435e879100de12fc182804118a60e2c1a6406f80ae01bc04ac09108f2304c23d87aa80df013c04886bd0f220254221806e812b11e423d806f80de01de4598b7480df0244027847915060cb412b83bd17a9010e0378b4d008601bc02b8091009e11e42a8854302d6059c2aa807716322b2c050814f163e123423d80950d7a1da42078b1d0ed6137c1f8860906c628ac4bc886b0846129c16440a1808601dc58c806f08f215442a181650aaa2c7c246847b012a103c58e83f1137102560218b1908f211ec03780570122013c434810480ef010c03785510a860c7c1948095020a123425f81e900ed01ee35e876b06c501de0028091009e11e42fc807b00ee03ec0508c5e812b15442a185550ed2103c2fc80a30136123403dc4790bf201e407d816b02ce2152021c06f00ae024400a804f02d605940b38169069e0b8400284bf02720a7c0828095008603dc03d929f097e04143b485f90122013c23c8ae3018201e407d80f907c22f9203dc34f000a12fc08287690bf2013c02b809108f21af43bf91f90e4e0264053807901f603e41f08be502ca059c1a78005097e04e414f8091037a07445d7834f000a12fc04885510a860c940b58167063e0ca418b84c7073a) (ReplayFast.packedGroup 6 0xc6c024404d85be0b7416c895f06360aec18e854509fa19ec27c84f313e6088437e86ff24161bc4362804d0432012602481268433257c4fb88d30432022c06f42198062012c37b89c8809b257c4f9826913f627dc0af808d107e01d420f804d11a635dc58084a30ef2130c6b7404d824e00c402680d304322722134c0e1245229440188049139220fc03a841f0432034a110c7930ec601d4070883f009248a208dc4b309760382058c2dd05b2041c07189f505a627bc17382df12be1a8c0af82bb063a136429884e709d613844fb89f313f614641d180a1008a27e425b84b311a627c407d828b02a61c1c47086f10e9a046c018803f107e037405889e7042a135c4fe86792491041e16e82d305b227bc17382df12be041c27589f3086610c4213883f13fa27d404d8155140e1c22083c41105ba0b4c16c82df12be1a8c0af831b0cc6041c4708755093612a408ac26913f1041e208854713de0b9c351815f02aa041c9058779094a126c4f889f900de10dc4fa809b107d041e4f782e702aa054c0128411020e111435182bb0f261d8c02c8011013247e446987d30952045412587e70bd218ea083c6a302be0aec4fb84a10ef214e490585f70ec6026407040e385ba0b4c16c89ef05ce0b7c4af86a302be0aec18e822113f2041c07186f92416495c4708155011e026c41f80dd006209c44fb84a10d861de44698415009227c2138c2dd05a60b644f782e70142029c4fd8521140609ae326868c820f0b6416e822113f20b7c4af84e7020e12ac4fb40e385b20b7411089f905be257c18d82bb0ec6038c34d80e081c70b6416e822113f21a8c18d80a1014e27ec2908a0301c612a4134c69b11a5038e16e82d305b227bc32682e705be257c15d831d01c61a32110c2dd05a60b644f782e705be257c351815f06360c7424d826911c209ac3aa841708260882061c0c313e509ae18e831b05b20b7416f895f05a627bc17382690e0e1e5c24d831109ce13844fb89fb020e14f425b84b311a627c407d8351090a17fc3018a030caa174a083c2dd05b20b7c4af84e113f61364083804484d3126c351815f02aa054c047809b01f620fc46980dd006201244f8841506a20de42f0878d09ce48fc4fb40e382be200c403920b0e161b1c3c981550832019404780e2820f0b7416982d913de0b9c28b851b13f2280c3018693100e1c2c0a9810701f627b4133c29111a509562f7863e844327cc108c9fd0187165c924409993de0b9c0ae831b05760c740a98155011e049491e82f90d36153424a84bb13fe27e44f886a3020e27b404c883f008e036c4e4806505121e4c37e86cb0e06498c18789990c7208444fa860313ce16dc50140998d46023c4f782e702ba0aec04c842313ce1de4905879301861d5c14489c90cda0882076c41b0ef2482c3c9806500ea038e06d883e81c3038446980e313ed038607680e111b1094e04c821301a1094627b833d1869093e307868e8497058425486c684770d440808484846318641934137884a04da106c20d03e2431c0ed8da4841b40ac6c581d71ff107c60e981d11b99046e07d811a83df0c642b181af00ae21b20f4c1170c56135415b89ba83c3194c0df868703ea1fda0eac1d30b1907361fc804483930f7c1a641c583a2004c50d41c39d92075c6b341c18b7e42d42288ee682d747cc85d41699e5e08fc888415b82b608fc122912282b7056c79f41679e26259479b41659e1209047a6415b84823c020a7c7810d5d0536281843b092e115c3be41218a0a104c26e410981ba042405780b1131904264ca80ad13d5041610a885a819312542a6816108d6032407080e313f627dc4f889fd0a0612d435285390efa27fc38182c524c61db4145879314760194082811b09060de2064c4950a9a04240a68031019228f409086a501ba037c03280390a1e142c4cb80af1459032601884950a9a0584281814f019214e4032870301be05045048840829f1a9451f84b5146210ec5bb414d892a05840a68503029e14e41858598829f1c0c1628141023a0a0c4f7414d892a27ec1418598826f08740684109892a0584351828b0212047447986f10fce1df42818a15147611fc31b41098d4618bc23584950a9a00c4082806500720324287850b132e048451680af01b904160b0803101be0414084812109c2140c09b86a30ef2482c3b180e113e200fc41f4137943200fc4274121942a00fc42541098212285c2128842821300fc210884c820b284c01f8848820701042af40ff834e06a402140fd81fa348c1228cc281fb090411f8cce81ef17642bb8a2e81d701841f886a6817710a421a9212800b00141f540a7800a1cba051c00509dd02860028612813b00141354095800a1772049c0050b4d0246002870c810b001422d4079800a22ba03bc0050cd101ce002858480e300142fa4033800a00ca037c00504ed015e0028252809f00140904045800a0942021c00503c1005600786ba800b015c00a816702d6010c36f80850ed2021c1d88091009e1af43bf800501260adc51084bf073e3042002c04508f201bc002826100e22d9411f8ba4800b0244027805723f21ce4022847907c208e423d829f108a0012038c01502ce05ac02186df010a1da404383b102ca095c1188077000a12fc0cc81c1027101be0b3816b00860214048804f00ae47e439c8045064a)))) (q (q (ReplayFast.packedGroup 6 0x2be17f80af107e00fc36140b385ba0b6401d89f1083600f404c804505a627bc174806f13fe129403b82df12be057c15d85390eaa1c0c92b920f0c0627e405384b101c21d8a04dc41b02be1934090850701da27d429c808f0e0617dc0938793131e01d4057883e81330b7416982d913de0ba401d89f100de27fc252807705be257c0af84fd09e627cc4fd841b0c9a141c54c409785ba0b6401d89f100de27fc252803d05be257c0af82d313de17fc04c804509fa13e42798096813315142ff82dd05a60b644f782e9007627c403789ff094a00f403b82df12be057c18e8311124219e42cb89f30836222c28985110a0e263c4fa89fb09ae10140ac406f80ee0b7416c803b13e20b7c4af815f06360c74026892100de19f42cb8a030c860a7431e89f3092a12d425788d301c22a1430b841b13f227b4286827d02021b6a04bc9f313ee27ec20d87a080ef0b6416e86a50d3e1a8c4fe8a0313fe01be18e804d063624842b7867d0abe185431e404d8b26248201ec2dd05b200ec4f882df12be0b4c4f782bb063a00f44f9806f009a1a7c501852900ed01be29e82dd05b20c6c24f84a513ee27fc033c5ef0c85013620d850102be03b429c808f0bee049c4c7851d0a52149c4fd8a0313ea193426e403d85b20b7416989ef05be257c29e85010a7600ec4f8815f05760ec401e883f009a263c1738067101201bc04b8539082a27d40278519140609ac4fd409785b20b7416982df0d3e280c03bc51b027101be29e850105ba0b4c16c89ef0636127c252849913ee27fc4fc82550a2e14842ff89fb14061934347406785760c7438185f70f26049c032808f01b50136280815f0a3a14a4293852313f6280c4fa89f90c9a1a7c17484151332126436387490e06201c15582ad0ec61e4c127805b046a238c3678730807b0b6416e82d313de0b7c4af8501007627c40af831b084600f402688d3094e019c4c785290a4e148c50189f513f21a7c1a8877d0eda0de2033c53d0a0214ec1738067013627d4027851f140627e434f80fb02e5019e0aa870911c21b143aa830d01a1013616f82dd05b2257c16989ef007627c418d803d084614040af831d00ce263c04c804d01661c22033c53d0a0214742948523052227ec50189f913da193434f82e909321edc127404d884614f4280853b02be026c04c89f511c2013c28f8a0313f21a7c24c8754807b14f4018803f2452234a01dc2df05ba0b644af82d306360aec026803b107e00f402280c30ec61e4c032807513e6019c018922901c20cf4527867d07d9019e15d82d905ba0b4c4f782df12be057c026803b107e00f402280c30ec61e4c033807513e601bc2808077140614a4027898f13ea0b9c0aa84190e121b1409b825313fa16b44f3407785760b6416e82d313de0b7c4af815f009a00ec41f803d008a030c3b1879300ce01d44f9806f0a021a7c04b851d0a3201dc4c789f513f20bd4071841911c227fc3aa8497093a27dc46985ef0539025e15d82d905ba0b4c4f782df12be013401d883f007a0114061879300ea27cc032850113f6193404b80cb13f2148c09c409785ba0b4c16c89ef05d21e64403868c80df004403280450a020314037898f0a3a14a4293852313f6280c4fa89f905d2193404b80cb0f461e643a488070556093c541406f808a1404173809b13ea01bc027851913f2280c4fd869f0c9a032c3d1879b0f3217dc3aa880702a611cc34740cb8992132c21d83930d0a27da061c9ef008a140437c925711c21e6c06180cb131e0b9c04d815313ea01bc027851913f2280c4fd864d0d1e11f426440cb8a02147429489fb14060ba413540c38df21e6c47092570e0627bc4af850102be08644fc8127131e1474294852713f6280c4fa869f05d219343478419099211bc29c403d85b20b7401d883f05be257c15d831d062214f424a84b9095a12ec08d89ff13f2234c1458049011e00f446d811d00ea1bcc4f980b38d8a04dc4fe80ad8b2e2482024c7630dfa1bc43ac8159131d00f616c82dd0976234c25c89ff05161a8c25689f905be257c08d849502be0b4c4f7831b05760c74047803d019603343b186fd0d96482c378830f0ef21d64172850b131e279c05989f4807b12ec469803d139200c425c89ff051612b44fc811b092a051437c86fd0e5a1bc408c810113da1cf40d889e702fa0b9410981fa80770b7c16e82d912be057c16989ef05760c7402488d30076125425c84ad023627fc4fc86a30516094401880df01ba01940a286fd0d961c0c3788759131e02b405789e713ea041428589fd0a72104c06142518516166201dc2d905ba0124469804d05be257c16982bb063a011401d86b901be023c018804b13920a1c134825101c109a64af85990ec6127437c89f911c20862128c2dd05b20c7401d80df0096272402488d3050e0134022850105ba0b6418e8461241a0cf42ed867d0bde27cc49089ff13fa1a8c254841d0496283201dc04d05b20b7402488d305be257c15d8065007600c402589c9050e18d44fb85cd011500ee024831d01ba0134022808f00ca140416c82dd11a60b7c4af82d313de0aec045803b13ee038425181450df21bf44708795043227e4128833107be116422a85db08760a844fd86550a3a280c4c782e902a90946204838c843314044f78523131e049e173815480770944204803a8093) (ReplayFast.packedGroup 6 0x280c17482210df2495c320920e80770b7416c8031007627f421884350a9a151c376403b85ba0b6401d89fb006200fc21389f50a0a10bc4f88433107e0b7c4af84e10d4a10440af803d13fe129436387cd092500fe16e82d905be257c01d89fb09c200c420882bb062227cc02385030a0a14244fc89f5131e10b4214883f13e201d410e879304361bfc04786c50ea2034c01f88d2808f0b7416c89f305be257c01d89fb09c21a94018841102be0aec01e89ff020e263c023883f00ea01243c9927313f1011e16c82dd05be257c01884110a9a1a9401d89fb008e280c270854702be10dc21689f113ea129436387cd09d2279c2d988c908c50126352815f00ea1e4c10d920b011e1de418984a911a5011e16e82d9007627ec018854d0a8e011c4ff85ef08c5011e28382dd05a60b644f7864d05d20b7c4af84e10d4a00c4208815f06361a3440386c70496126c08a403b806215342a3803b0cea118a01dc0310a7e151c01d804705420f2c26b4047806214fc2a384d700760e94464403b85ba0b6401e89ff006214fc2a382df12be0c6c18889f309d600ec2f585f3008e135c0248a03009a12a491f88d2809b0e4c16f82dd05b2257c4f984eb0d4a00c42a6853f0822057c026848b069e0fd44fa851107e5013616e82d305b227bc17482df12be27cc27586a5006210440af85ff11920e9c4fa8511111501261ea85d2808f0b7416c89ff0d4a00c42a6853f08220b4c4f782bb062227e40238a030c52174c36485b10b6627d44f3850b05ca08545128266808f126c352803108220b7c16e82d912be057c16980b313dd00ee16e85c30062151c150803b0ac626a201ec0310a9a0c6c033403b8ade1682018c2d905ba0b7c4af831b0062139c4fb803b13fe12d4033403b85ba0b4c16c803b14060b7c4af803109c227ec27389f7014214ac26c80b1131e147402284b3096e234c14589f113f2180c4f782e914761ffc3ee403b85ba0b6416f895f006213844fd84eb13e6139c4fb831d014612cc25a84b713e227fc469821105160c4416e82d905be257c27089fb0a3619542e985ff09ce27dc2998a3b120e1f9410a85fd13ce171c2d9858311922ce2018c2df05ba0b644af82d313de0aec01d89f1007a01dc02689fd0062011427c84f313f602b402389f480630b7416c8031140600ec4f8804d13fa108401e82df12be0b4c18d82bb063a0c4424a806f013212bc25e89f911a6038406486550ba6186c4f6810104fa046402486f30d5a17f40d586831391026616e82d900de27dc24a8031140600ec4f8804d13fa108401e807705be257c0af831113fe026436385390eaa1f9c3e687030f36026c4fc80a70ba617fc2e583090c71029e16e82d90c8a195437489fa81370b7c16e82d912be0b4c4f782bb062212c446980e10282029c32a89fa81330b7416c803b009a27fc0378031140600f403b82df12be0b4c15d831d0622026c4fc84b111a60384053865513f6141404c40a78ba617fc065409b85ba0b64281850f13f604d44c7406f85ba0b640188a03007627c402689fd084200f418880a7096a01bc25b89f913fe195446985d30bfe241c3bb82150a16279c2db89f480630b7416c803d0136011401884b5018627fa018c03d0136011424a82dd05b200ec4f8804d13fa108403b82df12be0aec06289ff0062160c33c80cd0a1a27e425888d301c23d0c344832311d6171a066c58302be1b1c3e685c6818b12540af84af097a27e4070850d015f14e43818762813701dc16e82d9007627c416f895f05a627bc15d831d09fa13e427989f313ee27ec24f809a80630b7416c803b13e2129401e807705be257c16989ef05760c74018804509fa13cc4f9809b13f500c616e82d9018627dc16989ef05d200ec4f884a5009a27f4210807705be257c0af82bb063a151406289f90962234c07080310a22144c4fa898f015e27b430280cb864600e63ef920b0ec500c6145815f0efa289401c86f1043a019408e883f0062037a062c50d0c061b1c40387e70d1e18cc32285db0541030e16e82d9007627c402689fd084200f427c80a7008a27e425b850d0c061ddc46940b385d21434301888a815b0b7416c803b13e201344fe8421007a01dc16f895f05a627bc18d82bb063a011427e84f913e627dc199849f0136280c2db89e7146e1f34365874b02820dec0708031245102664fb849513de257c4fd89f113fa10840af88d301c203240a089f90dfe482c25785fd0ef227fc2498a370a121b0c41f8031021101be16e82d9007627c402689fd084200f416f895f05a60aec18e80a713f212dc06488d2808f27dc24f842102be141436385390f9a1c0c341849302821e4c4e4883f01c20194023873e809b00f416e82d900760b4c18e804d140616a42d685ab038e01bc49082dd05b227dc4fa89f105a627bc18886790b2e164c2e989f3068a157c199861d13f20d9c1a890f3012f44fc15490b080df0b7416c803b13e20134501803d0b5627d420a85a900de27fc252807705be257c0af831d062213e4053804513f212dc46989210a1619e42c9877d0ba6157c3cb85ff0c3e08ec4f6404d85ba0b6418e804d015a27ca026c03d0132011404b82dd05b201bc4ff803b13e20b7c4af82bb063a0ec405985130a2214344c789f513f2029c25889f711a6038419980af13da181478b804d0689)) (q (ReplayFast.packedGroup 6 0x2540748063001a004c0e98241000603640698c450896158c2ac80a7012a056405d80d30ac6334c6bb838117ae08cc02980d7008a051c1ee808b068e07ac05082cf027103a60488f2a816f0244069844b012a15942b18369070202dc7968f2f1bf23bac66381d30482017c0068c1d01d102de1b680d3188a158c8f885210ab2029c04a80b70ba6036679e8eef014a3d0205bc0d3188a158c8f8868706d20e0419f836d089602542ad87010c46186406c8199032e07d40248155011202dc1158f3d01d23bba115ccc119a6332415484c70e51089e76d80412102034c2b1909501a61594098908f01a6159484b8225047e034c228822b0f221f541138975159204fc2f484bf08d6198c5eb836b0c920dfc1a08f790f6a341a115c23f002e156438b809f15424182113c4510f221f5456485e70c0e4262112c0912115088e012821a844311ac564421d910a050c39c40bb8ab61a5405d84870f720daa10dc0170ced086611f8b0918e508560e182a90e6d084e00391f90e1e2d5a108c3ef02a1082635687eb04ae066c0dc41fd990625d209ac405127604d40a841ed801a33720e6cda120b10646563897482e7277c44240bb8be205cc268804507f202ec1b441738d2a156404980f70c920ddc14f820116f221fc0b98190838b076c40b4129806226ea069c03503da42dc87c8fa71e22452c0e280d31cce017c012812908a247ec0b1c02500be152435b8a830f221b8c596412982c6407400b921681a700d487c81ed216e3c440e28fa7008244dc8fe914300c6034c0e7901d002e1fb419682570d6a41f2069c035008244dc8fe914321f207b485b8f11038a452c0698dbf0252176c2288465039a29042c183bf03ae0f9c50f41cd83a204c44fb4129806a43e40f690b71e2207147d3806300220cb483e816303ae1f3c80e40d3806a07b485b8041226e47f48a1806321f2073478881c522963e9c154915503fa11448a881630ac2029480e9153154204a438a8a5901a507f68a58f111f4e0b048a9843d03f6034c4e38233013a04a20fdcb510dc603ca094c9c701aa08cc094805283db00d487c8035008244dc6d08e67012a41f40138091228601847d38f1104c207148fd8a82839b00d48a58035008244dc04891431f4e3c4487c81c5046e1ce40e68e67004a01848fd91f8839b47ac0489143072236844e5907d216e11ac015826100c610fc07391f8838b08fc80e41c380c64ada0e0c0371f9506ce23b80d082370aa4332811a80ef2f5c1c08c4500ee0da2023c2f3008d019e2ec80668363016c0e241ab801e1d72083c451020d033e03180ce82e70a6c233416b8ac60f920b0c01b0671057e0fe868080770a3c01d415d80c6480a0aac1ed044e0b6a0a9c207017902de05b81531a9e025402d8df082a7017c02c80951ad102de05b926082a3082c05e414d836606b41478198822b04540e881d31ac105160e881db1c9101e600b80191b11014603c80508243098409040db84823c5206cc52309220bbc3134079808a12c406d80d9045601e20a0c405022d04de0e181d103a635ca036c06d0e99049e093823f04823c8a093c6971d810496030805f2145048602f84c481db332c0768ec6823b136c0a6411b94d208da08cc24103b6476c00987e2811b1af43b5877f011a2c3a021c26f04da010a08acd5303ae389a085c3d10ac62c5c436410980ee0daa083c15103b9041615b80f68203494c5dc8fe2818308bc00483bf01821dd4367871c81bb14fc2bc80dc81f7017c06740f1801a2a2a076c19f1db5038e7b18f5504863a7a070c1990355037e11f82451f350376201872081a7349c01b8d388073106c271803881a307040b590dc819b3b1479c82411dfd032e29f854d0919032666c802519550316238808507ee0c62061c45101e102fe1be8044816f10a421b80b68167101c0e640b182c20574016847b0d62495408540af8aee484c2e0822505f902b62b48d34814f08241bb83010331000e00182a917c1028e2b48ca2813715a486f40998a9a1caa046c36308760e8203bc51f000901d611f8b5480e708d419780f280df409c120916e80cf13541598695049901362b48f408093088c40d4047a41e19ac0fd403f87020da201ec263150500ee17b80728073127c199878280630b7416c82df0636257c018854d007600fc16e82d90062011c41f803b13ee10e44fe86a505760c6c16989ef05be257c01e84e70822057c05782dd05b200c4023883f085a27d421b89f105be257c01d89f709ce14fc18d82bb062214442858505140627e44fd865504620c842e989ff13da17fc13f80391475011e01d803105b20b7416f895f05a627bc18d82bb008e0124297804d13e210bc214843513e627d44fe80750a22142c282821d140627e44fd865504620c844ff89ed04fe0b8c3d4404d85760b7c16c82dd006200ec023895f13ee139c20887630dfe17f402689fd043a172a026c2bb05be0b7416c895f007627dc27382d30062011c4f787630dfe1e0437e87950636012401e842b086227d44f985110a0a01d41998a0313f60f2422c86550b06176c59c404992be00f44af89f709ce10440af804913fa1a940574049817e27dc4af8435086227c41a389f3011a0ccc03a8d6c808f0c6c4af854d007f0494070403d93ee139c2a6852d093e128424b89f113fe27e4217823113e6) (q (ReplayFast.packedGroup 6 0x93e1278dd703a24102127c1d7049e363a134c387008900c6018867e84cf111409f4263801a0dc212ac01b001e335208acd27022a41f2129c56b1a5109361ff85b906d215e41d483d1049909460088013001232fa0b3c16716a1093e0ed81d31b510936038852101b90486154812082cf47a44ba414582ce05148a6845122ad05162278c7a822b067c80e410b822a35540a28e1a81a7016c8e280d2818b0f4408581af069a229406284628497131c15483850552131c465860d126d091695586bd161d08ee1dc91d115e908c6226835e844f1134113422b864214941b6422788821e1c20089c4821f11ec087422380361c5c39d86bd25861c8a110c2410005087e2f382e304fe1d0a109c213076622a43bc926305d6087c31c8307050a19bc2f4421f8bce1794163866e84271a8435185e4836302341998b0e82ff168c639417585ba166c10f416f8712056601a834a82370fbc94440e180be0cb2069c1b10fa226c205dc55b0ab22f6a027c5650e02153432e4035806a013c7af4035809e00d480840738016339201ac04f008240a405d80d3188a15642b1807308161c8434389cb08d6112c6d08091006a013c0ba904d0cca3ffc154864f0fe61fd48f5873b110a09847f392871fd102ee069804f0aca4122039c091009e034c2b280bb01c2046c7f390391d8609841218451100201cc2358bd719dd046e02780bb01c200d4069856502b2046c8244159809e3b1a08dc24308a20b045fb8feb04c21a64400862f08d641341c7904a81c3013c81f40bb809e40fc04a804f1ffe05fc0708035009e034c2b18559014e15940988063023605d405d80a5080e3b348298159048611444d3834111262bc208dc04f03d6034c2b2816f023641520f5c06303bb131c0a187270e72076646781c28237013c08d803482ff013c07cc0912069038602780951ffe00d402780d30aca04c403180e1017602947669053048611440fd8cf907022f5c578846b112612c440080f911fd038601a804f02de038408dc24308a2046c82640e180c6013c06985651c52415401282a9098e16545bc814300161c9c39c8cf7038622140d381a903ea095c070416f80c600d402780d30aca3b2c76782a9098e2fb40a187f2806b013c01a8a40809f05bc027925082df013c06985632242013c069856502fe3c0489191171a3e005c5eb846b02dd05fe0bf804f214e013c78081d3009e034c2b291231f2e445c0ad81dd08a21c5437280f282ff013c048910d009e05fc78080d30aca158c88b815b224e448c89084c708a2246a0bfc0d30aca158c2ad85590c5604ac15b81750b6e05fa0c7c00d002632620bacc450ac60db41b4837f051905be2288245159204b43c3819b0dc2478c360412d827a1eec564412386fe1e7a088c2990ff103660cc8abb1c7a0c54139409f803a084a027c04f01b207ac069804102223ecc7578fc9013e2b242358bd70245027e757801703d6090409685590f0e1e44387809f15423e12091c0d30aca0444757813103d63f2422880411f6609040d68ce1033e31cc4e68715068247ac110836a822307ac096804102223c7c0ec916a822307ac472873324aa098401580d302463cd40dc819b033e04443608d3882230444069412383d62394399925504c200ac069816f02230444086846b06d62f5c1bf812282df04b40f581d911ca1cc438787330e320984015824101a6088c0b7817503361b04076416f8ab2073c0e9816f1dde1b640c7422383d604b406981d90122098412087fb065a2e4c0e9819b033e3bbc3608d2f1b42018465941d991ca1cc43c7870f0e721b941308241002e1144267889706aa1a6416080f50bd2076419184ed058507ae06985650082425c8bb8fd11e7e056c0158261046a1ccc0dc92550336067c6a08bd70d8211ac224417f8cc2249c32d412d825a05fc0698563212a3f3c0698563008245d41308f3d002e2004267846b02262f5c69f417f81a6158c8ce412d888e034a06cc04f044d02de030801d0435028612b861080a708fc00b8aa1180a1c4c12b8772809f034c2b28053016e112c622809101b2013c050806300be3a0a050c01702fe034c2b285631d2a088c7eb404f809e005c050823f170e1e440698563025a086c012801f196a2f5c1108e88809f08fc00b8b870faa1e44069856300c6017c74089711d0a013c73e412d802e04b4050806300be3842096c0d30ac63f3a050c1d30141036605b809101a6112c029823f002e158c2ac80a7012a159409881eb170e1e4409680d908a22b244ba846b17ae0dac1b6837f0682101c091815917363e042638f8c825b08fc00b809501a6112c04881eb170e1f543c88c4521b2013e069855b0ab2114456489750bd211ac25f866306d60db432c865f067e0dfc1a0804f025a13fa0f5c0d30aca43547258f8902ab018411140d9a19e1f8472282231f0502de02980950082431400b80d30ac6010405b80d91c1a45d206cc0d30aca158c020917d2302074c3fd82570d5a301402f8e7a816f034c02080b701a6158c4ad40b78aca158c2ac8aa10e2246fc05b81d3002e225c12b86ad180a017c48e40b78d2a0ddc0fa820b019e03ec0338e6e80a701040298f1e8007074c001897080a7025477780d30aca3cfc06985631e7a03a403181d300a602866428c0480a7074c12080031e8602dc20380d30ac6) (ReplayFast.packedGroup 6 0x32a400b8ca4862b00340058dec861f473c7f1430b8ad6412a177c3b905dd0c0602e806100c63552179c06100c63902178c3af019d0bbe310833685cb08fc13240cf83a6033a13cc01d04f109b62ec826c808f1444023424f836a093a0b5c3d102d50006000835885c30b847ae40c58ac603120e0c1c11f510b2e2b682e48547006c80d4273806a0cea0b9c1f523b205ca073c0e7195a009466d40e7803a007c70540e58002039c466843f01ca2d1207dc3fb157101560058ce8807b015401e8bf080ab03ec01e8055116a436207dc03d0212460c03180fb007a3f241808f348127437423b90da807b0154139803d01f622d42b582830546005c04942a3806a0bba141c03505e103ee2b582a2807b15b401e80551b423eca01ecf9704e63abc7c28017047e018c1418eaf047e005c01a803d01f50a8e01a82a284ef00d4450427382120154139856d059509ce139801702123caa139c2f3006e04248a190d11f7e0984795823f065a08d402d87390e623744372870f154246341ef8863088a09dc079827285e7042488642ef9102439a165d1630afe0b2c103840b24350b9e2b58fd882db0a2c39c412b802e0034663406d84820b9a02ac10900da39fc72c805500c603846fe823f065a385202ac05501c3005c6fe40559bfa08fc70a8261046a391c39880550255024e031830080db01b40068017003600d42b6830e80db01b41798f351f92445c11f80e080db042401a809300da05b42b580fb91023f4a036c10900da01842b5919106164342036c1090126009c8fc87150e7215ac036857f06160bba036c109012600dc036819c8127009c18a805f23f203ec886809305f10c5618a90a685e743642b5830b234101b60368027006a22041794315806a15ac272912484b3004c00b8d6a833b3e9c1808f1080db01840af8739004e19145fc8af721ca090455591c3238e09640ce8bfb00d9097644090ca830b06340c281b880db08d411b825d00d90c4e2b69100812730542ec806104fa43e423b91230ada440454280931f2d0c3e7888f1f00ee332a186d16b229601dc69c430b806a1392184cf231e4a28cc7904301847e0cb217fc56b1f890bce79582f32321013e2bb888100d2197404c804e85f315ac89242df87622b02165c56b232109ce6e89163228634bc1c082d6849b15a488940fb83f21c9c07d420d833e34e20f4c5d9106906ee2b886708283113c2268f2e80333b0400c9016821315b40489029028204240dd8091179106ee08481e9049a0acc097820d07a609cc8a690b503a607e402f81bb0e3e1c3c5508f0e84e704240f4812f00360b2c048856d04e645b2165c20d012215b4861424d9cae093415983d321ed0936126801b025e09cc88c424d841a42920f4c109049a2f24126810903d201c4732424d82123754084817505be43620f4c56d021205d412690d903d2006c2c581811b910936048856d21fd07a60488e70821315b417f856d02120acc1e9812f03d200dc048913921e63e840e98261112e3c2a0f4c109041a0acc1e9803703d1083615983d709aa04bc08b857d03c60adc31585b70e89015e02b85fa821315b40a082cb06020acc1e884d5036a042417c824d041a0bf42c44301822e04241ff8037202d0b8601b8f56859704240ba8300821305042b6809105960ba415983d102ea0424048820d1b4a16246ad410982ea0244862858b1ce501c6159811707fa01c4213803502110b2e18484d5006e02446de8e631f42004c02c82cb053e03dc1704309806e024487941e9812242c20bac2b30c5604ac0ba81e8860f2204817430584a232540058d66860302447fc42ff812240a217ecd8b00223b0217cc0911c3d0bde00b8ee685eb006c63840fb81f64482179c23f00790bc64408f40836706cc77842ef97463d02175d1f90e7209041da91da84c7074c13140af8d2a02ba174c0131b950a1e120828685cf2a940bd42e58ad645e2171c7150e722e8a170c56b22790b7e009858a85bb081c36b42db80ba004c901426b86de0e641d8826a845747341b9406d857e01b20a6c22b029a0ef216cc03500ed0a76154829c819f1c5439381770fa2033a155c2a9001a0aaa142c063005a0a1216ac47d250d0a6614c86ac85a7018c02942c988f603aa163c029058b131c90142c3804a1bea15ec37501190aee00e80610df50a7600e800d05390ae6120800d013d0ab60ff8b588557007c14e42a185520a7603181830537497c94f429984ae2a0a116c035110108ae2bd8a11077a0814116822b0b750a4e12080a1942202841de428f8482084c5ac426584ca0094541428b802e2ff2144c7170e762e8a143c02110ad0a1600b84c70f59096e031825b027d089e11f82348427018441d4093889a160c32285ff0056496c11386b7076e12fc26087a7012612541094245889a0912141c185031a2e4a03dc02900f509fe23d928684fb158c54241c7853e073c0e3415f804e07fa0a6c563040a01dc115819502be053213cc2a900be211a002c381000909de23d8261119900161b58c4509120012139c1d30b1108c61ba823082c30dd40b04271801a067c1308b92809f158c02740b3808a02cc581426989a613340ac838904d109b634a838f096a09b2137c3ad12ce1ff203dc06107e201ea136c625052618b20b5c5630ae605ac0d785a105ba28e2135c0350691))))) (q (q (q (ReplayFast.packedGroup 6 0x3e548968fca842b08fc10a41e180c60aa444287390e6a47348df87ef074247541f7890503c240aa0b6c16d044d0c0e77581b921450c067bd81b91d450bde0698dd0827b446409e8a3322350bc62b4919085af0aa410c422b898e221415088cb0e720d7411542b18542403a06cc20b01b10ab68fc8739110a413209bc1371de2076c6b4429d847e2e1c72840bd82ae02f2144c02d08f619ca0b9c06302e50a1e010802b19a9098e12181fa84a700740108e1884a3035c81941d79ff636340eb9036846700740bf40bf806a0d2c9328a67087a02fa101cebb0016339a0f3d0251d8602740058cee82ab055467d4089860a3352039c0731d7101261ef82d703ca4a2c024808882ff01640bf41dd81aa33ba0e8cff7006e3ff20dfc5692041064e0fa819282ff0024229417380b636320aac00b1d9d051e15481bf02e61ada064c4510ddd031606281ee808705fc05080430246032422585f1188a025402281b306010326050804302fe048c06b80c9089617c46228045012a06cc0aa801f003a354470481471bd5055600686fb098e47e439c871504362d547a18af702b50326050804302fe048c06b844b0be2311404a804503ba079c0aa80c9060607440d98c8f004a324a0f3c04304361bec8fc8cc1098e033c66981e91999077612881b387ba0ac20c6c23f055905fe06b81e702fe018403181b3031a07366d09060831b01840c688c083670734719417f83ce05fc0ee4155994a009465e40b7a3c20e7a050c0b70142035c0aa806100c63a446d090e682ab00f40aa800d00421dec8d941558086350a05bc56b0143028484c80b7014205540d98095050e112c74e82ab1c2d06ce0aa80a1016e003406b80610576027c2638f4e82ab02840aa844b1d21055632280a1016e00340d980610286027c144809502aa033c101415595ee43ba05bc0a1008634142258cb919a2055467140a1814208cc00680d7016e426c263824b057641846d08aae829b07445f040b7814208cc0d980d7029a02dc129414d81ae0534125844b1d25094e00682bb098e3d0a0a6c14d050d028612980a1047e06cc06b8577053a11441608f7084a7028411f8233001a06cc06b80b7170e1e443ea825315ee112c74740a19db608cc0d980a100c6098c15c844b1bf9098e19882628587007406940a1846600340d98af70586090405042c3812a439214ec671212d0286050828980c20ae2050c0a1050f112c723426383be3cfc23b87471e7a029477742338086340c0d9823301ae010c6a2814d04963442119c0431a0606cc06b80430466005c11f8b870f221f541298af71a81094e2288ad3159108ce0218cca836706040d9856b007a035c02182531a52457c01084c70df60aec0318e6b1b4242f20c6cdef0af6063210ec4c705750836263801d0df506ce02181b303ce0c3c6d08aaf00c2340c00e907d01ae1af41ed8eda83cf02540d9c1b303ce018c83041e783ba06cc0bfd07d01ae003476d823f089e05fc1ed86e718fe1af20d9c0d703ce20ac0d983911bf9079e0d983911ccd06ce0ee800d01ae018400e80f10d7a1c5439c81e710562f1c5aa81b3053a2b3c7a1815b08ee3cf2101cf4f1e8e11dc7a541b3801a3b5437d83b9098e06cc87441e783ba0034030809f1e21077606b80431a06010c0ee80431a4d07764158cca81af035c81f4143803a07fa06bc0b91b423a1c03080d7028600840068043041a471c0e3c23f1e69035e06b908e833b15fc10140d7812a02e681f90d900c6010c69c81c7050e15ac05c80d7234102e602180b921b2018c69c800d038e0084003870f033e31cc0ce41c78172423a0ceced904c63cda05cc143001a02e40318f35013e0cd20a3c1d10605050e0218d388173010c68780b908961f8205cc44b0172391206bca33233d02e600680b8813f08fc04f40b981e21c5439c8b55047e3bb204ec2d9013a021c059c03721f1027688b808785b2010c0598043010e460c04e85371e5502ce0c09018810f010c8458043206a021c021809d10563caa04ec0432285021e02181812281010e16c81810086021c0598063013a452c05c8317033a3d5a05cc4c700c6098410e409d813a408a059c043203a027403090b71b42399a04ecf11002e0672043c043007a4072021c18120fa06041938035038e010c16180631102077481140438586018c44080b9008601e4144831d05422b5c6bf4043846617c405980b9028e050c04e80870116035c0f3832300862ea20a1c14305e239b20a1c063098e0aa40a18b790e2a1c9c0cd81bd18e6074c78942f19e323eb48ad801705e10bce263814285133eb46e282891cd90b0e4408329098e025405c82f71efa390417982c28653025485f41c78652407405c80631cce454c78881c71f4d0ca604a90b6864f06048a54325970e1f52144c013004a034a0c6c28907b50146258854500a1062e0c6818b13ad05de0cd81768647010c07f81968643016c18e42e5a53e1ce446741c7802e0b920bbc7150e7205dc0e38238863f08fc78a431d83a21ad412b926c86373d6c01e8f6c860b002c74f4253801a094a02ac0551986003475e4055802e0152128c30504a2003400b8c90862f1f2c7ab80171d4d0bde17b8ff683db07b452142a385ea335a03cc54100f20a8c6b6400f862e006c0078ce8862f40240068d18861f2ab41874315862a) (ReplayFast.packedGroup 6 0x45ac09391771e3e005c22881631f6501be05c80710afa01bc70f815900ae05420accd5b00b605440628e7500a637da037c0b9205215f401a853500e202e40ac857d00ae05b402f806f003644d20b6c037226d056605c807102da15f401a924102e6056402f806f8afa00d4920806f22e209947d8417382b2017c01b913b227a09041328fa082db07bc05c807105d207c402f81270f9d05a62a4855682b3006c0098dbc82af066c0c9414987a20aca05cc071036a00d40488087029202e40ab8e211952018c6f68e0523be22047154157812200d444080a11cfd05260388091029209dc128805f010e00d44408cf302b23b1c7af800b0486055a0acd0531ec6477c765415788a2058a0a4c27700be0244043817d0086463c15c8d2e817302e473e407180e202548534071829201c404a8ff880e301c404a81d080e300d403b807104a2025470d8ce71ff6018401a8881200a3d4c8ef8eba829302540ab8149216200dc86141499c8605248608159002e3ba20acc03504ba018413b90c9048209947bf41498afa015c6d290c30026052202bc0350b3e0f4c02b83ac829300d41c98149219609dc8648241170e1e447bf92371dd1055e0ab8181216d055e0388577006a490405090d082a339c401b8e628297024404e414990f213948604139802e003466840f58ad2412a079c3a10ad2473407990ac81b70aa410c87d1042903668cd856922d1011e2258046809705f40214047808e067402540bd819e48b48a04097802e0034664407983a61642025c047006a012c03c90ff11020c8203cc04b006a011c35687eb04ee095c0cd8079204e01bc5c9801b001a0c3203cc04b006a011c44092428097011c0259101006a0b32025c0470fd6066c356825700f2012c07a8ff8809709dc01a88810d5a095c025902d1eb23b04345880080f300d4023888100f2097c3f5819b0d5a095c01a888104ee082c04b9283016a08d4398870f01b205e406a833480f3011c0a5804b8fd6066c3568257006a220413b8135041600dc04b8ba1017a02d418882b507de036406a804b0272056403c81b901b62e4a09cc445029204e425f84410f161e448fa873b06e608d45558168829700d4023888101b21ab41058abb026a1fac01b8097146a2e8405e80b506220fbc06a804b029605640df414b888a052409c84bf08821e2c8fa8373206904f60e08fa305a63a9a09dc063025b2ff4067411b803648b45fe8fbc821f15a4892410d8ad243ba072c00d0655025e1058156811f00d49204047879a112c023808f026a1fac0cd8097214a3bfc87f910b1f2a005c0318bfd0ad21c54067813d2239025e3f5819b0d5a095c023808f026a025c07281b91dd9039644287310e1e31cc79a4097a2e6438479d918b223e3f3400b823f00c600b414c408f808e409c7629045201e3ff47ae820b0d5a04d4154802d04ae40cc11c82b100c61ce4005801113c647346788d8f039e472408d89c6808f112c1e68135006e011c04780e521e600dc858913300c644fc26380971e1608fc5f08237029a073c39c8dbd239a0aac1ab91d481cb00dc07290b3213e42fc01b8ee71efa11ec94387910d5a1cec12b822681cb00dc35687eb0336039487a90fb1f1e0a1477c40e584ae0394031810d0456232c23d8316821b3c640b68fac81cb452416b8f0c811f011c09a8037203240240e8901720461ab412b88cb08f60b82023c0470d5a1fac12b819b01ca023c85080f583723ba2047c13501ca011c047910100c61fac0cd86ad04ae03d444282a9098e232c39a89e3016e1fbc0e9823f0482194c305830881eb06e4793408fa2d2023c87e40e5808e04d407287eb03361ab412b810d01ea42ba086c6ad04ae1fac0cd8303098e043423d802d05124a1c0a587890f1605443b391f507de09ac1b1410d8fd6066c3568257060103d60dc8ef681cb011c09a80e481e7033c89440e58d5a095c07280f5221a018c2638f9708f61a9c079828881eb1fac0cd8f9f222a3c2423d8063002e04b42b4828b225e44c40678a33225503963f5819b0d5a095c07282a901ea018c263822b13c605c405b40f58d5a095c44287330ece495439c91eb01ea082475540f58d5a095c23d802d021e20e40a5844502a205641f7827481e7052c10840e583723d0a05bc035046e47b439c8445239a02da047c2a9006a3c6c7d78017225a08fc8b2814d046e371c39c83df0dca0d3422280f301ea34ac09d91aa808f04d43568257055a011c8058ff9204a131c0f04047826a1ab412b82ad0d5a095c1058fff006a05f480888850e7247ac023808f07be0d34222813f10723d6a047c8850e7205cc047847b17fa232c0728ec2811f3d6c6bc8e9f002208aa023c08f008e0aa444287330e721cd492a91cd03ae11ec016810f119604340a58ec30226077405a41d79eb63d8403184c7120a4752023c047201a361c18e83bf2025011e0b982a9110a278c4eb87390e6a075c10791cd23d61fbc26383a10ca64a5402342ada02a40f4803903100c63b3c7b3847b005a039415643358026005c6b44333a25a3ad2197d0a501ae433a195c02323f10ca62b48db0864f15a48af43238ad242f2128c251201d0c862b4911c863b40547fa8f55201a11ec93c40d3a14e034c6dd430f80260c82155d0b1226644fc7d082ab1a49051e35991bf028d053602d814c860b)) (q (ReplayFast.packedGroup 6 0x15a40478d4a81cb003c003806d05660ec40e9805f005215248e18765047e3c5435480fc80db0acc1d880e500da04bc0ba8d15217636bc02c81aa80db01b405590ea81cb1354322858300da02ac2b490ef154e05c2055c2b307ae045c26a81e30c560adc33f89ba80db0acc1d8817501563452018ce4b1d2a000c74d400781e203940078007006205ac03682411d26000c746406d9d2a3a6c5b48002806306d4011857d09aa0acc0d783cf07a6042c747824100da2bec018829f0cbe15a42ec8d6481e3039402f800f000e008c8fc871501e205ac08c824104f205ec0e991ac8233017c8fc8739023246dc15488dd1e89046602f91f90e2a074c550925923860aa40b240f180be008c8fc871509aa0acc2b481af07620f4c2ae80f1048205ec0e980671bcd03c615983d309aa06bc0338de881cb039474780531c8d0396007800701ca05ac07881190327014c86c4119a1ba469404381191bb103c6007800701ca05ac078819300a6438a0c9c0f1001e001c0728193010e43a405c8eee8327003c0118241031e03940298db3017235a20c7c059050103c6007800701ca05ac0c790eb010e379402c80f10131063e00381191bbe021c8724119804601640ed80f12386026494140e58afa135415981af079e0f4c0ba80e51c9639246aa810b04820464018829f0cbe15a42ec8e4c81cb13540d782b307a60ec408b83ef004602ac12080e51b5a055e02c82331506055c8e340e589aa06bc15983b107a61bd40338328815736bc37a90ea800f001c072816b015632dc65a8221197502ae02f802910761c5439c80ab0482476c0bd82a903a63522055cd4d0156351a072c007036a135415981af07a6039465b810b191e090402d87ce81cb017c01484d5035e0acc1e9856901ca090457d91c303a6327a072c4d5035e019c6a54007831e05ac0038cab196e32d40438c8f078a0462003c18f0052001c6878d3d0b02021c0c98c9a800f001c0f780871982345468980b91a2d001e01480e5000e1adc8fc870f23b22d8c0cc40e580b2328464b824101c9066604c8d1483270164175418f89aa0acc0d783d302ea34546558d13192e090401480590389061e1f8837505dd05ae18c816b0ba216bc71e417f95ee42da012c02921aa43740128d1482ef06ac53f80a882e711340b04171a1e221e4877415980be086a077c27d009d039610288b906c22992021c0e5254100961f882bc803b45743648326803320ec903400f8086003c00e9031201602547fc82a91c3e017c7608025003205648129027098e078405b825701de066409f81f5048d009680590311ff2039c0128f5882b3006404f82fc803b010c007801d202a38748078091013a403467484c700aa0aea00ec14b008605640488251012a007470d81eb1c410076128801d00c2131c17987270e72076467382030575007667781e7003a3fea0acc043001e41320a6c1230089012e154829b1109010e02191010086003c0258e7b1ce2025472181711ce237dc154823f225a05640a68e75097e288c6ad41719cde131c6fb8159855208fc896814d23da39d46ad8445089e0562093c1430131012e0b980430096025409391612186036c78e412782e6010c025809502ee05fc78d8187049605cc02f804300363c2c79284c7055200d405b8171024e06f42ea87270e4a47ac13381ca830f0a840128ea882ff010c04a81731dd205de862805f05521f1a0b9c043001e02548668f2700be086c0128fba803b0074073c05f028d02e611f8017064a0322025c04b0086027c89b803722d500ee10288b9077a284401d8a6481570aa40e99258813f15e402b4053840a22e453281cf00a5021e2c080568097012c021800f22f60c3c6e54053853e01b2025c043012a369402c8ee9043600947bf40438086014c007804b0122398472a809d195a0034031809f1cad014e02191170086012c029809100be02ac006801d010d02ae02980430096024404e805f1a3a015404fc0e70ef5021e3bd910c80a7010c00791268097012c02180951c7d012e04880530086012c048809d012a3424851800d0439012e021800f012a42ba021c0430096024473f40438086003c048809f0552017c043800d003a03c41724087809602440438d2e813f021c02f804b1a6e003404f8f32813315ec10283bd1422095c0bb407183ea05fa029c095065d010e048817d012a010c868400f801e014c808400f801e014c880406f95ee013a007c00f08ee014c03780710156446487b8acf013102ae02980b300df2bdc007c0531cb2014c88b806f072602740298071017202ac0738393013a003c0ff80cf04e64482055c0b900de0e4c04e807100a6039c0f480ab001a050c0a8c0cf224102ae1c9809d03d2018c6908d2303a602ac66140b980de014c03880b9072602740078d1f003a152489187910eca061c87c40b980de014c03880b90ac605441ef834d088a44940318173001a0074561847d1f2d05ce1c9816d813a347a0a8c393013a063c68f82c31b7502e689080a522490266048910a80df014c048910c80a709dc02980b9205a00d48138f591d82114412182c1060d013e34a85770bb2013c2af8c2f019602ec38080991359014e13b806f017205440388e771ce200d41208e6f00c6383c6fb845100a60b0473a833b1cf1056673185630391054605c807104ee) (q (ReplayFast.packedGroup 6 0x39b2038c063196232bc9588ca480db016c036807b0e8215a4038809514663932038c0951c9e3924263807080f70254720407186ea227c11d876106b62ac2036ccb1197632ac04c91eb04fe329a02dc05b19663a1c0318e6700cb008c1ba808d03560d6c1ca405b8c62391a01cc04b003a00040078af700b6008c01c8e87004a3a4a02dccb11976131c2b48cb900d215ec65580630152329a025c039003a0004007804b1cfe0d3c02d80650ae625b448e40658ad23a4c032803507a9019674b912d1c05016e03284d505660ec46598e8d0ad2399c74886a90c921d7c33187a500f1012e00e8e7f0002159400e800f069e0f5448e4039803a025472340078bae001a018c0951b4d0076007800100620074025803900520a848d1404b801e0004018801d00720fc402f80290bb6152441d875b02ba1d941d884bf00922bdc025805b1a76319c631914d06ea0ecc0b0811d00f5016e1c980bc809700a40c64039807200a41f8815d098e05647a140398052017c1f8875b0762057425f804902b200e2024c95d072e0a7c063403980be00a457b83f10eb615240d8815d09821f043c885db009200e41c9813c807311ec0588839007201ea024c6a50d420754619401d8062003c0008049003a00a402f854910761c5402d87390096468a02dc47700b501962b085d70491016e02d918515423ca202dc5d70f821354159857d076201948ce401d80be20ec39c802900da00740259192803b01b402f883b0e721c9c38a80290bb6016c2b085730d92012c2b4801d25623d3a02dc03b006a051c02d406d88ee017c41d87270e2a00a42a4876500da00ec8a28d3102c2113c796406d8bae00d4124406583a601e44ee92588093003c01880490001016e8cc83d50ad246e2024c05f10761ce41a78049037628cc0f7856901b20aa446e8f3080931c54393803b0e722bdc8c6856507aa15a48dc82a911ba3cf201dc1d30fb100c60078001006200ec02490d9005201841f89203098e43a2024c5db0086343c57b90b5030e024a021c02900c21acc8fa86bd07e20a540d8817e807700ec00740318062025486840318002003c04a857905f617540814015a16e01a487340078afa040a000c00f0002001c00a8e7f1d1e018c0218cb2804b018c35b91e9098e4a1c1ad815c802b001c00a82931c8d005604a8e4a800f001c0078001002a009401483f1006215243bf928500be45440d8919e804b003c0008007002a017c41d87390e2a2d8c01485490eca451c8c38d330282058200ac029002a00c40308025007700a40ff8098804b009485d401580b601240be803b002a0a4c686405b812a4352024c293219d00ee14990b2800f001c02f800f0052000441d8739007609048ed91c30552074c2b4828f23260d3c024856306760bc2024c04f232d00ee003800f0052017c41d8001231e0fc40ae803b233e131c8d8403b869e15a4067803500760cec8d7403b809e46d2003c007001e00a4018800121a20a4c003403183fe4a82003c031001e000401d80070052012403083f10286026486e82c521e1012686a82af1e5d00ee01d80490ac60cec086403b869e18c42b4804f21dd00c60078001006200ec02d802921ba43548788daf07e2131c16d405b824e023c6e9403b805234cc69e8d4d00c20fc41624031800e00c40f48631021900c60148031232a43ac6f283f100e218aa018c03100b21bd441d83bf01324352018cdd3024e36ba003cd3300c2020a000c007001e00ec032800102fa00c47338e87089a005465d82a923b61cec5874031996e39a40118b691d1606d401882230ae62aa408f400180ca0acc1d8857d00b6090403680011962008c1ba82230eca230a000c241089a155c000822280db1354657802315f635640728c8880b70acc1d884d5196e39a40d5805b1ac615a40728e9880cb05f404a8e451956392c00a8e4080a705d432b80aa8077001c007806d0076014c02f883b0e72476c1549155048a468a029c03b00da003c029817d032601f4226801517f2345c5728b0f04821c5c39d872302f2476c5558217057e0a9c13d81f680a7001c01d806500a642d2032c00f000e01b401d809b019a0194120839300a62fe485f8beb01e242e41ec8a23097e04c406884651dce47b49028a57020e07f415f82a70cce0f1c0d181a1029d03c600380b91dcd03360298d0a8137033404d817d032600561ba824102e6113400a8231036e1d943b0846d0e761e9c8ed821f1555026e01480f11a1e026c64d40f180fa325c02c8244819b014c85b409b80b21604175403b8076017c036800f000e20ec39c9151006e46a4154823711ba033201dc09b0076437204dc007006e025485d408f80b220ec04c408390760662036c007001e135415983b100da020c047812f01ca017c12080292386074c2b48145178a4562047c2410afa00a457d8035248215a46e181691bb5020e26a808f010604bc05590db2172344c072823121d9020e15983b1022e0fbc2be8175048200a404d80f1035601646d480831af503c601481571b45026e6858d0f192e4aa42ab408f89aa15f42c1808f0156039404d8567064503962be8aa72481023e2c1824109aa15f4014817504de19240c78da31b52325c1188db080db0acc1d88007001e01b402f80e5011e04bc8ab81ab1a8d023e02f808f0aba06ac6e0408f8afa) (ReplayFast.packedGroup 6 0x1c00980150037000481f4015801e0fc4030802900020b148264013801e001c00083f107260d3c2b486310026006403780151b2a030467c40198ac6220407a4015801e00041a7806f209d004e01480610d6647d41988d85200a008c5208880800f003c0148001000e004c81e809501ce3fea009c0010026017c02c80951b09004e000800f00520254009904501ce3ff2009c00f000220ec04a87d30af2004c2b480c5005220ec39c872701ce365c82b90511d9e01a403f905503ea277c53a4013801e00042bc8ebb200e15a4802806902d6400c0649000800f003c000834f15ee001c2b4903b0bb203ba003c0130002003c02f8059000e3612009c001001e00a435986d1012a004c6788ffd1b1e0acc0a483b1049e25ea009c00f00022bdc00981490ad2019c766401390761ce457b80290d6e47a400989c314ea4a94564825708d6229c7b24013829215a403390528003004c07080008027000400b8f010002005c79a80150002005c00780131e86407c07540138026000400b8f2a802b003c0008015003615dc00c40158002005c00780150ac60cec0264015801e0d3c0098001002e01bc0264013800222ec04f8001002a007404a81ef00260cd46ee8de30af208840348dde803b0004007801d0037006c2b49152803b0004007809f00260d0a00ac00f0afa005400cc5d90205005600080170036003c00a85691e2d0056159801700260f4c0184001802a000401b8e86800300540008e66802b005488b8015000202ca00ac019002a00040078095003a009404a802910761c5439c8b5916c608fc01b8f2907e2467c86c875b02ba0a841d884bf0092468a00ec095006620ec014803907e2086c00e8ee70eb6057415083b1097e012478c403984363c32019c05f00c242ca00ec7390e2a2d645b1831e8033006404a8015001e00e402f8033053a007201cc83b0e2a1ce45aa823f02b628cc0264019801e000404a920110761c5439c8b6300ea15a400c4033806e3bb2018c5691ae9008e1f8822e802b0054000800f012a00a405990f72232429402f806a802b003c0008015012a008c018805f00c2433a018c031005220ec35e877f0b7a00cc1dc919c8067453406790b480634504867811b2309008e011802580be0184868402380521af410d877f004600941f881b10b790096868806b1e59008e014883b0e721c545b1914307e2480c2638023019e453a011d0bb008642fa00ac00f002a007604a92670e2a1ce40e38b54802b15e4000800f012a15a400e805f002a0a7477740159dce42e400a90bd0172010492090be803b00a410d883b0e2a1ce45b1803700333c5478b81df07a9005600a90ba800f001c029400180023964000801903de003c04a827d0052043c88690a7222e17640129126803300040078019012a049441d910d02a2429a00cc001001e027c04a802901a5000e34a800301ba15142a6838900a202ec136826880030064000800f069e025400e8563123a391c19d8e9301b637f200ec0951d1a391c09d8e14803300040078019012a00742b185692342436419d91a301b63cd200ec095233a436409d8fc880330184014821b00c200a435e83f10ad21dfc1d084c705063d0a000c0191cfe000404a800f03de027c2bc80410216007405381a9034e03fc0118e471abe0c3c749402395ee135408b888100662da40948ba08033003c0118031012a027c8678f2900be0062018c029012a027c01c83df10c611140188c4704363aaa01cc0390063017c8684023801e008c0f78031005220ec38a873916c602542b482f721ae28cc86a4023801e008c000403180be016401840398052086c41d87150e4e3cb401d8eea8047025400e819b0046017c02c8daa804700a410d883b026e4a4200ec197032a080490e8111052248fc0b7400391021974065848d0a3e0a32000c001062a000402a800305ea0002001c01d0ac6000c000800d001e008c2b488811a8500760018001001e0074011c00d002e025c66982c9197900760008393001e0d3c318806f001a005c6668cc1014a04e2001c001000607bc09540038002003c00e8023025600040068017001e15e400180690ad204e2001c0fd199a33040018cd2804700341a78af70046013c0564023801a004c159806707a6028a00ec00d002632740438d2e8003000472c801d001e008c1f880610052000468f8375011a445a00ec01d000243e2011c001221a0074000800f21f2347c04a91170af2429c02f81771f2d00760078001003a008c01c8a33064228cc57b85cf07e201841634039801e008c030801d0aca000457b8039052e016c77f9119214a447c096830480b7016c0148f7b004a3e7a01ccaf7012a0c841f880610ad20192011c01d0aca000401c83d52219007600091170046003c00e800100b63e5a032d131098e03ca02dc3f100c211ec3539126809711ec35340238046158c19d8039801e000408740238002003c00e8393069e013c087401d8002003c00e802302d64432011c56306760524126401d800244840009117003a000404a910d0002003c2bc8f97005200e4853805f03a6008c44391c30bc6069201cc029215644bc02f81d30046496432580a88047017c44380a90f8212fc5398078803b00040078569221a019c892400180960074000800f0072016c03680711d0e008c0318065004a)))) (q (q (ReplayFast.packedGroup 6 0x2688b8007211e15b4000823f006a09c41864001802200240008055001e3e8c0c08fae801f0154008800f030200a2007c00905c201540088001006a3e847d2809d0142001c0078cdd1d4e3dc40cf8021007a3eb426381fd0df63eac03185d524423df2008c0091f1e00dc7ca400980223e140048013005a00440be805b006a008c00188810ada00ca011c001007a074c0118fc7225a3aaa011c03d00c6008c75b8017047e06148e140238002008c2b6802680130044016817d00b600240008fc11f963e1c7b08eb100c600f411f8fdb098e0aa405b4013805a0024173802d002205f402d8001002600c42b5802c80633e2c7ee83331ec9004e0be8013007a0c6c0528f64805b001c7b84011802200b404a8052805b00440168001012a15b47b6402d8022002401a803105ba25cc10388b5039e0b3c14f813302a602d4176840d045207cc04080d5069a1114042802d1eaa3d9c071803a805b0d3c04a802d0072005c06f817b23861c5446f91eb027e3e7a01cc095008100c604a8011000600e401880418ada3a8201cc56d1ed500c600b80950af60b8c2b682131c71004600880491eb100460008fbf1f2e00c405080010062027404a8f71007a368400d8011008d00c600080951ee200f40048faf1d523ec47da8fbb098e030c7db857b00d20eaa013c017001a3aa404e8cbc8013013c01c856f0002001c001800900d23dc4018804105fe009c030805f1f3e3a947c88f95002e1dea020ce111c160284707403180ae00260038f71007200c4004856d0002011c7058d7d004e0102023c001008e000c0008fbf1f663abc7ea8fc9002e06143bd4047809601640308d80806300e4001800700b6011c7b8806500623eca032c0011f7d011e0038001008e15b484540478072001c032856d1ef2381c4608f6f07e2011c36e40658ade01a4003805b0072000c00080571ee23efc02fc0a10755016e7b580431ef5015e003856f00d215b41a9403980aa001c7b8804f006600e47c880431b423dea019c001006a3d647ae809d1b420a1c0198f52807301540038f71009e00047d98da11f7e00c606b8001013a02845198fd11faa00e47c28eaf0062338202ac0070ada3dc2020cf931eaa3a9412c8f951f363e7c02e84c7148d000602080011ee10106048804080a715b47b74051951a024483c404f80a2001c837805300a2001c0a4908b009e07a4050908080a701440038fea80a307a401e830a809f15b400381e9009900be2b48881213100b6017802d156901362b490988097354402e8e10800304d400040138096013401e8012809b00f4024404b807a3ffa024cda10005011e7ba84511d410116814803d22f500c6005803080870c4c048910d062640440219117001a008401e80630df6131c8934043862602440b640339eb63a7c7b3803319a901062b68fb2807f10f404280be8077131c8f6402f805e337a01cc02100563382019c063001629f412d877f088a478400a403188a2096a014c0371f61009626389748047018c154818b0552018c0c18189253d007644082f88037048c2f88c450089006607d843d0299005626391d4802715b481440118a8e06ca007c25503d9001e02380008007389481f80070002000c0078011006e3f8a008c5771fca02447f380611d7219c47f784511fc202741218ce503f63d42007c0010006001c7f280911fce018475c8ff3098e003c7f18101128e1e4435e8253013a3392007c0911fce3fcc26380611d72003c7f7897503221e441f7803f19ca01cc549400f9fe602447f38061003a3394039820c8007001c8148091206a000c00a8af70122003c04e82a2801f01840078003002a11dc57b802706161af43bf801100260e7a00ac0f90122027400a8cd7001e000c2bd8069061500560308014802740741dc9046801f024481a80910006004c23b85d715ee15dc2af800f004e027400c82a303f24a7c14f8023097e006a011c02703f24a7c14f800124060fbc18585770bae1a5405783c0803703dc18540199fee40049178eba802703e40098002802b009c3bd904c8027024404e801300aa055410181210111004e048800f004e057c35e87270f22005400c813f0046004c00d40238c02402200cc027003215ac5199056803b159403b401b9fee113c75d4019a04641449178ece802b009c2b286bd0f221dfc00a84c72099005616f839e8007001c8148003002a042481a401580c2000c084809d1d8e41248088f5f19e611441314003800e40a400180372039000e00a806107260b640018ec720923d7c0b38cf2801315d40044015a06a02440039028802707e40e14011897e0412007c05f00c23fea004c56307be26240f2834d0116169427d82d10549001e0008c7680074134263903480030004808800300023892001c0030002407401b903e8007001c001800f000202547ff805f206a40fc7af904d07e2012a003c0010af20024034809f012a3ffc81f8d911d8e3d7c82484510022090c0b140038006003c000801880070004007834f0026001c0078001069e03d404f8af7000621e2004c00101ea003a003c007000233cc0058ec6800f006c0038009013e003c0008029206a01841f882c51ece11ec075904c8013003c0008007001200640078001069e004e03780f4801315dc02b4007800e000400980091b21004e0008cf2800f) (ReplayFast.packedGroup 4 0x640108003007a00446a2800f0002098400c8003044e1ce48f58017047e0cb40088021002a003c0048035012234bc050813f00ba006c2228a671939000e0108019001e0004130802b000633cc6d080911396044c0058fff206a11ac03186ea80333b1c0098f1f01d20054004800f000200ac0098f1f0042332c006817d035a00f47a1801d006a028426386fb188a0aec02e8dfd1ae2006401f88a502b604c44e7402185b2005200ec01502fa004c07682d91e3d005600a8009006e3c4200ac17d0026002401b8015022a052c89b4015801e00041308009006e06e480e4013800e15b4004801521160074062800108f6003c01a9095009a22041ea8edb2136425c0098ac8803b00548458009006e014200ac009006e2a3401a802f003a0004004847b001e00d4026909b1db6425426392870f161e1c8fa878f0192425c14b9061002a0aa40318904803b0024000847b001e09f4026909b1db6175407584c7212e38e4228824323da0a7c154897320c1004e11e80c88023003c11f82710001003e00780110086429a008c00720dd003e04a8009006a41bc8088313003a0be4048814b224e0a5c780910d001e131c0fe9122801f067c68f40098012403c0088009204e3b140c0800e8013445c008916b1e6a060400440118ada001c847400fa07e)) (q (ReplayFast.packedGroup 2 0x4202001c0030032003c0008261002600d481482270e621c3c0059177002245d455082cb052e4312008c0130006002c8bb800f0002098400c80092052089c39c91eb008a00540628a3322c60b548bc400b801e000413080190012004c0019029044e1cc43c7873923d6011400a80c9004a45d406291628007) (q (ReplayFast.packedGroup 1 0x3c84c80051a060034000801f098e1dec15d8063039a38e2008c00f0006001c1169098801f002c001800f0bfe001c7f580a10449002e0098003000e) (ReplayFast.packedGroup 0 0xb0006001c11280030012001c008909b1fd600d4005803720fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34602 : (runProg 6 (evenMask 217) (s34602,get4 s34602 0) p34602).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 18] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 53] [63] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h57 h67 h73 h77 h82 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u89 := (R u77 (R u73 (R u65 Z449 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s34602 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R Z7507 u82 82),(R u1 Z3 1)⟩,⟨(R u119 Z1181 119),Z5441,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2016,Z6476,Z2016,Z2016⟩,⟨(R u51 Z3004 51),(R Z7050 u74 74),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z289,Z4908,(R (R Z7599 u52 52) u116 116),Z289⟩,⟨(R u32 Z1424 32),Z5706,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2208,Z6682,Z2208,Z2208⟩,⟨Z3207,Z7147,Z3207,Z3207⟩⟩,⟨⟨Z522,Z4985,(R (R (R Z7699 u52 52) u89 89) u116 116),Z522⟩,⟨(R u96 Z1605 96),(R Z6035 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2401,(R Z6811 u105 105),Z2401,Z2401⟩,⟨Z3456,(R (R (R (R Z7242 u52 52) u74 74) u89 89) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z944,Z5189,Z7795,Z944⟩,⟨Z1848,(R Z6222 u74 74),Z1848,Z1848⟩,⟨(R u113 Z2726 113),(R Z6924 u75 75),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3675,(R Z7335 u75 75),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4756,(R Z7529 u82 82),(R u1 Z91 1)⟩,⟨(R u96 Z1232 96),Z5475,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2047 48),(R Z6528 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3041,(R Z7087 u82 82),Z3041,Z3041⟩⟩,⟨⟨Z315,Z4927,(R Z7634 u89 89),Z315⟩,⟨Z1471,Z5785,Z1471,Z1471⟩,⟨(R u48 Z2254 48),Z6728,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7175 u74 74) u75 75),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5009,(R (R (R Z7718 u52 52) u89 89) u116 116),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1651 96),(R Z6076 u105 105),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2433 112),(R Z6834 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3519,(R Z7260 u74 74),Z3519,Z3519⟩⟩,⟨⟨Z1001,Z5230,(R (R (R Z7821 u52 52) u105 105) u116 116),Z1001⟩,⟨(R (R Z1897 u33 33) u53 53),(R Z6284 u75 75),(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2783,(R Z6971 u89 89),Z2783,Z2783⟩,⟨Z3739,(R Z7353 u75 75),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z160,Z4802,(R (R Z7547 u82 82) u105 105),Z160⟩,⟨Z1316,Z5504,Z1316,Z1316⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6571,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R Z3103 u116 116),Z7108,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z354,Z4944,Z7652,Z354⟩,⟨(R u32 Z1522 32),Z5865,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2306,(R Z6752 u74 74),Z2306,Z2306⟩,⟨Z3331,(R (R Z7206 u74 74) u82 82),Z3331,Z3331⟩⟩,⟨⟨(R Z694 u13 13),Z5047,(R Z7741 u105 105),(R Z694 u13 13)⟩,⟨Z1752,(R Z6126 u89 89),Z1752,Z1752⟩,⟨(R u112 Z2475 112),(R (R Z6871 u52 52) u116 116),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3572,(R (R (R Z7281 u52 52) u74 74) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z1070,Z5298,Z1070,Z1070⟩,⟨Z1936,(R Z6396 u82 82),Z1936,Z1936⟩,⟨(R u119 (R Z2839 u115 115) 119),Z6998,(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z3817,(R Z7372 u75 75),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4843,(R (R Z7572 u52 52) u116 116),(R u1 Z207 1)⟩,⟨Z1374,Z5636,Z1374,Z1374⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R (R Z6632 u52 52) u105 105) u116 116),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3157,(R Z7127 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z471,Z4967,(R Z7672 u105 105),Z471⟩,⟨Z1572,Z5979,Z1572,Z1572⟩,⟨(R u48 Z2352 48),(R (R (R Z6773 u52 52) u75 75) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3412,(R Z7225 u74 74),Z3412,Z3412⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5093,(R Z7769 u105 105),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u51 Z1785 51),(R (R Z6180 u74 74) u82 82),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2553 113),Z6896,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3637,(R (R Z7315 u75 75) u82 82),Z3637,Z3637⟩⟩,⟨⟨Z1125,Z5408,Z1125,Z1125⟩,⟨Z1970,Z6444,Z1970,Z1970⟩,⟨Z2962,(R (R Z7025 u52 52) u116 116),Z2962,Z2962⟩,⟨Z3860,(R (R Z7490 u82 82) u89 89),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3886,(R (R Z7512 u82 82) u89 89),(R u1 Z36 1)⟩,⟨(R u119 Z1192 119),Z5454,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2021,Z6488,Z2021,Z2021⟩,⟨Z3009,(R Z7056 u75 75),Z3009,Z3009⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4912,(R Z7605 u105 105),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1431 32),Z5716,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2232,Z6708,Z2232,Z2232⟩,⟨Z3223,(R Z7153 u105 105),Z3223,Z3223⟩⟩,⟨⟨Z532,Z4992,(R Z7704 u89 89),Z532⟩,⟨(R u32 Z1636 32),(R Z6048 u82 82),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2405 48),(R Z6818 u89 89),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3464,(R (R Z7247 u74 74) u89 89),Z3464,Z3464⟩⟩,⟨⟨(R u51 Z954 51),Z5198,(R Z7801 u105 105),(R u51 Z954 51)⟩,⟨Z1859,(R Z6230 u74 74),Z1859,Z1859⟩,⟨Z2750,(R Z6949 u82 82),Z2750,Z2750⟩,⟨Z3699,(R Z7340 u75 75),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4763,(R (R (R Z7533 u52 52) u82 82) u116 116),(R u1 Z101 1)⟩,⟨(R u96 Z1241 96),Z5480,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2061 112),Z6538,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3049 u115 115),(R Z7092 u82 82),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z323,Z4931,(R Z7638 u89 89),Z323⟩,⟨Z1484,Z5814,Z1484,Z1484⟩,⟨(R u48 Z2261 48),(R Z6734 u82 82),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7179 u74 74) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z617 u74 74),Z5015,(R Z7725 u89 89),(R Z617 u74 74)⟩,⟨(R u96 Z1655 96),Z6084,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2437 112),Z6846,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3525,(R (R Z7265 u74 74) u105 105),Z3525,Z3525⟩⟩,⟨⟨Z1023,Z5241,(R Z7831 u105 105),Z1023⟩,⟨(R Z1918 u97 97),(R Z6356 u82 82),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u119 Z2815 119),(R Z6975 u105 105),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3756,(R Z7357 u75 75),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z185,Z4807,(R (R (R Z7554 u52 52) u82 82) u116 116),Z185⟩,⟨Z1333,Z5524,Z1333,Z1333⟩,⟨Z2141,Z6582,Z2141,Z2141⟩,⟨Z3109,Z7113,Z3109,Z3109⟩⟩,⟨⟨Z360,Z4948,Z7657,Z360⟩,⟨(R u32 Z1533 32),Z5872,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2318 u13 13),(R (R Z6757 u74 74) u105 105),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3339,(R (R Z7210 u74 74) u82 82),Z3339,Z3339⟩⟩,⟨⟨(R Z723 u74 74),Z5054,Z7747,(R Z723 u74 74)⟩,⟨(R (R Z1761 u66 66) u97 97),Z6138,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2479 112),Z6877,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3596,(R Z7286 u74 74),Z3596,Z3596⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5314,(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1950,Z6404,Z1950,Z1950⟩,⟨(R Z2864 u55 55),(R Z7002 u105 105),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z3829,(R (R (R (R Z7377 u52 52) u75 75) u105 105) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z251,Z4870,(R Z7579 u89 89),Z251⟩,⟨Z1380,Z5652,Z1380,Z1380⟩,⟨(R Z2188 u74 74),(R Z6642 u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3175,Z7134,Z3175,Z3175⟩⟩,⟨⟨Z475,Z4971,(R (R Z7677 u52 52) u116 116),Z475⟩,⟨(R u32 Z1576 32),Z5990,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2362 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3424,(R Z7229 u74 74),Z3424,Z3424⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5106,Z7775,(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z6188 u74 74),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z6905 u74 74),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3649,(R Z7320 u75 75),Z3649,Z3649⟩⟩,⟨⟨(R Z1142 u82 82),Z5422,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨Z1974,Z6454,Z1974,Z1974⟩,⟨(R (R Z2971 u50 50) u57 57),Z7034,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z3864,(R (R Z7494 u82 82) u105 105),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4736,(R (R (R (R Z7516 u52 52) u82 82) u89 89) u116 116),(R u1 Z40 1)⟩,⟨(R u32 Z1206 32),Z5463,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2030,(R Z6502 u89 89),Z2030,Z2030⟩,⟨(R u51 Z3019 51),(R Z7060 u75 75),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z302,Z4916,(R Z7613 u105 105),Z302⟩,⟨(R u96 Z1445 96),Z5727,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6714 u74 74),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R Z3235 u55 55),(R (R Z7161 u52 52) u116 116),(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z565,Z4996,(R Z7709 u89 89),Z565⟩,⟨(R u96 Z1643 96),(R Z6058 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2409 48),(R (R Z6823 u52 52) u116 116),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3491,(R (R (R Z7251 u52 52) u74 74) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z967,Z5211,(R (R Z7806 u52 52) u116 116),Z967⟩,⟨(R Z1870 u116 116),(R Z6244 u75 75),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R (R Z6953 u52 52) u82 82) u116 116),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3706,(R (R Z7344 u75 75) u89 89),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z141,Z4775,(R Z7538 u82 82),Z141⟩,⟨Z1255,Z5490,Z1255,Z1255⟩,⟨(R u112 Z2070 112),Z6550,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3068,(R Z7096 u89 89),Z3068,Z3068⟩⟩,⟨⟨Z336,Z4936,Z7643,Z336⟩,⟨(R u77 Z1502 77),Z5834,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2275 112),(R Z6741 u105 105),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,(R (R Z7183 u74 74) u75 75),Z3319,Z3319⟩⟩,⟨⟨(R u77 Z654 77),Z5030,(R Z7732 u89 89),(R u77 Z654 77)⟩,⟨Z1712,Z6096,Z1712,Z1712⟩,⟨(R u48 Z2461 48),Z6858,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3553,(R Z7270 u74 74),Z3553,Z3553⟩⟩,⟨⟨(R Z1040 u116 116),Z5256,(R (R Z7841 u52 52) u116 116),(R Z1040 u116 116)⟩,⟨Z1924,(R (R Z6374 u82 82) u105 105),Z1924,Z1924⟩,⟨(R u119 Z2827 119),Z6980,(R u119 Z2827 119),(R u119 Z2827 119)⟩,⟨Z3761,(R (R Z7363 u75 75) u105 105),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4812,(R Z7560 u82 82),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),Z5595,(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨Z2146,Z6599,Z2146,Z2146⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7118 u89 89),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z378,Z4952,(R (R Z7661 u52 52) u116 116),Z378⟩,⟨(R u96 Z1548 96),Z5946,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u77 Z2331 77),(R Z6762 u74 74),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3375,(R Z7215 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z743,Z5061,(R (R Z7756 u52 52) u116 116),Z743⟩,⟨Z1770,Z6152,Z1770,Z1770⟩,⟨(R u112 Z2483 112),(R Z6885 u75 75),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3616,(R (R Z7307 u75 75) u82 82),Z3616,Z3616⟩⟩,⟨⟨Z1101,Z5353,Z1101,Z1101⟩,⟨Z1956,Z6414,Z1956,Z1956⟩,⟨(R u119 Z2870 119),(R (R Z7010 u52 52) u116 116),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z3847,(R (R (R Z7385 u52 52) u75 75) u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z260,Z4888,(R Z7583 u89 89),Z260⟩,⟨(R (R Z1407 u75 75) u89 89),Z5679,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2193,(R Z6652 u105 105),Z2193,Z2193⟩,⟨Z3184,(R Z7138 u105 105),Z3184,Z3184⟩⟩,⟨⟨(R Z480 u9 9),Z4976,Z7686,(R Z480 u9 9)⟩,⟨(R u32 Z1580 32),(R Z6004 u105 105),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R (R Z6799 u82 82) u105 105),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3434,(R Z7233 u74 74),Z3434,Z3434⟩⟩,⟨⟨Z900,Z5132,(R Z7780 u105 105),Z900⟩,⟨Z1819,(R Z6198 u74 74),Z1819,Z1819⟩,⟨(R u113 Z2712 113),(R (R (R Z6911 u52 52) u74 74) u116 116),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3658,(R (R (R Z7326 u52 52) u75 75) u116 116),Z3658,Z3658⟩⟩,⟨⟨(R Z1146 u82 82),Z5433,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z1990,Z6460,Z1990,Z1990⟩,⟨Z2988,(R Z7041 u74 74),Z2988,Z2988⟩,⟨Z3870,(R Z7499 u82 82),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4746,(R Z7523 u82 82),(R u1 Z44 1)⟩,⟨(R u32 Z1218 32),Z5470,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2039 48),(R (R (R Z6512 u52 52) u89 89) u116 116),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3031,(R Z7082 u82 82),Z3031,Z3031⟩⟩,⟨⟨Z308,Z4923,(R (R Z7621 u52 52) u116 116),Z308⟩,⟨(R u96 Z1456 96),Z5749,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2247 48),(R Z6720 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u119 Z3252 119),Z7170,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z588,Z5001,(R (R Z7713 u89 89) u105 105),Z588⟩,⟨(R u96 Z1647 96),Z6066,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2429 112),(R Z6829 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3500,(R Z7256 u74 74),Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5221,Z7811,(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z6266 u75 75) u105 105),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2778,(R Z6960 u89 89),Z2778,Z2778⟩,⟨Z3722,(R (R Z7348 u75 75) u89 89),Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z153,Z4783,(R Z7543 u82 82),Z153⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5497,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6562,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3077 u52 52),(R (R Z7101 u52 52) u116 116),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4940,Z7647,(R (R Z349 u67 67) u69 69)⟩,⟨(R Z1514 u89 89),Z5859,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2285 112),Z6746,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3325,(R (R Z7202 u74 74) u82 82),Z3325,Z3325⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5042,Z7736,(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z6106 u75 75),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),(R (R (R Z6863 u52 52) u105 105) u116 116),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3560,(R (R Z7275 u74 74) u105 105),Z3560,Z3560⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5286,Z7848,(R (R Z1064 u17 17) u53 53)⟩,⟨Z1930,(R Z6384 u82 82),Z1930,Z1930⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R Z6985 u89 89) u105 105),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z3810,(R Z7368 u75 75),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4831,Z7568,(R u1 Z195 1)⟩,⟨Z1362,Z5624,Z1362,Z1362⟩,⟨Z2162,Z6618,Z2162,Z2162⟩,⟨Z3152,(R (R (R Z7122 u52 52) u89 89) u116 116),Z3152,Z3152⟩⟩,⟨⟨Z401,Z4959,(R (R (R Z7667 u52 52) u105 105) u116 116),Z401⟩,⟨(R u96 Z1558 96),Z5958,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2348,(R Z6767 u75 75),Z2348,Z2348⟩,⟨Z3394,(R (R Z7220 u74 74) u105 105),Z3394,Z3394⟩⟩,⟨⟨(R Z775 u75 75),Z5068,Z7761,(R Z775 u75 75)⟩,⟨(R u51 Z1775 51),Z6164,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u113 Z2507 113),Z6891,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3620,(R (R Z7311 u75 75) u82 82),Z3620,Z3620⟩⟩,⟨⟨Z1113,Z5375,Z1113,Z1113⟩,⟨Z1960,(R (R Z6426 u52 52) u116 116),Z1960,Z1960⟩,⟨(R u113 Z2930 113),(R Z7019 u105 105),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3854,(R Z7390 u75 75),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z265,Z4904,Z7588,Z265⟩,⟨(R u32 Z1414 32),Z5696,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2203,(R (R Z6666 u52 52) u116 116),Z2203,Z2203⟩,⟨Z3193,Z7143,Z3193,Z3193⟩⟩,⟨⟨Z518,Z4980,(R (R (R Z7691 u52 52) u89 89) u116 116),Z518⟩,⟨(R u96 Z1600 96),Z6026,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2386 112),(R Z6804 u82 82),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3451,(R (R Z7238 u74 74) u89 89),Z3451,Z3451⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5166,(R (R Z7785 u52 52) u116 116),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1843 u52 52),(R (R (R Z6209 u52 52) u74 74) u116 116),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u119 (R u113 Z2719 113) 119),(R (R Z6918 u75 75) u82 82),(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3665,(R Z7331 u75 75),Z3665,Z3665⟩⟩,⟨⟨Z1160,Z5437,Z1160,Z1160⟩,⟨(R u119 Z2009 119),(R (R Z6469 u52 52) u116 116),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z2995,(R Z7045 u74 74),Z2995,Z2995⟩,⟨Z3874,(R Z7503 u82 82),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R Z7509 u82 82),(R u1 Z4 1)⟩,⟨Z1186,Z5442,Z1186,Z1186⟩,⟨(R u119 Z2017 119),Z6482,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨Z3005,(R Z7051 u74 74),Z3005,Z3005⟩⟩,⟨⟨Z293,Z4909,Z7600,Z293⟩,⟨(R u32 Z1425 32),Z5707,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2209,Z6684,Z2209,Z2209⟩,⟨Z3208,Z7149,Z3208,Z3208⟩⟩,⟨⟨Z529,Z4986,(R Z7700 u89 89),Z529⟩,⟨(R u96 Z1606 96),(R Z6036 u74 74),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2402 48),(R (R Z6812 u52 52) u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3458,(R (R Z7243 u74 74) u89 89),Z3458,Z3458⟩⟩,⟨⟨(R u51 Z945 51),Z5192,(R (R (R Z7797 u52 52) u105 105) u116 116),(R u51 Z945 51)⟩,⟨Z1851,(R Z6224 u74 74),Z1851,Z1851⟩,⟨Z2734,(R (R (R Z6926 u52 52) u75 75) u116 116),Z2734,Z2734⟩,⟨Z3677,(R (R Z7336 u75 75) u105 105),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4760,(R Z7530 u82 82),(R u1 Z92 1)⟩,⟨(R u96 Z1235 96),Z5476,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2048 48),(R Z6530 u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3044,(R (R Z7088 u82 82) u105 105),Z3044,Z3044⟩⟩,⟨⟨Z316,Z4928,(R Z7635 u89 89),Z316⟩,⟨Z1473,Z5788,Z1473,Z1473⟩,⟨(R u48 Z2255 48),Z6729,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7176 u74 74) u75 75),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5010,(R (R (R Z7720 u52 52) u89 89) u116 116),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1652 96),(R (R Z6078 u52 52) u116 116),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2434 112),(R Z6836 u89 89),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3521,(R Z7262 u74 74),Z3521,Z3521⟩⟩,⟨⟨Z1003,Z5235,(R (R (R Z7822 u52 52) u105 105) u116 116),Z1003⟩,⟨Z1899,(R Z6288 u75 75),Z1899,Z1899⟩,⟨Z2784,Z6972,Z2784,Z2784⟩,⟨Z3741,(R Z7354 u75 75),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z162,Z4803,(R (R Z7549 u82 82) u105 105),Z162⟩,⟨Z1317,Z5505,Z1317,Z1317⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6574 u105 105),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R Z3104 u116 116),Z7109,(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z356,Z4945,(R Z7653 u105 105),Z356⟩,⟨(R u32 Z1530 32),Z5868,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2307,(R (R Z6753 u74 74) u89 89),Z2307,Z2307⟩,⟨Z3333,(R (R Z7207 u74 74) u82 82),Z3333,Z3333⟩⟩,⟨⟨(R Z695 u13 13),Z5050,(R (R Z7742 u52 52) u116 116),(R Z695 u13 13)⟩,⟨Z1755,Z6130,Z1755,Z1755⟩,⟨(R u112 Z2476 112),(R (R Z6872 u52 52) u116 116),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3579,(R (R (R Z7282 u52 52) u74 74) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z1077,Z5301,Z1077,Z1077⟩,⟨Z1943,(R Z6398 u82 82),Z1943,Z1943⟩,⟨Z2840,Z6999,Z2840,Z2840⟩,⟨Z3823,(R Z7374 u75 75),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4848,Z7573,(R u1 Z213 1)⟩,⟨Z1375,Z5638,Z1375,Z1375⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6633 u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3158,Z7128,Z3158,Z3158⟩⟩,⟨⟨Z472,Z4968,(R (R Z7673 u52 52) u116 116),Z472⟩,⟨(R u32 Z1573 32),Z5982,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2359 48),(R Z6777 u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3417,(R Z7226 u74 74),Z3417,Z3417⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5094,(R (R Z7770 u52 52) u116 116),(R u48 (R u32 Z797 32) 48)⟩,⟨(R Z1787 u33 33),(R Z6181 u74 74),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2554 113),Z6898,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3639,(R (R Z7317 u75 75) u82 82),Z3639,Z3639⟩⟩,⟨⟨Z1129,Z5414,Z1129,Z1129⟩,⟨Z1971,Z6446,Z1971,Z1971⟩,⟨Z2965,(R (R Z7026 u52 52) u116 116),Z2965,Z2965⟩,⟨Z3861,(R Z7491 u82 82),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4733,(R (R Z7513 u82 82) u89 89),(R u1 Z37 1)⟩,⟨(R u119 Z1193 119),Z5455,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u119 Z2022 119),Z6492,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u51 Z3016 51),(R (R Z7057 u75 75) u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4913,(R (R Z7606 u52 52) u116 116),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1432 32),Z5720,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2236 u105 105),Z6710,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R Z3232 u55 55),(R Z7155 u105 105),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R Z534 u9 9),Z4993,(R (R Z7705 u89 89) u105 105),(R Z534 u9 9)⟩,⟨(R u32 Z1638 32),Z6050,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2406 48),Z6819,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3465,(R Z7248 u74 74),Z3465,Z3465⟩⟩,⟨⟨(R u51 Z955 51),Z5202,(R Z7802 u105 105),(R u51 Z955 51)⟩,⟨(R Z1865 u116 116),(R Z6232 u74 74),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2754,(R Z6950 u82 82),Z2754,Z2754⟩,⟨Z3701,(R Z7341 u75 75),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4767,(R Z7534 u82 82),(R u1 Z102 1)⟩,⟨(R u96 Z1244 96),Z5482,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),(R Z6542 u105 105),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3050 u115 115),(R Z7093 u82 82),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z326,Z4932,(R Z7640 u89 89),Z326⟩,⟨(R Z1489 u13 13),Z5816,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2269 112),Z6736,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7180 u74 74) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u77 (R u73 Z645 73) 77),Z5016,(R Z7726 u89 89),(R u77 (R u73 Z645 73) 77)⟩,⟨(R u96 Z1656 96),Z6090,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2456 48),Z6848,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3533,(R (R (R Z7266 u52 52) u74 74) u116 116),Z3533,Z3533⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5249,(R (R Z7834 u52 52) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6362 u82 82),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u119 Z2821 119),(R (R Z6976 u52 52) u116 116),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z3758,(R Z7359 u75 75),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z186,Z4808,(R (R (R Z7555 u52 52) u82 82) u116 116),Z186⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),Z5553,(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨Z2142,Z6590,Z2142,Z2142⟩,⟨Z3115,Z7115,Z3115,Z3115⟩⟩,⟨⟨Z365,Z4949,Z7658,Z365⟩,⟨(R u32 Z1535 32),Z5879,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2319 u13 13),(R (R (R Z6758 u52 52) u74 74) u116 116),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3341,(R (R Z7212 u74 74) u82 82),Z3341,Z3341⟩⟩,⟨⟨Z724,Z5055,(R (R (R Z7748 u52 52) u105 105) u116 116),Z724⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6142 u105 105),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2480 112),Z6881,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3613,(R Z7290 u74 74),Z3613,Z3613⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5342,(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1953,(R Z6406 u89 89),Z1953,Z1953⟩,⟨(R (R Z2865 u52 52) u55 55),(R (R Z7003 u52 52) u116 116),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,⟨Z3830,(R (R Z7378 u75 75) u105 105),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z256,Z4877,(R Z7580 u89 89),Z256⟩,⟨Z1385,Z5671,Z1385,Z1385⟩,⟨Z2189,(R Z6646 u105 105),Z2189,Z2189⟩,⟨Z3176,Z7135,Z3176,Z3176⟩⟩,⟨⟨Z476,Z4972,Z7679,Z476⟩,⟨(R u32 Z1577 32),Z5994,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2363 48),(R Z6796 u82 82),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3427,(R Z7230 u74 74),Z3427,Z3427⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5107,(R (R (R Z7776 u52 52) u105 105) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z6190 u74 74) u89 89),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6906 u74 74) u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3651,(R (R Z7321 u75 75) u89 89),Z3651,Z3651⟩⟩,⟨⟨(R Z1143 u82 82),Z5423,(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨Z1975,Z6455,Z1975,Z1975⟩,⟨Z2978,(R (R Z7037 u74 74) u75 75),Z2978,Z2978⟩,⟨Z3866,(R (R (R Z7495 u52 52) u82 82) u116 116),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4740,(R (R Z7517 u82 82) u89 89),(R u1 Z41 1)⟩,⟨(R u32 Z1209 32),Z5467,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2032 48),(R (R Z6506 u89 89) u105 105),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3022 u57 57),(R (R Z7061 u75 75) u105 105),(R Z3022 u57 57),(R Z3022 u57 57)⟩⟩,⟨⟨Z303,Z4920,(R Z7617 u105 105),Z303⟩,⟨(R u96 Z1446 96),Z5730,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6715 u75 75),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R Z3236 u55 55),(R (R Z7162 u52 52) u116 116),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z567,Z4997,(R Z7710 u89 89),Z567⟩,⟨(R u96 Z1644 96),(R Z6060 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),Z6824,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3493,(R Z7252 u74 74),Z3493,Z3493⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5213,(R (R Z7807 u52 52) u116 116),(R (R Z984 u81 81) u115 115)⟩,⟨Z1871,(R Z6248 u75 75),Z1871,Z1871⟩,⟨Z2771,(R Z6956 u82 82),Z2771,Z2771⟩,⟨Z3708,(R (R Z7345 u75 75) u89 89),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z147,Z4776,(R (R Z7539 u82 82) u105 105),Z147⟩,⟨(R (R Z1275 u9 9) u17 17),Z5493,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2071 112),Z6551,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3073 u52 52),Z7097,(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z346,Z4937,Z7644,Z346⟩,⟨(R u77 Z1506 77),Z5849,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u112 Z2279 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3321,(R (R Z7185 u74 74) u75 75),Z3321,Z3321⟩⟩,⟨⟨(R u77 (R u73 Z656 73) 77),Z5031,Z7733,(R u77 (R u73 Z656 73) 77)⟩,⟨Z1723,Z6098,Z1723,Z1723⟩,⟨(R u48 Z2462 48),Z6860,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3555,(R Z7271 u74 74),Z3555,Z3555⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5262,(R (R Z7842 u52 52) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1925,(R (R (R Z6378 u52 52) u82 82) u116 116),Z1925,Z1925⟩,⟨(R u119 Z2828 119),Z6981,(R u119 Z2828 119),(R u119 Z2828 119)⟩,⟨Z3762,(R (R (R Z7364 u52 52) u75 75) u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4814,(R Z7564 u82 82),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),Z5601,(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨Z2156,(R Z6602 u105 105),Z2156,Z2156⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7119 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z379,Z4953,Z7662,Z379⟩,⟨(R u96 Z1549 96),Z5950,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2335,(R Z6763 u74 74),Z2335,Z2335⟩,⟨Z3384,(R (R Z7216 u74 74) u89 89),Z3384,Z3384⟩⟩,⟨⟨(R Z747 u13 13),Z5064,(R (R Z7757 u52 52) u116 116),(R Z747 u13 13)⟩,⟨(R u51 Z1771 51),Z6158,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2484 112),(R Z6887 u82 82),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3617,(R (R Z7308 u75 75) u82 82),Z3617,Z3617⟩⟩,⟨⟨Z1102,Z5355,Z1102,Z1102⟩,⟨Z1957,Z6418,Z1957,Z1957⟩,⟨(R Z2892 u116 116),Z7013,(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z3848,(R (R (R Z7386 u52 52) u75 75) u116 116),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z261,Z4889,(R Z7585 u89 89),Z261⟩,⟨(R (R Z1409 u75 75) u89 89),Z5690,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2199,(R (R Z6656 u52 52) u116 116),Z2199,Z2199⟩,⟨Z3189,(R (R Z7139 u52 52) u116 116),Z3189,Z3189⟩⟩,⟨⟨(R Z483 u9 9),Z4977,(R Z7688 u89 89),(R Z483 u9 9)⟩,⟨(R u32 Z1581 32),(R (R Z6006 u52 52) u116 116),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2377 112),(R (R (R Z6800 u52 52) u82 82) u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3436,(R Z7235 u74 74),Z3436,Z3436⟩⟩,⟨⟨(R Z904 u17 17),Z5137,(R Z7781 u105 105),(R Z904 u17 17)⟩,⟨Z1820,(R Z6202 u74 74),Z1820,Z1820⟩,⟨(R u113 Z2713 113),(R Z6912 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3660,(R Z7327 u75 75),Z3660,Z3660⟩⟩,⟨⟨(R Z1147 u82 82),Z5434,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R Z1998 u55 55),Z6462,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨Z2989,(R (R Z7042 u74 74) u89 89),Z2989,Z2989⟩,⟨Z3871,(R Z7500 u82 82),Z3871,Z3871⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4750,(R (R Z7524 u82 82) u105 105),(R u1 Z45 1)⟩,⟨(R u32 Z1219 32),Z5472,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2041 48),(R Z6514 u89 89),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3032,(R Z7083 u82 82),Z3032,Z3032⟩⟩,⟨⟨Z309,Z4924,(R (R Z7622 u52 52) u116 116),Z309⟩,⟨(R u96 Z1457 96),Z5752,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2248 48),(R Z6724 u105 105),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3260,Z7171,Z3260,Z3260⟩⟩,⟨⟨Z590,Z5002,(R (R Z7715 u89 89) u105 105),Z590⟩,⟨(R u96 Z1648 96),Z6067,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2430 112),(R Z6830 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3510,(R Z7257 u74 74),Z3510,Z3510⟩⟩,⟨⟨Z989,Z5223,Z7817,Z989⟩,⟨(R Z1893 u33 33),(R (R Z6268 u75 75) u105 105),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2780,Z6963,Z2780,Z2780⟩,⟨Z3733,(R (R Z7350 u75 75) u89 89),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z154,Z4787,(R Z7544 u82 82),Z154⟩,⟨Z1307,Z5498,Z1307,Z1307⟩,⟨Z2084,Z6566,Z2084,Z2084⟩,⟨(R Z3078 u52 52),Z7104,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z351 u67 67),Z4941,Z7649,(R Z351 u67 67)⟩,⟨Z1519,Z5860,Z1519,Z1519⟩,⟨(R u112 Z2286 112),Z6747,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3326,(R (R Z7203 u74 74) u82 82),Z3326,Z3326⟩⟩,⟨⟨Z671,Z5044,Z7738,Z671⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6114 u82 82),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z6864 u105 105),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3561,(R (R Z7277 u74 74) u105 105),Z3561,Z3561⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5287,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1931,(R Z6390 u82 82),Z1931,Z1931⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R (R Z6986 u52 52) u89 89) u116 116),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z3813,(R Z7369 u75 75),Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4839,Z7569,(R u1 Z200 1)⟩,⟨Z1363,Z5625,Z1363,Z1363⟩,⟨Z2176,Z6622,Z2176,Z2176⟩,⟨Z3153,(R Z7123 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z403,Z4960,(R Z7668 u105 105),Z403⟩,⟨(R u96 Z1559 96),(R Z5962 u74 74),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2349 48),(R (R Z6768 u75 75) u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3395,(R (R (R Z7221 u52 52) u74 74) u116 116),Z3395,Z3395⟩⟩,⟨⟨Z777,Z5072,Z7762,Z777⟩,⟨(R u51 Z1782 51),Z6166,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u113 Z2508 113),Z6892,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3632,(R (R Z7312 u75 75) u82 82),Z3632,Z3632⟩⟩,⟨⟨Z1114,Z5376,Z1114,Z1114⟩,⟨Z1966,(R (R Z6427 u52 52) u116 116),Z1966,Z1966⟩,⟨Z2946,(R Z7020 u105 105),Z2946,Z2946⟩,⟨Z3855,(R Z7391 u75 75),Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z267,Z4905,Z7589,Z267⟩,⟨(R u32 Z1418 32),Z5702,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2204,(R (R Z6668 u52 52) u116 116),Z2204,Z2204⟩,⟨Z3194,Z7144,Z3194,Z3194⟩⟩,⟨⟨Z519,Z4981,(R Z7696 u89 89),Z519⟩,⟨(R u96 Z1601 96),Z6028,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2387 112),(R Z6805 u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3452,(R (R Z7239 u74 74) u89 89),Z3452,Z3452⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5177,(R (R Z7786 u52 52) u116 116),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1844 u52 52),(R (R (R Z6210 u52 52) u74 74) u116 116),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z6920 u75 75),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3666,(R (R Z7332 u75 75) u89 89),Z3666,Z3666⟩⟩,⟨⟨(R Z1173 u55 55),Z5438,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z2010,(R (R Z6471 u52 52) u116 116),Z2010,Z2010⟩,⟨Z2997,(R (R Z7046 u74 74) u105 105),Z2997,Z2997⟩,⟨Z3875,(R Z7504 u82 82),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3884,(R Z7510 u82 82),(R u1 Z8 1)⟩,⟨(R u119 Z1187 119),Z5451,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u119 Z2019 119),Z6484,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨Z3006,(R (R Z7054 u75 75) u82 82),Z3006,Z3006⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4910,Z7603,(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1426 32),Z5712,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2214,Z6688,Z2214,Z2214⟩,⟨Z3210,Z7151,Z3210,Z3210⟩⟩,⟨⟨Z530,Z4988,(R Z7702 u89 89),Z530⟩,⟨(R u96 Z1608 96),(R Z6040 u75 75),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2403 48),Z6816,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3460,(R (R Z7245 u74 74) u89 89),Z3460,Z3460⟩⟩,⟨⟨(R u51 Z946 51),Z5196,(R Z7798 u105 105),(R u51 Z946 51)⟩,⟨Z1853,(R Z6226 u74 74),Z1853,Z1853⟩,⟨Z2748,(R Z6947 u82 82),Z2748,Z2748⟩,⟨Z3684,(R (R (R Z7337 u52 52) u75 75) u116 116),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4761,(R Z7531 u82 82),(R u1 Z99 1)⟩,⟨(R u96 Z1236 96),Z5478,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2050 48),(R Z6532 u89 89),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3046 u115 115),(R (R (R Z7089 u52 52) u82 82) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z319,Z4929,(R (R Z7636 u89 89) u105 105),Z319⟩,⟨Z1477,Z5809,Z1477,Z1477⟩,⟨(R u48 Z2259 48),(R Z6731 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7177 u74 74) u75 75) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5011,(R (R (R Z7721 u52 52) u89 89) u116 116),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1653 96),(R (R Z6080 u52 52) u116 116),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2435 112),Z6839,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3522,(R Z7263 u74 74),Z3522,Z3522⟩⟩,⟨⟨(R Z1014 u52 52),Z5236,(R Z7824 u105 105),(R Z1014 u52 52)⟩,⟨Z1905,(R Z6350 u82 82),Z1905,Z1905⟩,⟨Z2785,Z6973,Z2785,Z2785⟩,⟨Z3752,(R (R Z7355 u75 75) u105 105),Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z165,Z4804,(R (R Z7551 u82 82) u105 105),Z165⟩,⟨Z1327,Z5506,Z1327,Z1327⟩,⟨Z2136,(R Z6576 u105 105),Z2136,Z2136⟩,⟨Z3105,(R Z7111 u105 105),Z3105,Z3105⟩⟩,⟨⟨Z357,Z4946,(R (R Z7654 u52 52) u116 116),Z357⟩,⟨(R u32 Z1531 32),Z5870,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2309,(R Z6754 u74 74),Z2309,Z2309⟩,⟨Z3335,(R (R (R Z7208 u74 74) u82 82) u105 105),Z3335,Z3335⟩⟩,⟨⟨Z697,Z5051,Z7743,Z697⟩,⟨(R Z1759 u97 97),Z6132,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u112 Z2477 112),(R (R Z6873 u52 52) u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3589,(R Z7284 u74 74),Z3589,Z3589⟩⟩,⟨⟨Z1083,Z5309,Z1083,Z1083⟩,⟨Z1948,(R Z6400 u82 82),Z1948,Z1948⟩,⟨Z2856,Z7000,Z2856,Z2856⟩,⟨Z3826,(R Z7375 u75 75),Z3826,Z3826⟩⟩⟩,⟨⟨⟨Z247,Z4853,Z7576,Z247⟩,⟨Z1376,Z5648,Z1376,Z1376⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z6634 u105 105),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3163,(R Z7130 u105 105),Z3163,Z3163⟩⟩,⟨⟨Z473,Z4969,(R (R Z7675 u52 52) u116 116),Z473⟩,⟨(R u32 Z1574 32),Z5983,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2360 48),(R Z6793 u82 82),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,(R (R Z7227 u74 74) u89 89),Z3418,Z3418⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5095,Z7771,(R u112 (R u96 Z813 96) 112)⟩,⟨Z1796,(R Z6182 u74 74),Z1796,Z1796⟩,⟨(R u113 Z2556 113),Z6899,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3641,(R (R Z7318 u75 75) u82 82),Z3641,Z3641⟩⟩,⟨⟨Z1131,Z5417,Z1131,Z1131⟩,⟨Z1972,(R Z6450 u89 89),Z1972,Z1972⟩,⟨(R (R Z2967 u50 50) u57 57),Z7028,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,⟨Z3862,(R Z7492 u82 82),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4734,(R (R Z7514 u82 82) u89 89),(R u1 Z38 1)⟩,⟨Z1195,Z5459,Z1195,Z1195⟩,⟨(R u119 Z2023 119),(R Z6494 u89 89),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u51 Z3017 51),(R Z7058 u75 75),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R Z299 u66 66),Z4914,Z7607,(R Z299 u66 66)⟩,⟨(R u96 Z1440 96),Z5723,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6712,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R Z3233 u55 55),(R (R Z7158 u52 52) u116 116),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R Z536 u9 9),Z4994,(R (R (R Z7706 u52 52) u89 89) u116 116),(R Z536 u9 9)⟩,⟨(R u32 Z1640 32),Z6054,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2407 48),Z6821,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3467,(R Z7249 u74 74),Z3467,Z3467⟩⟩,⟨⟨(R u51 Z956 51),Z5208,(R (R Z7803 u52 52) u116 116),(R u51 Z956 51)⟩,⟨Z1866,(R (R Z6238 u75 75) u82 82),Z1866,Z1866⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6951 u82 82),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3703,(R Z7342 u75 75),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4769,(R Z7536 u82 82),(R u1 Z103 1)⟩,⟨(R u96 Z1245 96),Z5483,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),(R (R Z6546 u52 52) u116 116),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3051 u115 115),(R Z7094 u82 82),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z334,Z4934,(R Z7641 u89 89),Z334⟩,⟨(R Z1490 u13 13),Z5830,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2273 112),(R Z6737 u89 89),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u77 (R u73 Z650 73) 77),Z5018,(R Z7730 u89 89),(R u77 (R u73 Z650 73) 77)⟩,⟨(R u96 Z1657 96),Z6092,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2457 48),Z6851,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3536,(R Z7267 u74 74),Z3536,Z3536⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5250,(R (R Z7836 u52 52) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6366 u82 82),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 Z2822 119),Z6977,(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z3759,(R Z7361 u75 75),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z187,Z4809,(R (R (R Z7556 u52 52) u82 82) u116 116),Z187⟩,⟨(R (R Z1355 u82 82) u89 89),Z5561,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2144,Z6594,Z2144,Z2144⟩,⟨Z3121,Z7116,Z3121,Z3121⟩⟩,⟨⟨Z366,Z4950,Z7659,Z366⟩,⟨(R u96 Z1546 96),Z5883,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2329,(R Z6759 u74 74),Z2329,Z2329⟩,⟨Z3352,(R (R Z7213 u74 74) u82 82),Z3352,Z3352⟩⟩,⟨⟨Z741,Z5056,(R Z7749 u105 105),Z741⟩,⟨(R (R Z1763 u66 66) u97 97),(R (R Z6146 u52 52) u116 116),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),Z6882,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3614,(R Z7291 u74 74),Z3614,Z3614⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5345,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1954,(R Z6408 u89 89),Z1954,Z1954⟩,⟨(R Z2866 u52 52),Z7004,(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3831,(R (R Z7382 u75 75) u105 105),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z257,Z4878,(R (R Z7581 u89 89) u105 105),Z257⟩,⟨Z1395,Z5674,Z1395,Z1395⟩,⟨Z2191,(R Z6648 u105 105),Z2191,Z2191⟩,⟨Z3181,Z7136,Z3181,Z3181⟩⟩,⟨⟨Z478,Z4973,Z7680,Z478⟩,⟨(R u32 Z1578 32),Z5998,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2364 48),(R Z6797 u82 82),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3428,(R (R Z7231 u74 74) u105 105),Z3428,Z3428⟩⟩,⟨⟨Z894,Z5120,(R Z7777 u105 105),Z894⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R Z6194 u74 74),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6907 u74 74),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3654,(R Z7324 u75 75),Z3654,Z3654⟩⟩,⟨⟨(R Z1144 u82 82),Z5431,(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨Z1976,Z6456,Z1976,Z1976⟩,⟨Z2983,(R (R Z7039 u74 74) u82 82),Z2983,Z2983⟩,⟨Z3868,(R Z7496 u82 82),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4742,(R (R Z7521 u82 82) u89 89),(R u1 Z42 1)⟩,⟨(R u32 Z1210 32),Z5468,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2035 48),(R (R (R Z6509 u52 52) u89 89) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3026,(R (R (R Z7062 u52 52) u75 75) u116 116),Z3026,Z3026⟩⟩,⟨⟨Z304,Z4921,(R (R Z7618 u52 52) u116 116),Z304⟩,⟨(R u96 Z1450 96),Z5731,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2242,(R Z6717 u82 82),Z2242,Z2242⟩,⟨(R u119 Z3248 119),Z7164,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z568,Z4999,(R Z7711 u89 89),Z568⟩,⟨(R u96 Z1645 96),Z6062,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2427,Z6826,Z2427,Z2427⟩,⟨Z3495,(R Z7254 u74 74),Z3495,Z3495⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5214,Z7809,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1873,(R (R Z6252 u75 75) u89 89),Z1873,Z1873⟩,⟨Z2773,(R Z6957 u82 82),Z2773,Z2773⟩,⟨Z3710,(R (R (R Z7346 u75 75) u89 89) u105 105),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z149,Z4778,(R (R (R Z7540 u52 52) u82 82) u116 116),Z149⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5494,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z6552,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3074 u52 52),Z7099,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4938,(R Z7645 u105 105),(R (R Z347 u67 67) u69 69)⟩,⟨(R u77 Z1508 77),Z5852,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2280 112),Z6743,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3322,(R (R Z7186 u74 74) u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u77 (R u73 Z657 73) 77),Z5033,(R Z7734 u105 105),(R u77 (R u73 Z657 73) 77)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6100,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2463 48),Z6861,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3557,(R (R (R (R Z7272 u52 52) u74 74) u105 105) u116 116),Z3557,Z3557⟩⟩,⟨⟨Z1042,Z5276,Z7846,Z1042⟩,⟨Z1927,(R (R (R Z6380 u52 52) u82 82) u116 116),Z1927,Z1927⟩,⟨(R u119 Z2829 119),(R Z6983 u89 89),(R u119 Z2829 119),(R u119 Z2829 119)⟩,⟨Z3763,(R Z7365 u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4817,(R Z7565 u82 82),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1359 u74 74) u82 82),Z5602,(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2158,(R (R Z6608 u52 52) u116 116),Z2158,Z2158⟩,⟨Z3134,(R Z7120 u89 89),Z3134,Z3134⟩⟩,⟨⟨Z380,Z4955,Z7664,Z380⟩,⟨(R u96 Z1556 96),Z5954,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2341 77),(R (R Z6765 u75 75) u82 82),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3385,(R Z7217 u74 74),Z3385,Z3385⟩⟩,⟨⟨(R Z748 u13 13),Z5065,(R (R Z7758 u52 52) u116 116),(R Z748 u13 13)⟩,⟨(R u51 Z1773 51),Z6160,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2485 112),Z6889,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3618,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3618,Z3618⟩⟩,⟨⟨Z1103,Z5357,Z1103,Z1103⟩,⟨Z1958,(R Z6422 u105 105),Z1958,Z1958⟩,⟨(R u113 Z2921 113),(R (R (R Z7016 u52 52) u105 105) u116 116),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3849,(R (R (R Z7387 u52 52) u75 75) u116 116),Z3849,Z3849⟩⟩⟩,⟨⟨⟨Z262,Z4900,(R Z7586 u89 89),Z262⟩,⟨(R Z1411 u75 75),Z5692,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2200,(R (R Z6662 u52 52) u116 116),Z2200,Z2200⟩,⟨Z3191,Z7140,Z3191,Z3191⟩⟩,⟨⟨(R Z484 u9 9),Z4978,(R Z7689 u89 89),(R Z484 u9 9)⟩,⟨(R u32 Z1582 32),(R (R Z6008 u52 52) u116 116),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2378 112),(R Z6801 u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3437,(R Z7236 u74 74),Z3437,Z3437⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5156,(R (R Z7782 u52 52) u116 116),(R (R Z905 u17 17) u50 50)⟩,⟨Z1822,(R (R Z6206 u74 74) u105 105),Z1822,Z1822⟩,⟨(R u113 Z2714 113),(R Z6915 u74 74),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3661,(R Z7329 u75 75),Z3661,Z3661⟩⟩,⟨⟨Z1148,Z5435,Z1148,Z1148⟩,⟨Z2004,(R Z6466 u105 105),Z2004,Z2004⟩,⟨Z2993,(R Z7043 u74 74),Z2993,Z2993⟩,⟨Z3872,(R (R Z7501 u82 82) u89 89),Z3872,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4751,(R (R (R Z7525 u52 52) u82 82) u116 116),(R u1 Z89 1)⟩,⟨(R u32 Z1221 32),Z5473,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2044 48),(R Z6524 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3037,(R (R Z7084 u82 82) u89 89),Z3037,Z3037⟩⟩,⟨⟨Z310,Z4925,Z7625,Z310⟩,⟨(R u96 Z1458 96),Z5781,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2249 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3264,Z7172,Z3264,Z3264⟩⟩,⟨⟨Z591,Z5004,(R (R Z7716 u89 89) u105 105),Z591⟩,⟨(R u96 Z1649 96),Z6070,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2431 112),(R Z6831 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3514,(R (R Z7258 u74 74) u105 105),Z3514,Z3514⟩⟩,⟨⟨Z990,Z5225,(R (R (R Z7818 u52 52) u105 105) u116 116),Z990⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z6270 u52 52) u75 75) u116 116),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2781,(R Z6964 u105 105),Z2781,Z2781⟩,⟨Z3735,(R (R Z7351 u75 75) u89 89),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z158,Z4799,(R Z7545 u82 82),Z158⟩,⟨Z1309,Z5499,Z1309,Z1309⟩,⟨(R (R Z2105 u9 9) u33 33),Z6568,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z3100 u116 116),Z7106,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4942,Z7650,(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1520 32),Z5862,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2287 112),(R (R Z6748 u74 74) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3327,(R (R (R Z7204 u74 74) u82 82) u89 89),Z3327,Z3327⟩⟩,⟨⟨(R Z692 u13 13),Z5045,Z7739,(R Z692 u13 13)⟩,⟨Z1749,Z6118,Z1749,Z1749⟩,⟨(R u112 Z2473 112),(R Z6866 u105 105),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3564,(R (R (R Z7278 u52 52) u74 74) u116 116),Z3564,Z3564⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5293,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1932,(R Z6392 u82 82),Z1932,Z1932⟩,⟨(R u119 (R Z2836 u115 115) 119),Z6992,(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z3814,(R (R Z7370 u75 75) u105 105),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4840,Z7570,(R u1 Z201 1)⟩,⟨Z1371,Z5633,Z1371,Z1371⟩,⟨Z2179,Z6628,Z2179,Z2179⟩,⟨Z3155,(R Z7125 u89 89),Z3155,Z3155⟩⟩,⟨⟨Z404,Z4965,(R Z7670 u105 105),Z404⟩,⟨(R u96 Z1560 96),(R Z5974 u82 82),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2350 48),(R Z6769 u75 75),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3397,(R Z7222 u74 74),Z3397,Z3397⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5078,Z7767,(R u48 (R u32 Z787 32) 48)⟩,⟨Z1783,(R (R Z6172 u74 74) u75 75),Z1783,Z1783⟩,⟨(R u113 Z2515 113),(R Z6894 u105 105),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3633,(R (R (R Z7313 u75 75) u82 82) u105 105),Z3633,Z3633⟩⟩,⟨⟨Z1121,Z5379,Z1121,Z1121⟩,⟨Z1968,(R (R Z6428 u52 52) u116 116),Z1968,Z1968⟩,⟨Z2958,(R (R Z7022 u52 52) u116 116),Z2958,Z2958⟩,⟨Z3858,(R Z7397 u75 75),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z270,Z4906,(R (R Z7591 u52 52) u116 116),Z270⟩,⟨(R u32 Z1419 32),Z5704,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2205,(R (R Z6672 u52 52) u116 116),Z2205,Z2205⟩,⟨Z3202,(R Z7145 u105 105),Z3202,Z3202⟩⟩,⟨⟨Z520,Z4983,(R Z7697 u89 89),Z520⟩,⟨(R u96 Z1603 96),Z6030,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2388 112),(R Z6807 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3454,(R (R Z7240 u74 74) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z936,Z5178,Z7790,Z936⟩,⟨Z1845,(R (R (R Z6211 u52 52) u74 74) u116 116),Z1845,Z1845⟩,⟨(R u113 Z2724 113),(R (R Z6921 u75 75) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3668,(R Z7333 u75 75),Z3668,Z3668⟩⟩,⟨⟨Z1175,Z5439,Z1175,Z1175⟩,⟨Z2014,(R (R Z6472 u52 52) u116 116),Z2014,Z2014⟩,⟨Z2998,(R (R (R Z7047 u52 52) u74 74) u116 116),Z2998,Z2998⟩,⟨Z3878,(R (R Z7505 u82 82) u105 105),Z3878,Z3878⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3885,(R Z7511 u82 82),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R u119 Z1190 119),Z5453,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u119 Z2020 119),Z6486,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u51 Z3007 51),(R Z7055 u75 75),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4911,Z7604,(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1430 32),Z5715,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2223,Z6704,Z2223,Z2223⟩,⟨Z3211,(R (R (R Z7152 u52 52) u105 105) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z531,Z4991,(R Z7703 u89 89),Z531⟩,⟨(R u32 Z1632 32),(R Z6046 u82 82),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2404 48),Z6817,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3463,(R (R Z7246 u74 74) u89 89),Z3463,Z3463⟩⟩,⟨⟨Z953,Z5197,(R Z7800 u105 105),Z953⟩,⟨Z1857,(R Z6228 u74 74),Z1857,Z1857⟩,⟨Z2749,(R (R Z6948 u82 82) u89 89),Z2749,Z2749⟩,⟨Z3697,(R Z7338 u75 75),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4762,(R (R Z7532 u82 82) u105 105),(R u1 Z100 1)⟩,⟨(R u96 Z1238 96),Z5479,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u112 Z2058 112),Z6534,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3047 u115 115),(R Z7090 u82 82),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z320,Z4930,(R (R (R Z7637 u52 52) u89 89) u116 116),Z320⟩,⟨Z1479,Z5811,Z1479,Z1479⟩,⟨(R u48 Z2260 48),(R Z6732 u75 75),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7178 u74 74) u75 75),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R Z616 u75 75),Z5013,(R (R (R Z7722 u52 52) u89 89) u116 116),(R Z616 u75 75)⟩,⟨(R u96 Z1654 96),Z6082,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2436 112),(R (R Z6842 u52 52) u116 116),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3524,(R Z7264 u74 74),Z3524,Z3524⟩⟩,⟨⟨Z1021,Z5240,(R Z7826 u105 105),Z1021⟩,⟨Z1911,(R Z6354 u82 82),Z1911,Z1911⟩,⟨Z2786,Z6974,Z2786,Z2786⟩,⟨Z3755,(R (R (R Z7356 u52 52) u75 75) u116 116),Z3755,Z3755⟩⟩⟩,⟨⟨⟨Z184,Z4805,(R (R (R Z7552 u52 52) u82 82) u116 116),Z184⟩,⟨Z1328,Z5508,Z1328,Z1328⟩,⟨Z2139,(R (R Z6580 u52 52) u116 116),Z2139,Z2139⟩,⟨Z3108,(R (R Z7112 u52 52) u116 116),Z3108,Z3108⟩⟩,⟨⟨Z359,Z4947,Z7655,Z359⟩,⟨(R u32 Z1532 32),Z5871,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2312,(R Z6756 u74 74),Z2312,Z2312⟩,⟨Z3337,(R (R (R (R Z7209 u52 52) u74 74) u82 82) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u77 Z706 77),Z5053,Z7745,(R u77 Z706 77)⟩,⟨(R (R Z1760 u66 66) u97 97),Z6134,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2478 112),Z6875,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3595,(R Z7285 u74 74),Z3595,Z3595⟩⟩,⟨⟨(R Z1090 u81 81),Z5312,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1949,Z6402,Z1949,Z1949⟩,⟨(R (R Z2861 u52 52) u55 55),Z7001,(R (R Z2861 u52 52) u55 55),(R (R Z2861 u52 52) u55 55)⟩,⟨Z3827,(R Z7376 u75 75),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z249,Z4868,Z7577,Z249⟩,⟨Z1379,Z5649,Z1379,Z1379⟩,⟨(R (R Z2187 u74 74) u105 105),(R Z6635 u105 105),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3164,(R (R Z7131 u52 52) u116 116),Z3164,Z3164⟩⟩,⟨⟨Z474,Z4970,(R (R Z7676 u52 52) u116 116),Z474⟩,⟨(R u32 Z1575 32),(R Z5986 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2361 48),(R Z6794 u82 82),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3420,(R Z7228 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5101,Z7774,(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6186 u74 74),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2574 u82 82) u116 116),(R (R Z6903 u74 74) u82 82),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3644,(R (R Z7319 u75 75) u82 82),Z3644,Z3644⟩⟩,⟨⟨Z1141,Z5418,Z1141,Z1141⟩,⟨Z1973,(R Z6452 u89 89),Z1973,Z1973⟩,⟨(R (R Z2970 u50 50) u57 57),Z7029,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z3863,(R Z7493 u82 82),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4735,(R (R (R Z7515 u82 82) u89 89) u105 105),(R u1 Z39 1)⟩,⟨(R u32 Z1203 32),Z5460,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2025,(R Z6498 u89 89),Z2025,Z2025⟩,⟨Z3018,(R Z7059 u75 75),Z3018,Z3018⟩⟩,⟨⟨Z300,Z4915,(R (R (R Z7612 u52 52) u105 105) u116 116),Z300⟩,⟨(R u96 Z1444 96),Z5726,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6713,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3234,(R (R Z7160 u52 52) u116 116),Z3234,Z3234⟩⟩,⟨⟨(R Z538 u9 9),Z4995,(R Z7707 u89 89),(R Z538 u9 9)⟩,⟨(R u32 Z1642 32),Z6056,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2408 48),(R Z6822 u105 105),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3488,(R (R Z7250 u74 74) u105 105),Z3488,Z3488⟩⟩,⟨⟨(R Z957 u17 17),Z5209,(R (R Z7805 u52 52) u116 116),(R Z957 u17 17)⟩,⟨(R Z1869 u116 116),(R (R Z6240 u75 75) u82 82),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z6952 u82 82) u105 105),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3704,(R (R Z7343 u75 75) u89 89),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4772,(R Z7537 u82 82),(R u1 Z104 1)⟩,⟨(R u96 Z1247 96),Z5487,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),(R (R Z6548 u52 52) u116 116),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3052,Z7095,Z3052,Z3052⟩⟩,⟨⟨Z335,Z4935,(R Z7642 u89 89),Z335⟩,⟨Z1501,Z5831,Z1501,Z1501⟩,⟨(R u112 Z2274 112),Z6738,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3317,(R (R (R (R Z7182 u52 52) u74 74) u75 75) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u77 (R u73 Z651 73) 77),Z5020,(R Z7731 u89 89),(R u77 (R u73 Z651 73) 77)⟩,⟨(R u96 Z1658 96),Z6094,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2459 48),(R (R Z6857 u52 52) u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3543,(R Z7269 u74 74),Z3543,Z3543⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5255,(R (R Z7840 u52 52) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6370 u82 82),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 Z2823 119),Z6979,(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z3760,(R Z7362 u75 75),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4810,(R Z7559 u82 82),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5592,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2145,Z6598,Z2145,Z2145⟩,⟨(R (R Z3127 u53 53) u57 57),Z7117,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z377,Z4951,(R Z7660 u105 105),Z377⟩,⟨(R u96 Z1547 96),(R Z5926 u105 105),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2330 77),(R Z6761 u74 74),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3372,(R (R Z7214 u74 74) u82 82),Z3372,Z3372⟩⟩,⟨⟨Z742,Z5058,(R (R Z7754 u52 52) u116 116),Z742⟩,⟨Z1765,(R (R Z6148 u52 52) u116 116),Z1765,Z1765⟩,⟨(R u112 Z2482 112),(R Z6884 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3615,(R Z7292 u74 74),Z3615,Z3615⟩⟩,⟨⟨Z1095,Z5347,Z1095,Z1095⟩,⟨Z1955,Z6410,Z1955,Z1955⟩,⟨(R u119 Z2869 119),(R Z7009 u105 105),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z3842,(R (R (R Z7383 u52 52) u75 75) u116 116),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z258,Z4884,(R (R (R Z7582 u52 52) u89 89) u116 116),Z258⟩,⟨Z1404,Z5677,Z1404,Z1404⟩,⟨Z2192,(R Z6650 u105 105),Z2192,Z2192⟩,⟨Z3182,Z7137,Z3182,Z3182⟩⟩,⟨⟨Z479,Z4974,Z7685,Z479⟩,⟨(R u32 Z1579 32),(R Z6002 u105 105),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2375 112),(R Z6798 u82 82),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3433,(R (R (R Z7232 u52 52) u74 74) u116 116),Z3433,Z3433⟩⟩,⟨⟨Z895,Z5129,(R Z7779 u105 105),Z895⟩,⟨Z1818,(R Z6195 u74 74),Z1818,Z1818⟩,⟨(R u119 (R u113 Z2708 113) 119),(R (R Z6910 u74 74) u105 105),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3656,(R (R Z7325 u75 75) u105 105),Z3656,Z3656⟩⟩,⟨⟨Z1145,Z5432,Z1145,Z1145⟩,⟨Z1977,Z6458,Z1977,Z1977⟩,⟨Z2984,(R Z7040 u74 74),Z2984,Z2984⟩,⟨Z3869,(R Z7498 u82 82),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4745,(R Z7522 u82 82),(R u1 Z43 1)⟩,⟨(R u32 Z1212 32),Z5469,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2038 48),(R (R (R Z6510 u52 52) u89 89) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3029,(R Z7066 u75 75),Z3029,Z3029⟩⟩,⟨⟨Z307,Z4922,(R (R Z7620 u52 52) u116 116),Z307⟩,⟨(R u96 Z1451 96),Z5743,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2243 48),Z6719,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u119 Z3251 119),Z7165,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨Z569,Z5000,(R (R (R (R Z7712 u52 52) u89 89) u105 105) u116 116),Z569⟩,⟨(R u96 Z1646 96),Z6064,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2428 112),Z6828,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3496,(R Z7255 u74 74),Z3496,Z3496⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5217,Z7810,(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1880,(R Z6254 u75 75),Z1880,Z1880⟩,⟨Z2774,(R Z6958 u82 82),Z2774,Z2774⟩,⟨Z3719,(R (R (R (R Z7347 u52 52) u75 75) u89 89) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z152,Z4779,(R Z7541 u82 82),Z152⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5495,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z6558,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3075,(R Z7100 u105 105),Z3075,Z3075⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4939,(R (R Z7646 u52 52) u116 116),(R (R Z348 u67 67) u69 69)⟩,⟨(R u77 Z1512 77),Z5857,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2281 112),Z6745,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3323,(R (R Z7187 u74 74) u75 75),Z3323,Z3323⟩⟩,⟨⟨(R u77 (R u73 Z663 73) 77),Z5036,(R (R Z7735 u52 52) u116 116),(R u77 (R u73 Z663 73) 77)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6102 u74 74),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2465 48),Z6862,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3559,(R (R Z7273 u74 74) u105 105),Z3559,Z3559⟩⟩,⟨⟨Z1050,Z5277,Z7847,Z1050⟩,⟨Z1929,(R Z6382 u82 82),Z1929,Z1929⟩,⟨(R u119 Z2833 119),(R Z6984 u89 89),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z3764,(R Z7367 u75 75),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4821,(R Z7566 u82 82),(R Z192 u67 67)⟩,⟨Z1360,Z5618,Z1360,Z1360⟩,⟨Z2159,Z6610,Z2159,Z2159⟩,⟨Z3141,(R (R Z7121 u89 89) u105 105),Z3141,Z3141⟩⟩,⟨⟨Z391,Z4957,Z7665,Z391⟩,⟨(R u96 Z1557 96),Z5956,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2342 u105 105),(R Z6766 u75 75),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3393,(R Z7219 u74 74),Z3393,Z3393⟩⟩,⟨⟨(R u77 Z764 77),Z5067,Z7760,(R u77 Z764 77)⟩,⟨Z1774,Z6162,Z1774,Z1774⟩,⟨(R u112 Z2487 112),(R Z6890 u89 89),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3619,(R (R Z7310 u75 75) u82 82),Z3619,Z3619⟩⟩,⟨⟨Z1105,Z5362,Z1105,Z1105⟩,⟨Z1959,(R (R Z6425 u52 52) u116 116),Z1959,Z1959⟩,⟨(R u113 Z2924 113),(R Z7017 u105 105),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3852,(R Z7389 u75 75),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z263,Z4903,(R Z7587 u89 89),Z263⟩,⟨Z1413,Z5693,Z1413,Z1413⟩,⟨Z2202,(R (R Z6664 u52 52) u116 116),Z2202,Z2202⟩,⟨Z3192,Z7142,Z3192,Z3192⟩⟩,⟨⟨Z517,Z4979,(R (R Z7690 u89 89) u105 105),Z517⟩,⟨(R u96 Z1599 96),Z6020,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2385 112),(R Z6803 u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3439,(R Z7237 u74 74),Z3439,Z3439⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5157,(R (R Z7784 u52 52) u116 116),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1841 u52 52),(R (R Z6207 u74 74) u105 105),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R u119 (R u113 Z2718 113) 119),(R Z6916 u74 74),(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3663,(R Z7330 u75 75),Z3663,Z3663⟩⟩,⟨⟨Z1151,Z5436,Z1151,Z1151⟩,⟨Z2007,(R Z6468 u105 105),Z2007,Z2007⟩,⟨Z2994,(R Z7044 u74 74),Z2994,Z2994⟩,⟨Z3873,(R Z7502 u82 82),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4754,(R Z7528 u82 82),(R u1 Z90 1)⟩,⟨(R u96 Z1229 96),Z5474,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2045 48),(R Z6526 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3038,(R Z7086 u82 82),Z3038,Z3038⟩⟩,⟨⟨Z314,Z4926,(R Z7633 u89 89),Z314⟩,⟨Z1466,Z5782,Z1466,Z1466⟩,⟨(R u48 Z2253 48),Z6726,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7174 u74 74) u75 75) u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z611,Z5006,(R (R Z7717 u89 89) u105 105),Z611⟩,⟨(R u96 Z1650 96),(R Z6074 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2432 112),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3517,(R (R (R Z7259 u52 52) u74 74) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z992,Z5229,(R (R (R Z7820 u52 52) u105 105) u116 116),Z992⟩,⟨(R (R Z1896 u33 33) u53 53),(R (R (R Z6272 u52 52) u75 75) u116 116),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2782,(R (R Z6965 u52 52) u116 116),Z2782,Z2782⟩,⟨Z3737,(R (R Z7352 u75 75) u89 89),Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z159,Z4800,(R (R (R (R Z7546 u52 52) u82 82) u105 105) u116 116),Z159⟩,⟨Z1315,Z5503,Z1315,Z1315⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6570,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3101,(R Z7107 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z353,Z4943,Z7651,Z353⟩,⟨(R u32 Z1521 32),Z5864,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2295,(R (R Z6750 u74 74) u82 82),Z2295,Z2295⟩,⟨Z3328,(R (R Z7205 u74 74) u82 82),Z3328,Z3328⟩⟩,⟨⟨(R Z693 u13 13),Z5046,Z7740,(R Z693 u13 13)⟩,⟨Z1750,Z6122,Z1750,Z1750⟩,⟨(R u112 Z2474 112),(R (R Z6869 u52 52) u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3566,(R (R (R Z7280 u52 52) u74 74) u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5297,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨Z1934,(R Z6394 u82 82),Z1934,Z1934⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z6995 u52 52) u116 116),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z3816,(R (R (R Z7371 u52 52) u75 75) u116 116),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4841,(R Z7571 u105 105),(R u1 Z206 1)⟩,⟨Z1372,Z5634,Z1372,Z1372⟩,⟨(R Z2183 u105 105),(R (R (R Z6630 u52 52) u105 105) u116 116),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3156,(R Z7126 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z405,Z4966,(R Z7671 u105 105),Z405⟩,⟨(R u96 Z1561 96),Z5978,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2351 48),(R Z6770 u75 75),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3399,(R Z7224 u74 74),Z3399,Z3399⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5089,Z7768,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u51 Z1784 51),(R (R Z6178 u74 74) u82 82),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z6895 u52 52) u116 116),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3635,(R (R (R (R Z7314 u52 52) u75 75) u82 82) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z1124,Z5380,Z1124,Z1124⟩,⟨Z1969,Z6442,Z1969,Z1969⟩,⟨Z2959,(R (R Z7024 u52 52) u116 116),Z2959,Z2959⟩,⟨Z3859,(R Z7489 u82 82),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z288,Z4907,Z7597,Z288⟩,⟨(R u32 Z1420 32),Z5705,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2206,Z6680,Z2206,Z2206⟩,⟨Z3205,(R (R Z7146 u52 52) u116 116),Z3205,Z3205⟩⟩,⟨⟨Z521,Z4984,(R (R Z7698 u89 89) u105 105),Z521⟩,⟨(R u96 Z1604 96),(R Z6034 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2399,Z6808,Z2399,Z2399⟩,⟨Z3455,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3455,Z3455⟩⟩,⟨⟨(R u51 Z943 51),Z5186,Z7794,(R u51 Z943 51)⟩,⟨Z1846,(R (R (R Z6212 u52 52) u74 74) u116 116),Z1846,Z1846⟩,⟨(R u113 Z2725 113),(R Z6922 u75 75),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3670,(R Z7334 u75 75),Z3670,Z3670⟩⟩,⟨⟨(R u119 Z1178 119),Z5440,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2015 119),Z6474,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨Z2999,(R Z7048 u74 74),Z2999,Z2999⟩,⟨Z3880,(R (R (R Z7506 u52 52) u82 82) u116 116),Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34602 ok34602)
