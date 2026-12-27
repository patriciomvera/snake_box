import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s16829 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 693632412638461966) (lf 1138821) (lf 1138821)) (lf 61026049777679) (lf 122060556427418) (lf 8043618164838932889616)) (node (node (lf 112711552966797) (lf 909811795043631130) (lf 112711552966797) (lf 112711552966797)) (lf 16711622839) (lf 1639378441600868428) (lf 9371864823832450269238)) (node (node (lf 14362787992) (lf 111058862293062) (lf 14362787992) (lf 14362787992)) (lf 178126521466949) (lf 1056893) (lf 1157555955514064908)) (node (lf 11678318759) (lf 114912858300559) (lf 3506497) (lf 17247977542))) (node (node (node (lf 1188989886728896521) (lf 6125012668180596998164) (lf 1188989886728896521) (lf 1188989886728896521)) (lf 8781505959783715618958) (lf 14832803997) (lf 7527046288075924013086)) (node (node (lf 113811198828687) (lf 90167872897060) (lf 113811198828687) (lf 113811198828687)) (lf 8389107765) (lf 132507191861423) (lf 9298140900131284402234)) (node (node (lf 837756402579759242) (lf 111058862653514) (lf 837756402579759242) (lf 837756402579759242)) (lf 14564270277) (lf 3383707) (lf 1157536164841340948)) (node (lf 11342749833) (lf 14027448525) (lf 3342667) (lf 8658042998))) (node (node (node (lf 10403029131) (lf 8707628896098669903892) (lf 10403029131) (lf 10403029131)) (lf 11879653521) (lf 729169) (lf 7527109346167288709164)) (node (node (lf 79724190736521) (lf 1071947978161831974) (lf 79724190736521) (lf 79724190736521)) (lf 4228309023) (lf 8523817079) (lf 9371927891819419615318)) (node (lf 1302559) (lf 1679437) (lf 3490073) (lf 1157555957124677668)) (node (lf 1417261) (lf 102762974726248130400518164) (lf 3375473) (lf 74774710206472))) (node (node (node (lf 1207006484530167821) (lf 738675009203240986) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 846777897163456660) (lf 909351) (lf 9371783754641110941742)) (node (node (lf 99516339658901) (lf 1071950177185185834) (lf 99516339658901) (lf 99516339658901)) (lf 1564861) (lf 1702429936701104218) (lf 1157536164036034568)) (node (lf 1319065) (lf 130306960629963) (lf 3506473) (lf 141298385240102)) (node (lf 130304007577765) (lf 14564384921) (lf 3219847) (lf 8707610877302113878028)))) (node (node (node (node (lf 11074084997) (lf 747675608167006222) (lf 11074084997) (lf 11074084997)) (lf 97318524477583) (lf 6241869853) (lf 9371765728147973521432)) (node (node (lf 7527046286980976582788) (lf 84670315135002) (lf 7527046286980976582788) (lf 7527046286980976582788)) (lf 16711622825) (lf 138554573168844) (lf 9371927874227233570870)) (node (node (lf 84628054252200188107194376) (lf 7919517766) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 112163609419908) (lf 2105597) (lf 1157509776159227918)) (node (lf 22542605918217) (lf 131406606491791) (lf 3227973) (lf 141300801110090))) (node (node (node (lf 110510650499205) (lf 738671707447132180) (lf 110510650499205) (lf 110510650499205)) (lf 7583703087) (lf 6376054815) (lf 9298275992726942973982)) (node (node (lf 927837191354318991) (lf 765703200816054310) (lf 927837191354318991) (lf 927837191354318991)) (lf 12685107381) (lf 1144046262788145326) (lf 9372081006510169096264)) (node (node (lf 15944730714125) (lf 129750560325740) (lf 15944730714125) (lf 15944730714125)) (lf 1663051) (lf 3293453) (lf 1157515274522755098)) (node (lf 32438747504683) (lf 16174948557) (lf 3277139) (lf 693629117324804104))) (node (node (node (lf 11476787339) (lf 882786898744475668) (lf 11476787339) (lf 11476787339)) (lf 1532087) (lf 1827025) (lf 8043699245025388494892)) (node (node (lf 7674638256168252850312) (lf 909818392113397798) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 12819325087) (lf 66528440148023) (lf 9298239996915272777818)) (node (lf 86441664369572614550798350) (lf 59928551710789) (lf 3473693) (lf 141298251022372)) (node (lf 59926403964941) (lf 120960776315028) (lf 3482023) (lf 8707502790911056789516))) (node (node (node (lf 95118293049483) (lf 765696603746287642) (lf 95118293049483) (lf 95118293049483)) (lf 1564855) (lf 1612353545167224870) (lf 9371873826633658515502)) (node (node (lf 117110136348821) (lf 93466408157226) (lf 117110136348821) (lf 117110136348821)) (lf 1548473) (lf 114852675792889672658288700) (lf 1157503178955145228)) (node (lf 160532187643941) (lf 130305886822541) (lf 3260715) (lf 1157555957527330858)) (node (lf 130304812884109) (lf 16711885001) (lf 3391869) (lf 765688910386118668)))) (node (node (node (node (lf 13221601413) (lf 765690009897746446) (lf 13221601413) (lf 13221601413)) (lf 131403384971431) (lf 6241755165) (lf 9372080980121890029592)) (node (node (lf 43433863553039) (lf 747687703600218148) (lf 43433863553039) (lf 43433863553039)) (lf 67623924883483) (lf 1135039063399170220) (lf 9372080996614564446262)) (node (node (lf 1269787) (lf 129750560243782) (lf 1269787) (lf 1269787)) (lf 5839069255) (lf 3252619) (lf 141296774201358)) (node (lf 97318121824421) (lf 1071978771065200782) (lf 3424585) (lf 141303082811500))) (node (node (node (lf 110511187435657) (lf 747678906701889556) (lf 110511187435657) (lf 110511187435657)) (lf 7583703081) (lf 14967070879) (lf 9372026945722454507560)) (node (node (lf 26939175854093) (lf 765703204305715238) (lf 26939175854093) (lf 26939175854093)) (lf 16980091061) (lf 13577380161132188794928) (lf 9372062994310682837068)) (node (lf 85837127663781805736230924) (lf 120410416455883) (lf 3375377) (lf 1157555956453589018)) (node (lf 163831125229611) (lf 1522266157846528083) (lf 3408225) (lf 747672312853348360))) (node (node (node (lf 13624500363) (lf 81371645657108) (lf 13624500363) (lf 13624500363)) (lf 64324987297813) (lf 2105565) (lf 8855364991469339918380)) (node (node (lf 679963) (lf 91267384901670) (lf 679963) (lf 679963)) (lf 12819226783) (lf 113643749955258445950812216) (lf 9372081028500401651824)) (node (lf 14966579343) (lf 100344237589254090412032012) (lf 3490079) (lf 91264163037217)) (node (lf 97318390292645) (lf 14899937495) (lf 3252619) (lf 666609718583787532))) (node (node (node (lf 95117487743109) (lf 882790197279359002) (lf 95117487743109) (lf 95117487743109)) (lf 3825639465) (lf 16644636840) (lf 9372080992216517935150)) (node (node (lf 954862087250813060) (lf 1071964470836248644) (lf 954862087250813060) (lf 954862087250813060)) (lf 2105529) (lf 140754468700348) (lf 1157515273583230988)) (node (lf 98967590600869) (lf 8707854109071898132620) (lf 3506477) (lf 141300398080068)) (node (lf 8707709976289488486540) (lf 51133398278219) (lf 3473791) (lf 76973599145996)))) (node (node (node (node (lf 7231862348606289805445) (lf 1071934784022298638) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 131403384938639) (lf 16980353243) (lf 8043618171436002656284)) (node (node (lf 96216999387275) (lf 765702101304426532) (lf 96216999387275) (lf 96216999387275)) (lf 12819325099) (lf 69826572574767) (lf 8043744288718243676218)) (node (node (lf 102814874558603) (lf 8188248134) (lf 102814874558603) (lf 102814874558603)) (lf 40136939708425) (lf 3449251) (lf 141296774578190)) (node (lf 11879653543) (lf 5436448785) (lf 3195211) (lf 141303217045614))) (node (node (node (lf 900803498022609028) (lf 7231889370199221420052) (lf 900803498022609028) (lf 900803498022609028)) (lf 11879702673) (lf 17114587343) (lf 8855220876281263800364)) (node (node (lf 26939175837705) (lf 882796794617561126) (lf 26939175837705) (lf 26939175837705)) (lf 4228341807) (lf 68727597867061) (lf 9372081009808703979598)) (node (lf 121506572181645) (lf 981897982156300426) (lf 3490065) (lf 1157518573728776228)) (node (lf 837765199746654346) (lf 64327135158293) (lf 3424615) (lf 1062924286098456584))) (node (node (node (lf 42334217707533) (lf 1071938083094380564) (lf 42334217707533) (lf 42334217707533)) (lf 12685058197) (lf 2105553) (lf 9298140892434703007788)) (node (node (lf 46731190542357) (lf 1062942977796128810) (lf 46731190542357) (lf 46731190542357)) (lf 516153) (lf 69827377979483) (lf 141303216980001)) (node (lf 270361) (lf 114912724082829) (lf 3309861) (lf 1157554857747251238)) (node (lf 130303739125925) (lf 8120901657) (lf 3473785) (lf 738667309400621068))) (node (node (node (lf 112711552868493) (lf 1071941381092065306) (lf 112711552868493) (lf 112711552868493)) (lf 8120639513) (lf 68727060930637) (lf 9298276004821570879540)) (node (node (lf 14429905049) (lf 111056177938502) (lf 14429905049) (lf 14429905049)) (lf 1613893) (lf 115457138711701987074490430) (lf 1157532865769537548)) (node (lf 1368103) (lf 61028197556295) (lf 3424565) (lf 141303082745926)) (node (lf 26941189349415) (lf 67626072629275) (lf 9150359758868735950864) (lf 1071933685047869452))))) (node (node (node (node (node (lf 1130628) (lf 693632415859687438) (lf 1130628) (lf 1130628)) (lf 91277957943850287122137102) (lf 999920078253801626) (lf 9371864802941729341456)) (node (node (lf 7526974222789667537028) (lf 84670314856474) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 12416622761) (lf 1639371844329504812) (lf 9371873831031705026614)) (node (node (lf 14362787998) (lf 129749620506694) (lf 14362787998) (lf 14362787998)) (lf 117111747322053) (lf 1056889) (lf 141296640360460)) (node (lf 12215189671) (lf 131406606491851) (lf 3547567) (lf 141300800831562))) (node (node (node (lf 1188989886728962057) (lf 693635711173345300) (lf 1188989886728962057) (lf 1188989886728962057)) (lf 3288719405) (lf 16980353229) (lf 9371765731446508404766)) (node (node (lf 783713206245908618) (lf 90167872995364) (lf 783713206245908618) (lf 783713206245908618)) (lf 4094009373) (lf 139654084813006) (lf 9372026955618059157562)) (node (node (lf 981886983818403978) (lf 129750291808338) (lf 981886983818403978) (lf 981886983818403978)) (lf 119310502109321) (lf 3211529) (lf 1157554856539291668)) (node (lf 12416524425) (lf 14027448521) (lf 3391821) (lf 630578722541502472))) (node (node (node (lf 11476770955) (lf 765693308298412052) (lf 11476770955) (lf 11476770955)) (lf 16174686377) (lf 106390194915959185433296928) (lf 8043618180232095678508)) (node (node (lf 6493974569610265067656) (lf 91267250307110) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228243487) (lf 69827109511255) (lf 9372026971011221946454)) (node (lf 34636696870927) (lf 44535388921925) (lf 3375389) (lf 141298250973220)) (node (lf 26941055131685) (lf 119311307415701) (lf 3408241) (lf 6051171644292049518604))) (node (node (node (lf 86321394720907) (lf 747682205236772890) (lf 86321394720907) (lf 86321394720907)) (lf 1499191) (lf 974919) (lf 9298077843139431333934)) (node (node (lf 117108525703317) (lf 93466407878698) (lf 117108525703317) (lf 117108525703317)) (lf 1564857) (lf 1702428837122097210) (lf 1157554855733985288)) (node (lf 1319057) (lf 130305886871693) (lf 3162411) (lf 141298653249578)) (node (lf 130304007577741) (lf 14564368585) (lf 3277179) (lf 8781397853597086302220)))) (node (node (node (node (lf 13221568645) (lf 747675611388231694) (lf 13221568645) (lf 13221568645)) (lf 131403519221927) (lf 8389369941) (lf 9371864807339775852568)) (node (node (lf 1171471) (lf 84670583586842) (lf 1171471) (lf 1171471)) (lf 16711622809) (lf 138554573168812) (lf 9372026953419035902006)) (node (node (lf 10268876937) (lf 8187953222) (lf 10268876937) (lf 10268876937)) (lf 116561655931012) (lf 2105593) (lf 1157515273717448718)) (node (lf 26940786647049) (lf 1071978771065200842) (lf 3260741) (lf 141303216980050))) (node (node (node (lf 92919001325701) (lf 738671710668357652) (lf 92919001325701) (lf 92919001325701)) (lf 3288702993) (lf 6375989279) (lf 9372080983420424912926)) (node (node (lf 927837191354310794) (lf 765703201621360678) (lf 927837191354310794) (lf 927837191354310794)) (lf 12685107373) (lf 139654017433774) (lf 9371900864724097204300)) (node (node (lf 85835946946058649289785356) (lf 130850071953518) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 181424653697099) (lf 3326221) (lf 141297579507738)) (node (lf 1342104577880981547) (lf 14027432081) (lf 3293523) (lf 6125057697579801018376))) (node (node (node (lf 13624270987) (lf 81369363955732) (lf 13624270987) (lf 13624270987)) (lf 12483739828) (lf 2105567) (lf 8855355984270085161004)) (node (node (lf 7674638256168252833928) (lf 91267384623142) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 17114325179) (lf 8523800663) (lf 9372026973210245202010)) (node (lf 10551960982613844549646) (lf 42336231399437) (lf 3490077) (lf 765703206922960934)) (node (lf 59926403915789) (lf 990910679573102740) (lf 3506545) (lf 639588120819515404))) (node (node (node (lf 112710479093899) (lf 8781415875692177211418) (lf 112710479093899) (lf 112710479093899)) (lf 1499303) (lf 16644964552) (lf 9371927869829187059758)) (node (node (lf 117110136283269) (lf 93466676609066) (lf 117110136283269) (lf 117110136283269)) (lf 1548465) (lf 114852675792889672121417788) (lf 1157506477490077708)) (node (lf 160532187676709) (lf 130306960629901) (lf 3309867) (lf 141298653626410)) (node (lf 6936768500368374268044) (lf 14564270233) (lf 3416479) (lf 76971317444620)))) (node (node (node (node (lf 11074183301) (lf 882783596988366862) (lf 11074183301) (lf 11074183301)) (lf 131404458746027) (lf 8389369885) (lf 9371720694350722990108)) (node (node (lf 1215997190170869775) (lf 8707610890496253411364) (lf 1215997190170869775) (lf 1215997190170869775)) (lf 12685107371) (lf 1957999) (lf 8855355991966666555450)) (node (node (lf 50029859676187) (lf 130849803452486) (lf 50029859676187) (lf 50029859676187)) (lf 5839118407) (lf 3318163) (lf 1157536164438687758)) (node (lf 101716168335525) (lf 7583965263) (lf 3457353) (lf 141303082827884))) (node (node (node (lf 110512261177481) (lf 8707610881700160389140) (lf 110512261177481) (lf 110512261177481)) (lf 7583703057) (lf 14967038159) (lf 9372080988917983051816)) (node (node (lf 44531361898509) (lf 882796791127900198) (lf 44531361898509) (lf 44531361898509)) (lf 12684992669) (lf 16175194349) (lf 9372081008709192351820)) (node (lf 86322065875085) (lf 113813212455051) (lf 3408145) (lf 141297579884570)) (node (lf 102816082665643) (lf 1744981) (lf 3440993) (lf 765686708141637640))) (node (node (node (lf 1155085) (lf 81371779874836) (lf 1155085) (lf 1155085)) (lf 93091568025198314593222676) (lf 1777873) (lf 9298086849239174463532)) (node (node (lf 1220629) (lf 91267653353510) (lf 1220629) (lf 1220629)) (lf 17114325167) (lf 13872528070710259286072) (lf 9372081032898448162936)) (node (lf 8191210140627843104910) (lf 100344827939109294114897932) (lf 3178789) (lf 91268122722342)) (node (lf 130304007577771) (lf 8120901719) (lf 3408249) (lf 693631313126834188))) (node (node (node (lf 112709673787525) (lf 909811792090808346) (lf 112709673787525) (lf 112709673787525)) (lf 3825639449) (lf 136355549610152) (lf 9371765743541136310324)) (node (node (lf 954862087519248516) (lf 107760058941508) (lf 954862087519248516) (lf 954862087519248516)) (lf 2105521) (lf 69827243729007) (lf 1157516373094875148)) (node (lf 94569275629700) (lf 8707854109071898083468) (lf 3359023) (lf 1157554859760517188)) (node (lf 8707709974640019669132) (lf 67626072694859) (lf 9371648630159615164432) (lf 76973733363724)))) (node (node (node (node (lf 1122313) (lf 78073244991502) (lf 1122313) (lf 1122313)) (lf 7010555477762724118670) (lf 14832853149) (lf 9371864809538799108124)) (node (node (lf 96217938911371) (lf 90165456977956) (lf 96217938911371) (lf 96217938911371)) (lf 12819325083) (lf 62129856700463) (lf 9298122885732774887482)) (node (node (lf 120407060603019) (lf 111058593923146) (lf 120407060603019) (lf 120407060603019)) (lf 12101460473106039078920) (lf 3482023) (lf 141296774627342)) (node (lf 12416524455) (lf 7583965257) (lf 3244363) (lf 141303217078382))) (node (node (node (lf 900812294115631236) (lf 765693305211404308) (lf 900812294115631236) (lf 900812294115631236)) (lf 11879686313) (lf 17114587295) (lf 9371729710346070769708)) (node (node (lf 82209907429036952849072140) (lf 909818389160575014) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4228341791) (lf 66528305913909) (lf 9372026969911710318676)) (node (lf 8117414157133615939732) (lf 113263389532298) (lf 3522833) (lf 141298250596388)) (node (lf 95669055742090) (lf 64327403610181) (lf 3178861) (lf 1071931485487415304))) (node (node (node (lf 42334217805837) (lf 81371780251668) (lf 42334217805837) (lf 42334217805837)) (lf 12148056213) (lf 9445732885817342951584) (lf 9372026947921477763116)) (node (node (lf 46732801155093) (lf 1071950177185087530) (lf 46732801155093) (lf 46732801155093)) (lf 516145) (lf 69827377979451) (lf 17247928353)) (node (lf 270353) (lf 121509793849541) (lf 3326245) (lf 1157555957258895398)) (node (lf 103915460059277) (lf 14564384981) (lf 3506553) (lf 6272640659568023879692))) (node (node (node (lf 95118293049477) (lf 84670180540442) (lf 95118293049477) (lf 95118293049477)) (lf 12416639157) (lf 68727060930605) (lf 9372080995515052818484)) (node (node (lf 14429905055) (lf 1062960569982206022) (lf 14429905055) (lf 14429905055)) (lf 46734412161093) (lf 140754602934462) (lf 141296639983628)) (node (lf 1324087980348211239) (lf 43435743043599) (lf 3350935) (lf 141303216980038)) (node (lf 25841409253391) (lf 122610245001371) (lf 9371720687753653223440) (lf 76973733740556))))) (node (node (node (node (node (lf 9463472261) (lf 6272631653468280750094) (lf 9463472261) (lf 9463472261)) (lf 97318524510375) (lf 120960977551514) (lf 9372026932528314974224)) (node (node (lf 7527046280383705464964) (lf 1062934182374506522) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12416622745) (lf 1639378441399271468) (lf 9371900852629469298742)) (node (node (lf 10330573028833030774804) (lf 130849266352198) (lf 10330573028833030774804) (lf 10330573028833030774804)) (lf 112713432342661) (lf 1056881) (lf 141296640409612)) (node (lf 12215238823) (lf 122609439694991) (lf 3178821) (lf 1157554860163170378))) (node (node (node (lf 84122371432581) (lf 693635714394570772) (lf 84122371432581) (lf 84122371432581)) (lf 3288719401) (lf 6376087639) (lf 9371864810638310735902)) (node (node (lf 927828394321764490) (lf 1071946879187402788) (lf 927828394321764490) (lf 927828394321764490)) (lf 8389107757) (lf 139654084812974) (lf 9298276008120105762874)) (node (node (lf 981886983952621706) (lf 130849803452498) (lf 981886983952621706) (lf 981886983952621706)) (lf 13490495625) (lf 3178765) (lf 1157555956050935828)) (node (lf 6789194545579406164104) (lf 14027448465) (lf 3490125) (lf 666607516339306504))) (node (node (node (lf 13624254603) (lf 765693308432629780) (lf 13624254603) (lf 13624254603)) (lf 12550856885) (lf 1827037) (lf 9298059827641410191404)) (node (node (lf 7674566190327676371080) (lf 91267384524838) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 12819325111) (lf 8121147479) (lf 9298276023513268551766)) (node (lf 52228882915343) (lf 59928820162635) (lf 3391773) (lf 141298250989604)) (node (lf 24741897609229) (lf 121510330671253) (lf 3441009) (lf 6272532573176966791180))) (node (node (node (lf 95117487743115) (lf 747682206042079258) (lf 95117487743115) (lf 95117487743115)) (lf 1515703) (lf 974887) (lf 8855364992568851546158)) (node (node (lf 99516071190661) (lf 1062942978467528746) (lf 99516071190661) (lf 99516071190661)) (lf 1564849) (lf 1702429936633724986) (lf 1157555955245629448)) (node (lf 1351717) (lf 130306155323589) (lf 3195179) (lf 1157536166317735978)) (node (lf 130304812884133) (lf 16711885013) (lf 3309947) (lf 747674511876603916)))) (node (node (node (node (lf 10000375941) (lf 765690006676520974) (lf 10000375941) (lf 10000375941)) (lf 105015105904807) (lf 6241820701) (lf 9372026936926361485336)) (node (node (lf 25840603766799) (lf 7231871364596804927524) (lf 25840603766799) (lf 25840603766799)) (lf 1531963) (lf 131957301805228) (lf 9298276005921082507318)) (node (node (lf 14563877001) (lf 1071986461069115462) (lf 14563877001) (lf 14563877001)) (lf 116561924366468) (lf 2105585) (lf 1157516373229092878)) (node (lf 31338833158153) (lf 999913480378728590) (lf 3293509) (lf 17247928402))) (node (node (node (lf 110512261111941) (lf 6272640663966070390804) (lf 110512261111941) (lf 110512261111941)) (lf 7583703085) (lf 14967070935) (lf 9371765736944066543656)) (node (node (lf 1187857) (lf 8707628905994274553894) (lf 1187857) (lf 1187857)) (lf 16980091067) (lf 13577380161132323242032) (lf 9371927886321861476428)) (node (lf 85837127663781805736280084) (lf 181425459003467) (lf 3211535) (lf 1157536165243994138)) (node (lf 163830319906859) (lf 16174948553) (lf 3391829) (lf 747672309632122888))) (node (node (node (lf 11476885643) (lf 1062930883168223252) (lf 11476885643) (lf 11476885643)) (lf 1482805) (lf 1826977) (lf 9150503889449974857772)) (node (node (lf 221205) (lf 1062940779444273190) (lf 221205) (lf 221205)) (lf 12819292335) (lf 8523800631) (lf 9372081016405773746266)) (node (lf 10671579279) (lf 59928551710733) (lf 3359007) (lf 1157518573862993958)) (node (lf 59927477723149) (lf 1761367) (lf 3178869) (lf 6124985642184786214924))) (node (node (node (lf 112711552835723) (lf 765696606967513114) (lf 112711552835723) (lf 112711552835723)) (lf 12819292327) (lf 16644964520) (lf 9372026949020989390894)) (node (node (lf 810733705035423876) (lf 107757643022404) (lf 810733705035423876) (lf 810733705035423876)) (lf 2105533) (lf 114852675792886373586534460) (lf 1157509776025010188)) (node (lf 99517413531813) (lf 8707854109071898132676) (lf 3326251) (lf 141298653642794)) (node (lf 8707709976289488486564) (lf 16711884953) (lf 3506557) (lf 1062926485121712140)))) (node (node (node (node (lf 13221666949) (lf 78070829072398) (lf 13221666949) (lf 13221666949)) (lf 131403384971407) (lf 14832853205) (lf 9371765730346996776988)) (node (node (lf 1216014783430656015) (lf 747687706016137252) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 12685107355) (lf 8523751535) (lf 9298077849736501100602)) (node (node (lf 50031738740763) (lf 130850071887942) (lf 50031738740763) (lf 50031738740763)) (lf 1646665) (lf 3350935) (lf 1157554856136638478)) (node (lf 92919941079177) (lf 5436465169) (lf 3539273) (lf 141303082860652))) (node (node (node (lf 110512261243017) (lf 8781397857995132813332) (lf 110512261243017) (lf 110512261243017)) (lf 11879702701) (lf 17114587351) (lf 7527055302971760164908)) (node (node (lf 26939175854089) (lf 8707745999584586399782) (lf 26939175854089) (lf 26939175854089)) (lf 16980091053) (lf 9445818464107209818288) (lf 9298239990318203011150)) (node (lf 103914386186389) (lf 120410282221707) (lf 3440913) (lf 141297579933722)) (node (lf 96218878664843) (lf 64327135158341) (lf 3473761) (lf 765686711362863112))) (node (node (node (lf 24740957921293) (lf 81371779973140) (lf 24740957921293) (lf 24740957921293)) (lf 12416622757) (lf 2105561) (lf 9371873825534146887724)) (node (node (lf 5704458261) (lf 882798990151155754) (lf 5704458261) (lf 5704458261)) (lf 17114325151) (lf 13872528070710125068344) (lf 141296371245064)) (node (lf 270367) (lf 114912724082885) (lf 3195173) (lf 141298384814118)) (node (lf 103915460059301) (lf 8120901717) (lf 3424633) (lf 693631316348059660))) (node (node (node (lf 95118293082253) (lf 84667898839066) (lf 95118293082253) (lf 95118293082253)) (lf 8120639541) (lf 136355549610152) (lf 9371864822732938641460)) (node (node (lf 12282224793) (lf 107760059039812) (lf 12282224793) (lf 12282224793)) (lf 2105505) (lf 69827243728991) (lf 1157518572118163468)) (node (lf 98967322140804) (lf 1695823) (lf 3457327) (lf 141300398456900)) (node (lf 8707709976289488437388) (lf 50033349713947) (lf 6715389541134645952528) (lf 76973733462028)))) (node (node (node (node (lf 22541666230281) (lf 78073245089806) (lf 22541666230281) (lf 22541666230281)) (lf 8781505959783715651750) (lf 14832804045) (lf 9372026939125384740892)) (node (node (lf 113810124955787) (lf 1062939679261245476) (lf 113810124955787) (lf 113810124955787)) (lf 12550758555) (lf 8523735087) (lf 9371909862027747311674)) (node (node (lf 102815008776331) (lf 1071967769908330570) (lf 102815008776331) (lf 102815008776331)) (lf 14027399365) (lf 3514795) (lf 1157516373631746068)) (node (lf 11342766217) (lf 5436416017) (lf 3260747) (lf 17247944820))) (node (node (node (lf 900812294652502148) (lf 7453250299084138692628) (lf 900812294652502148) (lf 900812294652502148)) (lf 11879686289) (lf 778329) (lf 7822230229749414133804)) (node (node (lf 82209907429036952849072136) (lf 91264968605734) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 8523341883) (lf 1675407239156768852) (lf 9372081013107238862932)) (node (lf 8117414157133615939724) (lf 119860459298954) (lf 3408153) (lf 1157536165915082788)) (node (lf 102266125508746) (lf 64327135043605) (lf 3244397) (lf 74774710108168))) (node (node (node (lf 1206988891270283277) (lf 6125057707475405668378) (lf 1206988891270283277) (lf 1206988891270283277)) (lf 101716973625493) (lf 974959) (lf 9372080991117006307372)) (node (node (lf 46732801187861) (lf 93466407780394) (lf 46732801187861) (lf 46732801187861)) (lf 466993) (lf 68727731871803) (lf 1157502079175065608)) (node (lf 1319071) (lf 130305886871749) (lf 3211559) (lf 141298385190950)) (node (lf 130304812884139) (lf 14564384969) (lf 3539321) (lf 7231871351402665394188))) (node (node (node (lf 112710479093893) (lf 84670314758170) (lf 112710479093893) (lf 112710479093893)) (lf 12416639145) (lf 62129722466349) (lf 9371783759039157452854)) (node (node (lf 12215107736) (lf 1071967769371164742) (lf 12215107736) (lf 12215107736)) (lf 178125984563269) (lf 2105473) (lf 1157536164304470028)) (node (lf 100617059377319) (lf 61028197556239) (lf 3408193) (lf 17247928390)) (node (lf 61026049810471) (lf 122060556427466) (lf 9371765723749927010320) (lf 76974002192396))))) (node (node (node (node (node (lf 10000343173) (lf 8707601871202370748430) (lf 10000343173) (lf 10000343173)) (lf 131403519221931) (lf 122060489179290) (lf 9372080975723843518480)) (node (node (lf 7527046286980775231620) (lf 1071941381629263898) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 12416524441) (lf 132507057627309) (lf 9150566945342316298294)) (node (node (lf 10330573028833030774792) (lf 7785300038) (lf 10330573028833030774792) (lf 10330573028833030774792)) (lf 117111478853765) (lf 2105599) (lf 1157506477624295438)) (node (lf 1384489) (lf 131405532717199) (lf 3195205) (lf 1157555959674814538))) (node (node (node (lf 92918464454789) (lf 6125057704176870785044) (lf 92918464454789) (lf 92918464454789)) (lf 3288719377) (lf 6376087583) (lf 9372026940224896368670)) (node (node (lf 927837190414786698) (lf 7231889380094826070054) (lf 927837190414786698) (lf 927837190414786698)) (lf 8389107741) (lf 131957436039342) (lf 9372026963314640552008)) (node (node (lf 1286173) (lf 7919796306) (lf 1286173) (lf 1286173)) (lf 972891882211803272) (lf 3244301) (lf 141297177231380)) (node (lf 1400875) (lf 14027432137) (lf 3162451) (lf 666607519560531976))) (node (node (node (lf 10403045515) (lf 765693308701065236) (lf 10403045515) (lf 10403045515)) (lf 1499317) (lf 1827033) (lf 7896125292435443646508)) (node (node (lf 7674638256168252850316) (lf 91267652960294) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 12819325103) (lf 8121147447) (lf 9372081014206750490710)) (node (lf 10551960982613844549658) (lf 51132458688581) (lf 3440925) (lf 90170759004196)) (node (lf 59926403964965) (lf 120960776315076) (lf 3457393) (lf 639588117598289932))) (node (node (node (lf 112709673787531) (lf 747682208457998362) (lf 112709673787531) (lf 112709673787531)) (lf 12416639143) (lf 581671) (lf 9298086850338686091310)) (node (node (lf 117110136316053) (lf 1071950177722286122) (lf 117110136316053) (lf 117110136316053)) (lf 2105535) (lf 68727732084845) (lf 141296371925000)) (node (lf 160531650773029) (lf 130306960629957) (lf 3244331) (lf 1157554858015686698)) (node (lf 130303739076749) (lf 14564368537) (lf 3342715) (lf 765688907164893196)))) (node (node (node (node (lf 11074117765) (lf 8707628892800135020558) (lf 11074117765) (lf 11074117765)) (lf 96218744414351) (lf 8389369933) (lf 9298275989428408090648)) (node (node (lf 43432789811215) (lf 747687702794911780) (lf 43432789811215) (lf 43432789811215)) (lf 67624059232299) (lf 138554371571884) (lf 9372062982216054931510)) (node (node (lf 7969822190145161560200) (lf 129750291808326) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 5302198343) (lf 3187075) (lf 1157518572252381198)) (node (lf 10920724719606218145800) (lf 8781650092566125297806) (lf 3342661) (lf 1157555961956515948))) (node (node (node (lf 92919001391241) (lf 7231871355800711905300) (lf 92919001391241) (lf 92919001391241)) (lf 3288670225) (lf 14967070927) (lf 9371864816135868874792)) (node (node (lf 9346855575561) (lf 765703204037279782) (lf 9346855575561) (lf 9346855575561)) (lf 12685058221) (lf 13577380161132323012656) (lf 9372026965513663807564)) (node (lf 85837127663781805736280076) (lf 181425459019851) (lf 3293455) (lf 1157554856941944858)) (node (lf 163831125213227) (lf 6107619411) (lf 3318163) (lf 8707610875103090622472))) (node (node (node (lf 13624369291) (lf 1071938082557181972) (lf 13624369291) (lf 13624369291)) (lf 64325524299813) (lf 1810641) (lf 9371864818334892130348)) (node (node (lf 679957) (lf 1071947978699030566) (lf 679957) (lf 679957)) (lf 17114325175) (lf 7986667575) (lf 9372063014101892137072)) (node (lf 122606218076303) (lf 59928551661581) (lf 3408159) (lf 1157532867514368038)) (node (lf 90673421238059478307602444) (lf 65426781003847) (lf 3277173) (lf 6272559594774731063308))) (node (node (node (lf 86321394720901) (lf 882790194058133530) (lf 86321394720901) (lf 86321394720901)) (lf 8120639543) (lf 16107765928) (lf 9298276001523035996206)) (node (node (lf 954848893111279748) (lf 1062957271447289924) (lf 954848893111279748) (lf 954848893111279748)) (lf 1515697) (lf 140754468831452) (lf 738678858970333196)) (node (lf 99517145063557) (lf 8117504253868195217548) (lf 3391789) (lf 141298653675562)) (node (lf 8707655931444491223180) (lf 1794139) (lf 3383707) (lf 1071933684510670860)))) (node (node (node (node (lf 13221798021) (lf 1062927584633339918) (lf 13221798021) (lf 13221798021)) (lf 131404458746023) (lf 14832853197) (lf 7527109337371195686940)) (node (node (lf 1216014783430770703) (lf 747687706284572708) (lf 1216014783430770703) (lf 1216014783430770703)) (lf 103916399583387) (lf 69826572574799) (lf 9371864826031473524794)) (node (node (lf 102815008792731) (lf 7919796294) (lf 102815008792731) (lf 102815008792731)) (lf 48933166964805) (lf 3416479) (lf 1157555955648282638)) (node (lf 11342766245) (lf 7583965261) (lf 3162443) (lf 141303217029230))) (node (node (node (lf 756688309946753156) (lf 747678909923115028) (lf 756688309946753156) (lf 756688309946753156)) (lf 11879702697) (lf 14967038111) (lf 7600842279266732589100)) (node (node (lf 44531361898505) (lf 882796794349125670) (lf 44531361898505) (lf 44531361898505)) (lf 4228341815) (lf 68727597867093) (lf 9372026966613175435342)) (node (lf 121506572230805) (lf 119860593524939) (lf 3457297) (lf 1157516374705487908)) (node (lf 102815948431499) (lf 46734814781461) (lf 3514795) (lf 74772294189064))) (node (node (node (lf 42333143965709) (lf 1062930883839623188) (lf 42333143965709) (lf 42333143965709)) (lf 12416622741) (lf 1777825) (lf 9298122878036193493036)) (node (node (lf 29139004497941) (lf 93463991861290) (lf 29139004497941) (lf 29139004497941)) (lf 516157) (lf 140754200232120) (lf 141303082745889)) (node (lf 270365) (lf 130306155323595) (lf 3227941) (lf 1157536166049300518)) (node (lf 95119232770189) (lf 8120901705) (lf 3449251) (lf 6125057699778824273932))) (node (node (node (lf 112710479126669) (lf 1062934181703106586) (lf 112710479126669) (lf 112710479126669)) (lf 8120639529) (lf 1941613) (lf 9372026952319524274228)) (node (node (lf 14429708441) (lf 1071964471373447236) (lf 14429708441) (lf 14429708441)) (lf 9445588753034933305504) (lf 69827243728959) (lf 882794047046451212)) (node (lf 98967590576260) (lf 52232104534087) (lf 3391797) (lf 141300800766022)) (node (lf 1433647) (lf 67626072694811) (lf 7527046280379342618640) (lf 1062926485793112076)))) (node (node (node (node (lf 40133852274697) (lf 1071934784559497230) (lf 40133852274697) (lf 40133852274697)) (lf 8781505959783715651726) (lf 16980353237) (lf 9372080982320913285148)) (node (node (lf 113811198697611) (lf 1071946878650204196) (lf 113811198697611) (lf 113811198697611)) (lf 855787295844155546) (lf 69826438094895) (lf 8855419042361449857082)) (node (node (lf 120407194820747) (lf 111058594201674) (lf 120407194820747) (lf 120407194820747)) (lf 114912455598217) (lf 3547567) (lf 141297176854548)) (node (lf 12416524453) (lf 7583965201) (lf 3293515) (lf 17247977588))) (node (node (node (lf 9597722763) (lf 765693306016710676) (lf 9597722763) (lf 9597722763)) (lf 16174686381) (lf 761937) (lf 9371765739143089799212)) (node (node (lf 82209907429036952849055752) (lf 1062940778772873254) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 4228309039) (lf 1675407238955171892) (lf 9298140915524447191126)) (node (lf 8117414157133615890572) (lf 119860593516682) (lf 3424537) (lf 1157554857613033508)) (node (lf 102266259726474) (lf 102762974726248130400632852) (lf 3285391) (lf 909801899438981128))) (node (node (node (lf 1207006484530069517) (lf 738675005982015514) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 103915996881045) (lf 909383) (lf 9371765740242601426990)) (node (node (lf 86321931657349) (lf 909820591136653354) (lf 86321931657349) (lf 86321931657349)) (lf 96718788214909369626001440) (lf 69827243499579) (lf 1157506477221642248)) (node (lf 1319069) (lf 112713566560397) (lf 3424553) (lf 141298385207334)) (node (lf 130303739125901) (lf 16711885015) (lf 3187075) (lf 747674508655378444))) (node (node (node (lf 112711552835717) (lf 84670583193626) (lf 112711552835717) (lf 112711552835717)) (lf 12416639129) (lf 68726792233005) (lf 9371846809433940754486)) (node (node (lf 14362591384) (lf 111058593857606) (lf 14362591384) (lf 14362591384)) (lf 178126521434181) (lf 1056895) (lf 1157554856002420748)) (node (lf 100067236446375) (lf 61028197523471) (lf 3440961) (lf 17247944774)) (node (lf 61026049810447) (lf 999920078253801626) (lf 7527109330774125920272) (lf 666610818095415310))))))
set_option maxRecDepth 524288 in
private def p16829 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf1e283850d0d161424348847b0c7e18b4040801b0a161a3c27e845508a20bd417882ed05f20c0c34284b707aa102c26a85d30a2e16b41e080d3021e182406c898e8727141c286868b0a121a4423c80e108a20bd417982ed0dfe015c02c86150c7e04f433e81f081030384283850d0d161424348845908a20e4c23d84790c7e1a0431684ad0bda0dcc0298079010217f430a815b0466104c15383c70a66145c2a285db8bb604c2316c5070a1a1a2c284869108f21a0423d863f01c2142c347845505ea0bcc17882ed04ee09e413a86830c5a1824339816d021e03940fa806d000512b6283850b0d1e1a142848691096e1b9c283850b0d1e1a141ea85090d2212dc27e84d50baa146429a850d0d160e4c23c868108f618fc070845908a21a241e3832506e50f1e02980790bfa056c1e3439381c2141c285868f0a1a1a2c284869109fa1b8c19286890726171428c85d50d0612b434284b70abf0f5426a44ad8a0e142c34780e10dc61a0c192850d0d161a241c985c50a32157c3bc84ad07b2182401a862d08ce063a341c27704f218b401a8608895b038437183250a0e143434586890726171428c85d50a7e1b5c285868f0a121a4427e845508a2135425c83cb0ce6041c073860887270384283850d0d1613f422c8451089612c4256839707260e7c24986810d0617f41b980c107211a2611882330c5a00cc2fe45ed81c2141c286868b0a121a44181868108f20c9437145db88aa11441ffc0d307950f1e1cf80be81c3141c285868f0a1a142422a8451091203841ea83d70d0a19fc18183c681c31434284848908ee141c285868f0d2213f422a84510896263406980e1096e12e43428673078e039c074835d0c1218540ac8413054e176c28b85450bd204b4275811107fe1a241fb83f90f05176e283850b0d1e09e40ac851d8a7a0412070c98d01a611dc283850b0d1e143434585090d2213f422c82f505e6038430a815708260a9c4c484ed05ba09dc13c85e90bda18b430485170a3a170c2a584b102620e6c1cf80530cfe17f401a80ca81c32634069850d0a12122424584770a0e142c347868b09fa264426a85d30baa176c28b85190a3a17a42e2854101c218240ac8109003625a42fe899584660e7c25840e18a12141c34884fd01c6038434286730816264e15084ec932309e413a860901c219ca4c6c50d0a121224245850708a20bd4176898b131a263e30a8081027d263623b85070a161a3c286868b0a121a4427e845505ea0bc420982a709da26242f482dd04ee09e428b862d0c12170c08784b1006a0e6c33f498b8a0e142c34785090d22115422884b707921a124c4c2a70826135427685d30bd617a24b4c45905ea0bcc03c80ca877f12dc1ea840b09aa0efc4b485d29307260c18049878a162616286846c9307163c2ad816a930315644a2c5af0b1900b601680028e7f116422a83268db7142c286846a8cbf104c09841298ece1bfc0e2873e8237141c176845105ea04fc30a87030e4e04a4399850708a20bd417882ed02361c9c09f86150cbe000c4a282610db625fe14e824a928b141c22a82f505e225140048685021e036430446db8ed61c0c28382f305da26043a1465f8e06141c22c82f505e60bb432f804d008e031c4bf81830bfa065402a81eb0c7d046e08885070a1a1a2c28486910db613f417982ed01a6046c30a8413054e04b42a5851d0bda13b423b847b0c7e07d40f8896d802619f602680028237141c099811b01be25b4304411b8a12141c34880030232046c33e86890f3f13743cf496d8e06141c22c82f505e60bc4176800700261b9c065897f0e8617f400e862d034a25b4107876b130307ac0e2863e8cbf1d7428382f305ce0134023876b0e32086c0fd865e92ff1c64283845905ea0bcc37380c9015e17f24bec78106f21e6a4bdc047024925e6023800292ef143428484888593106c08d813c823b0b2408e8152884b140c1e9842508851be61d386f892d7112c283896a92eb0b9c2258152823304640014973808202124b8c57704a51be61818326882b01040014331874610bc20a896f08b60cc41f1830c8def1bdc37c82f6882b105420b830c92df0e8c1c6496d830a06924b5c4a5072125a62f585ac8b4b0a942b8c40f08fe073c1a985710b6e1692377c6f10dde0bda4b3c23b055e05b40f547478e8e1d2417b49658262094c2a385d70af1258e157823b05ed1d2e3a5874d05ed24fe12e819302e91796195893f035d13fe2d785e489f313fc27c450f8a1e165a4b0c5eb0b8516ee2ef85ba92bf24fc196450f8a1e16ec24246b58a1a142428386b909321ad24aec45908a2000c005800506e5159e17982ed002e00440fa45118a22159a4adc1fb0361256601f894a8a2b14542b64957865e24fc0d8452d8bc214b22cdc5d10b351cc639880d10f15156e28a855a92ab1434284894e92a7143428482f305da0114008835f091207b404349519286158a2d3c5850b4d16ae2d785aa8b5316fc2d4494f86ba12224a6c79906f21dfa4a5c0110005252606d8726928f004c079494588aa114400980170795250e2ef85528a4b177c2924941927a0cba49fc56b127b16bc2cf493b869224e61968301126f165c2c2c5df0b0924d601f80028acf159c0d749338ba2159a498c4670ef524be0e4834d0c9115762f0855c925b143428382110949) (ReplayFast.packedGroup 6 0xa4239407180de01d44bb850b0a0e1ac428486b30a1a1abc27e845505ea0bc40298005001a0ffc37186d5021e11ec305864f07b209e403884d50c061774119839f017e147c29d406f80ea25dc28385090d661434357845505ea0bc4176801b022e0034087860b0286180c038806f0c9e186c23d872301ae098433a41438a16141c35882f505e2006c22a8117001a043c305827907b20044029825312ee1424359850d0d5e08cc1cf801f0286193c03d861b037219d425c80d70e4d06e6176807505e209820a1c4fd08f6050c25887730b8a0bf428c858d0baa144c26a8559097205a208bc01b05e20bcc03a850704a618bc0d2800112ee1424359850d0d5e116422882f505da07d4065864f0c0611ec09486ff00aa02bc30d8715027a083c0dc81170145094e28581871309073e002800282df19f409e4075930e142c286807508d5050e116847b054a073c25889610add01d60b7805302ca141c28486b30a1a1abc03a801b0066180c0ad8233073e02fc29985170ade050c33a816d0c9e11ec15281ce8287141c03a80350c1600cc301850b0d62142435984b90a3901d60b7800f0a0e142c35885090d66114417a82ed00ea12e425b86750d5605b40a180e90b25050e22c82f505e60224043803f019101d60b7800f00a6059428585070d621424359845908aa0bd417982f10286180c064803f00ea186c0438413054e05b433a827504a6034c06b859084a7055c4b2407582de25dc28385090d661434357807504a5050e4bb85070a121acc28686af028605b4129c64f08f61e420a1c50d0a0e1abc1cf823302b605bc02981650a161ac428486b309fa115417a82f10cea0a8413a851d0c16043c06982530aee15e428b85190a6615f42a380bb05be050c32f861a8287022c28382f5026625d431281430e651476283816f001e114417a82ed0a3a034c06b861b0b27105409d451d8a16141c35883d904ea142435982a102b6059412985770a2e147229fc45905ea0bcc01980ca82df25dc28585070d621424359850d0d5e114417a82ed0a7e19d44c3816d02de193c30d847b027e1e4407484b70d551646087860a82df141c29f867512ee1424359850d0d5e116417a82f302da05bc0d0864f0196038430145678a1a142c0cb846c8a7f25dc28585070d62142435984b90f220bb44bb82f30a0e143435785090d6611ec32781f10a161ac425c87030a1a142c283845905ea0bcc23681a1032e032c373875d0c06118405787970e320854252447585fa26040b343ff8a16141c35885090d660bc417684b9096e19d4355826101a603a4073861b0c16055c20982a702620f6413c8109078f15142f5853c8737019400141458a0e1424359845108960bb4173829f08061a5c26e86ac82370bcc17681f5008607b2070c127038211ec02a80890dfd0206004800280db143428585090a0e13f422a84510d221a2c34780810cfe0e6c1eb83c700da18240ac8279023618fc116847b0962171428c853f0b22038408481450635038607080530a0e01b430480810cfe116417a82f30036007c06585fc81c3141c286868b010219fc1cd850b0d1e1424348811b0c7e11ec27e822d0962171428c853f0b86145c2b780e10f2212e433982a500da182413c815907ae0bc417681cf02ca098406981048237141c1e3850b0d1e020407085090d220bcc17882ed023612e433983ff04c207b40fa80eb081f010c00143ff8a1a142c0b68474828b0be41ff411b8a0e142c347806d0c1209e4286868b010219fc1eb839b01c2142434884fd08b211443c884d508f21764340851b0b26046c18d840f05f20dca08dc50700da1824040867f0036007c4b485fc80db0f1c283850b0d1e020433f83d701c2142434884fd05e60bb42f6862d00da034c07380e30ce61854150827509aa05142e981f50a2e05944b8406d8a0e143434585090d220384316879108f21a042f683c708aa11441e58567000601b408d462d878e141c285868f0a121a4425c867301ce262a2f6c3c70a0e1434345850b0d1e0384284869108aa114417a82f105da18fc23d8791097219cc07383cb04c2043c0058535834205ca207c0530a0e1434345850b0d1e020433f83d7073613f413c84d50baa14640a281590a6a185403a85fd046602fa0a2c0530a0e1434345850b0d1e020433f83d70a121a4427e8989028a11e42fe80790d010f1e283850b0d1e020428486910d0a12dc1e3830b0022005408d43c78a12141c348850b0d1e1a1425b850d0d16020433f80e108b211441e3868106da0dcc022879108f601fc31f43c788f20bec3b9408181c2141c285868f0a1a1a2c2848691078e1a0423c80810d0a0e4e25b879081031164040801b0bda0c1c17c85070a1a1a2c1e38681072e14243488479081e13f417a82f30726014c1a985a30a2e170c25882330bfa256406443938a0e0f1c34080810036116417a82f301960e4c2fe45ed8102006c39f43c7878e03842f687908c47003400145ed81c2141c285868f0a121a4422c845508a212dc342830307960db41b985b3801a12b60228002878f0384283850d0d161424348845908a211ec31f83c706da0dcc022807f80fe000a0a2c5090a0e1a4415384130a1a1a2c1cf823302b6142c34784fd05ea13542e985d50a2e14642a285350b6604bc05d84430222051404589750c45)) (q (ReplayFast.packedGroup 6 0xe64097835102220ca438284030a4101b6283850d08b20bcc17a808d0196181401785170bd2151428486d1054e104c28586cf09fa1144236806d00aa015c32d814302da0dcc33b84770aed01b60ab85da805f1424283850d0da20a9c0ab808d0a161b3c22c845508a20bd4179853d016219dc017860d07b209e408381050036034c06c80cb0d76181400e801f0c621a9c036816502da196c02a83cb04560be4181806f073215c2036c2f105da0982017c08d0a0e142c286845905ea0bcc0368605019600bc018847280db141c285850d0d9e02d436183d3016219dc2e985b10a9e1424368841302ae023427e80e301360b6413b826f0c6201b407480f50216189c2148443029602dc05986dc8137174c283850d016219dc28586cf016a1b0c1e980e30afa142436882a702ae13f416f809b08fe1344264806d01ea189c15d82450d45026e2be81570a12141c28686d1054e13f42e9850b0d9e0f4c07182df0b62115417a82f105da043c04d800904c1026e00185070a16143436783d30a121b442098157011a13f422c844b0136189c21482c3088619b41cc839502861adc04f83330719026e286850708960bd407a806d056e0afc351866d01360472074c2f505e21154087801b0a0e142c28686cf07a616c429985090da2104c0ab84fd006a00ac353839d0886109405e84290d96022c313811f12e9038e046850d0a0e115417a82f105ba08bc11582270c62196c3368967036a038c087802b0005038e283850b0a1a1b3c27e847f09a902d6283850d016219dc2e9857d0a121b4415381570a161b3c27e80f701f2189c036826f05820b7c05a847f01ce157c35d40b58a0e143405886770a16115417a82f1021e02d40718605005e11ca071c08d0a1a141c117822b044e18c432d866d0056259c0da8002816b14342838031006a18141178630816315f42a7853d0a12141c28686d1054e055c046850b0d9e13f422c82f505e609d4071860d01d210f41e986c301ee03e4313806d05820b7c0a5808b018e181405a850d0a0e0b6c058814b01ee189a05ac5070a1a142c36780e907ae1a9c1e986c3087a14f4071860d04ea15f42a785090da20a9c0ab808d09fa03dc07c862700da0b0416f814b045e02d431880350db903a6283850d0a161b3c13a85090da212e42e984fd09a9038e13a815707b2035c082408d8a12141c28686d10a161b3c02980e30c1a05641ec8279011a19dc2ee82a500061424283850d0da2142c367808d0cee12e4034806b0cb612442e1806e811b0a9404685070a16143436780e30c1a09e417882ed0ace09840698003008201141c980e90d750e4e28485070a1a1b4428586cf09fa114422584b7077e1ccc3c483f5072503a6285850d011a141c2b382f105da098420580d30d9e038c306827907b2056402985090da203a41e3861c8a3f056428f440b8a12141c28686d10826102c30e80e90d750a96283850d01c61834007800d00221424283850d0da2142c367845508a20bc417682a48b2316443be45dd8c3a104c06b83c78af20f1c082457f8afe0b7a289c2f5007e144a046c60300061434284850705ea0bcc1738043007e01042f6821b12ea19b4313808d0c0a019c032806f092205143b385dd0eb1180e286850b05e60bc400780050bfb069423642a58796098435d82a50ced17b628485070a1a1b44228844b05da0b9c021803f0082011414f84030e361a8c2f5c4dd0d951776286850705e60b9c04581fb043619b22eac50d0a0e11644b584a88b8b1aec07486768a430fe4365447f8a12141c28686d10a161b3c25b84b90d76039c33b40e38276014c286850708a2112c17a8003008600fc020804501c625d430e86270b8a01b407c86c3085211fc290454383fe1d6a290c5090a0e143436882a70826055c17682e7025e150c290854d028e0aec14f86a28b8b1424283850d0da20a9c209815708a2112c16085c5025e150c290854d028e109c1c945c58a0e1434228844b08ff044c1c9c4030d9504ee22a82f505e20034002810e81c71424283850d0da2142c367845105ea0bb4020806b00d204ec03784910cb6038c23f83930d75170e23f8790866b1434283845908a20bd417982ed06de0cd4025804f06661b2c063813d12ea1adc302861d0c4e023c08987088b271d543b181fd0ef5164637383190ee9163602580028af30a9c09845778972264a28dc51b0a6d047e08f80028adf014400142fb8a12141c35e845908aa1dcc17d86a9064e1de40b784670eb1151e00a830c8a3f04241e381308a2701044ba41458a1a142428381450a261b4228ec05103e1046e08d80028a33142c28485070da61324363451388fa19720a2c50d0a0e05121ffc50d0a1611ca0a2c47908fe196a03ac50d0a16116422a832708d501be03a89770a0e143435785090d66051423d864f023601bc00142a589722522150c325061106e64c0816882df1434285819d08d905160a1806f12ee000c0218045008205143ca414380de01d44bb85070a121acc28686af08a20bd417982ed03ea193c23d81290286180c070816f0c35050e03a89770a1a141c35785090d660bb417981f50c9e11ec094806f08b20bd408bc0c700e30124001406f80ea25dc28385090d661434357850b08a20bd417982ed00de01c40fa864f08f61bfc3718007027e186c02a8603004e) (ReplayFast.packedGroup 6 0xc9403b85070a1200a4303815b003600c42db8539017a02fc03185c70b9217642a0850b0da613f41298633006a068430883d902121354069812e80c7014c01785090a0e13f422c8451095e12c4098847701ee1dc2018c5070a1200a430386db064a01dc0a1801b0a161b4c01784fd0ac2172c2578493023a05e40ce863304ee063a014c6db064a006c28485070a161b4c17a845905e600a40638033006218cc3088277020a018c032839b0cb9019628385090d6600bc28681c108fa124417d40638a0e142408286b30a161b4c1ec805308aa11441e580d30006018c032861f0cba1044151851e80ef006c28485070a161b4c01782f508b2115422882f3088210fc1cf83970c0e1acc0638033006201e403b80530c66184432e861f04ee0a8c28f80d9023d050e01785090a0e08c411986330066181a098c5090a0e1164225849306fe0e4435c411d88b2112c17982e7023904be28485070a161b4c22a845105e20bb413083cb025719ec25d86bc82371c2c28485070006046c32e87150396071c37480430e1d047e06983cb0d7904761c882210123142428386b9005e19c424d85090a0e1ae428686710952024438b41198b96045e2db8538820f08cc1cf80ba820b019c00140f7869e0dcc35940f584ee09e431980350c2103ae003800281cb039400140e982b6023c21580bb0a6214dc2f785c90a9a15240a482d7025502de00a80028167143428480b300dd02d62db854a80b31434284806f0922051402c408d8a1a141c25140598a0e0bcc17686ff03e201642f9805b0bf5016602b80590c2500be176808d08a20bd4283850d005e187409f80b7000e02d409e85090da2000c08c82c90d461e7c36540b7816a023438185070a1a116417982f5011a032c30280b508a20bb4017861d027a04fc22a86e7015e1c6402380b70c1a007c35380e9002a0c9a074c5070a1a0bd4046845105da00bc30e80e392f204f205bc08d0a0e1434017861d05da114417a813f01be000a05ac2ed011a114417a85070a1a00bc30e813f0a121b4428586cf096e12e42e240b38922051437f40b18e5a0d34376409b811e1c52036c2ed05e607ac286850900de12440a28128805f1424283850d0da20a9c2098157011a142c36784fd05e60bc4176802f0a2e15142f4806d013611dc2bb84ed09d619dc25b82610d76034c075812d022202c432d81eb00061424283850d0da211442258051036e02ca058c5090a0e1434368841302ae00bc28b854505e201b427e850b0d9e17a404d84770aee19dc17682a709da09840698579096e1aec07580b7011a116417a82f30382015430280c7016a000a04dc0b700da00bc28b8545011a1434283845908a20bcc17882ed05ce07d41b983710cb6038c07486ef038e1bd4028895d013602c435d83030d4d03a607185070a1a023417682f300da07d432d845108b202dc1b882f500aa07240e586050e72032c028895c81c7141c286808d05da0bcc03681f50cb6114422c80b706e20bd437f812900aa0144302895d019502de036808d0a1a141c17982ed00de02dc0fa865b028a016c37f40b780de01b401785170bd2151428485070a1a1b44153841302ae023428586cf09fa116417a82f305e20bb423b84910aee13b40f58677096e098435d80d301d6038c2bc406d8a12143405b806d091102ce35184030bd501b628685070a121b4428586cf054e00bc28b85e9082613f405b847709da12dc35d80b300da00240468303066a000a05bc0b300da002401785170b5a1424283850d0da2104c046850b0d9e116422882f305da02dc1b9837105f20c0c35d84b707aa0f0406c860d006a257428e8172816f00bc28b806d016602dc22a845101d2034c1e440e98a0e143428486d100da00bc28b806f001215142098157011a116417a82f305da15e402b805b0c0a196c063807103e1038e02b81170c0902de03780090bd21424283850d0da20a9c209808d0a161b3c27e82f305da1aec25b83d509da05140f880e3061a02da071c5ad0a8a104c0ab8579069e0f0205bc08d0a1a141c17982f105da0b9c06c860d0062000c302805100ae1bf41a486f6816b1424286808d08b21144025848b06e102ce03681a107fd01b601785170a8a1424283850d0da2104c0ab808d0a161b3c22c82f505e6032c30280b3097219dc05a857900aa196c0b683ff0a0e14340178517013601b435d40b58a1a141c04d86bb08b20bcc17a808d019618142d185450a121b44209845508a20bc406980b5021e0f2c30682f9060601bc02b8399016e0d4a059c50d0a0e00bc28b809b0d7617a42a285090da20a9c20984fd09d202cc03680b4816f051436e816d003a18c205ac5070a1a0bd4178845501a6043c30680d70cee1164179808d0196181435383ff016205b402a865a8167141c28685090da20a9c209815708a2112c096811108021e341fb86ca8137141c286845905e60bd404680cb0c0a17a42d685450a121b44153841302ae142c36784fd08a212dc1ea84ed08ee026c2bc83c100ae0be41b9814281371434283845505ea0bc406980d9013502c6283850d08b20bcc17a808d0196181428486d1054e104c0ab845505e204c436e80d3003e026e087860c80db141c286845905e60bd404680cb0c0a00bc28b85a30a8a142436882a70826055c228844b00da0be4181806f00ae))) (q (q (ReplayFast.packedGroup 6 0xf4408e879b022a035c14e8144831f117c3ad416d865e139427f859e82b3077c0de414b84d6083c0c240df88aa112c1e882f508a20ff41358185020604041078975009a0a7406f812282930a742004145823a1cc20a1c4670f0104fe0a6812101fe037e06f8002827705344bd4131860a0c9a097c005082904ae1da82fe823b24b408e846708ca1dfa08ec11d0ebd047e2d7852e823b118c3aa411b8b7e178a08ac1050f31041e17682e7053d03de08380f70ef5044e28685090cca11ec3334109821207ec10087688213150c3a6410786fa0dfc3bb41058ef60f3c3c540f786f61e1a017c50d0a1200bc36484db0d3d035e284850701ae02cc34e84d90d3503d62ef855302cd03a627984e481c70fe419740d78a12141c06b869881bf04ec17a845105da037a070c14d0205037e06f813e81bb15b4272857b0bcd036e28485070cd2199c26d84d912ad03660a680aa81af1afc26d86c08167137c26e801c81631e3c1bc8778813713cc283801d0cd6137433040898c72125c31b40818de607243ac40778652114417682f5027a01dc22c83710a1a142422582e7053e100c0588089010201f42ff86170d26038434a407d865201f41fc8078810314342848080811302c422c832908a20dc428481a90136198c26d808881630ca4228844b08061424058807d00f20fe403d40b186521144225840308b20dc4047808881370ca403e829100f10246380834d0f1d023e32084df0c91022619484510896100c22c83710e0a1cd43ca892f0392190408a862081031a7c30c86a101c2180203ec0b10e5d01ee32184db0cb101e6382834d0f2901b64af81ae80d7127c24d802e80d31414257405b883e13c202bc15f027d015611e81f08063002c1504029888a11241b8401f802605d200ec2ed05e2114422a82f50a0e1424014801d00aa012400f805b079600c402b86bd027e187c06e867b0102098202dc029003e015402480ea80af00a400f8055009200743938003001204ba02ac055006300c449a802880630074002800f001a00c202ac01d0a12141c17982ed003e0154004800703d604bc32e87430e0607143b5405588a2116400e805506de163401440558052007c284850705ea114417982ed0d6601540f8865d016601b402d800901c6187a02ac509003e143417982ed092207ac0d08986803f01d400ec02901161424283802f0a1a142c27e82f508b2115422882f305e20bb40348003007e011c024804b027a187c0ab806b0196181c119839f00ee11dc4ca85cb0b6e14e405e810700ae1acc02a801d021e184400f80d90d521be435e40558a0e1424228802900d2000c02382ed05ea00fc09e861f08b20bcc285850d0092012c03580cb0c0e00bc0ab808b09fa01dc23b89950b9616dc29c810700aa197402b86b308aa1b6c23686f912ce03ca03bc45908a20bcc17681f106e20162035c32508d500760148069000600fc37587270a12141c228804705da0bd409e861f0092142c369845908aa0bcc17880cb021e1b7c3038611003a007c02b80550c661aa4359865d0df2259c09540698a12141c28586d305ea116422a845105e60bc4176800b0022005c00a813f01960984087861f0c0e19ec30880d70e4e1b7c25d801f0d7a0c1c3544065802e000a031c00d082900d613581028063142428382f508aa114417882ed04c2043c09783cb0cf6184439380db0d7900a6286850b005200d4235402980c60bcc17385070a12116417a80290192181c22583910122087c35c80310a1a000c0da804d02a6122c315808f023500d628685070a12116417982f50052032430380630a1601942368035005e0e7c11986d309fa115422582ed0926175449684af02fa07ac2e386910cba1724137806d0bb21be435e83d509a60f4428c406585e600a4286850b05e217f2031c0310a0e142422c82f305ea00a406486070a1a112c1738567023a175410d84a30ade0e32018c0290062005403a4031806a141c284845905e60bd401480c90c0e115422882f105da043c09f86110c3e01a400b80310dd61b7c0578706806b00a4284850705ea112c17380350c56054c28984150c46019201ac035001a12b401a80d30a12141c031861f00a600bc22c82f305ea00a40648607073e08cc228844b071a1ae407481110226100c36640358a12141c031861f00a6116417982f500520324303850b0da600bc22a844b05e2043c308806500d20be403586a900ee007431980350e0e1c7c04781310d72119c392838d0e3a24b42b3895280ef00a4283850908b20bcc17a80c90c0e018c30f806908aa00bc28586d300a60bc4087861105f201ac35480650a1a1b7c01a846c80d70f641cf823302b6007c05f831b0a76160c2ca40698a0e142417a82f108aa043c308845908a20c9c1e586a90d7a007c06c86de80cb1424283845908aa00440078327025e164435440638a12141c22a845100d218ac03180030022003403240698a12141c17a845508a2112c17381530a261054311801100cb01f403d83cb00ca1972031c5070a12116417982f500520324303802f0a1a112c022806900d60e3432e84910d661ae423e809a806b034c284850705e20bb430f80d901ae1af433d830304c205b404440318a12141c17a845105e20bb4069813f04c2187c06b867a80531424283850b0da61b6c07a86db0286) (ReplayFast.packedGroup 6 0xd140af80b3093e110c0d6415f836206bc111815f038e1692128c02d01be117c3b441fd88ce037a08bc50d0a12199c06ac39308f2199205dc1a703fa12c2011c0bb0a161434236818709da05bc37085670e7a11ac18a80c50f0a00b43b281c702ce1554107802305da0bcc0f6807505e20c1c00a872104c21e2412880d50c7902ee276816f0dc2159c39e850d0a1611ac18a846d030e03143c2802d0eca071c0b38555041e008405d82fb0dfa02bc3898003008e045a17dc4ed02de1b842b3873d0a1a142c235831508da061c0628785005a1d940e381670aaa083c01080ad05da0bcc0f68973022f1cb40688782817713b40b786e10ace1cf4286850b08d60c542368187018a1e140168765038e059c2aa820f0042155c117893308b211441a083710906014c1cf8233071e124c03485cb022e02ec04582fb0ba90e3e27680c508b211441b885670e7a1e140168765038e0bb417981ed00ea1e1c4ac838e89f7071c18140c1808e0302278c45908aa00cc29f84ef92b20c9a092c04d024913b63bb84670ead13ae1fc829112ad13a6026829d0379139617982f105da0b9c272834d0dee0d24272c0c50ee60d2c37f4475869211d21c7c45908960bcc173838f043e022201fc005007d137e0b384dd865624f42ac44d98e7a0de439d44d7808204cc04344d588c61d12269c22f0905134602881bc8993069c062849f05221cbc0e38728897701440df44b9808a0d7c19d44b788be1de225ac1d7001e05ca258c1090e2d127e06282f305e20bb417387950e8e071c3b741298252127c39c81c90de1127e0e381cb0de90c16004819502e5031606283150db50316062850d0a16142417982ed05ce127c235802d091612241b4830503d6159c10e821b011a027c00144af84a205a224fc50d0a16142422c845508da11ac0c38075064e06844bb848b0682070424f84750e6e119c39d449f80ea1dc4233874e87270e4c19540f581ea1da224dc50d0a0e0bcc173821d04360e1c25140dd81ba06c224bc11b0ad112461da83b088d3059c2ac84690aad11fe49e832c88fb00cc0644473928215aa234c93d12660cbc05981ae887f11743ce40f58ede13cc3b640d7853a06fa054c0fb0151031623980c50ef6035c016850d0a120bcc176856701ea07ac24540f588e6031421f80f501ee1c5c4ac807481eb031423985670e8201d421f87870a1614342368187005a142417982ed01ea11a40f540f5805a1da4286850909220d041b4832b0e02165c0e280f488e710fc22c80c508960e2c01682f305da11cc23e856703d6022422f80df0e76071437d447d88be11843aa411586fa0de438840db805a0bcc17882ed05ce0a8406d84670e95036e0fe80db022907f60ff81fd0e190a8606f82a101b61e02239c46108e6117c3aa44738a1a142403a846986d21222044c50d0a0e110c044863a888701ac28685070ca2126432a4441808a0d8c19d443f92aa00b4286850b0a12116422a82f305da11ac245848908da0c9c1b181a103d503162868507094900f600080c7018a090401e443d802e0c22215c2b303e105261688148885302ac05284258472032a137c26f0b41107e07e83e1021d0e5e0cb839688270abc11a82f688230d341a487dc847f08fc0ac440b86f60caa1ffc0cf10a10f8e067883080bf072402f43d9832e06021c9c3930b410dfe192837e87af05f418143d58502054a1e9c5110aad0f3e14481528797118c45941a38346054a1e3c46308ca22f21e0c01106110efe0cd826703050e76068885e8333082c0cc81808737071c1ccc26b06050e5e1358182872b047c2b543938a2a06b21c8c18902cd0dfe005830a80ff01fc101437388c60dbe22e88c084ef09dc0aa435383f606b20aec16102ba03fa1a8c047066b0534051425f84be05da199c34d063702bc02f4303830a060c0fb818705e90bee0fb81ac85eb06b416fc95102cd0b0e2ac856b05850b76135818485b7071c1a482d706550b662c4822f09090b5e2cb85a112860b2628a82c382ce06b40c381f703010b06020894a857f0aac0f842bb81a2218a15bc01706190a9e068885c854b169c1804123808204cc09142a3869a0caa03bc1a700ed0a86016859284f30a0c4b1412d82ae04b205fc15b017d02ee0ad80ba84ef16dc2a8426f8af614aa129c5af0a5109162e4857483eb175c0fa42318b7e173a117c5d10b7908ae2e88526841f178429142018bbe17320fac5b908d106de2da844282ab160416f414782aa051a05ec15b0179016e284805a836b0f8c37c41a9802624fa0afc06b0d69032e0b180ca818b058c06240c382c6030a064c1630191031e0b180c6827b057c09e41598a1a12d2087c161021d054e28584d6829305740a941458a0e13ea09fc50909e104c628484ee823b010c0ac40df805a1d8a060c14d014900fe01f80c10109036602380d880eb05bc03a40d788ce1d6a03fc5c10bde15ca016c02d023a1dec22e877e805b035c2b3844b08b20474016839108a20bcc17680df00a20cec19f8401053a06f4098807f03e904c6286850b08b211541ae846b02de0c9a06bc02d023a0b9c1798221089611641c8845101ae014419f8149037d00b606b804908aa112c1e8850d0a1611440168049053a04fa016c401067a261c001846b08b211540168130822b119c3b040d788be114422583fd08aa)) (q (ReplayFast.packedGroup 6 0xb340be821a8373011419e41ab828a065625984a4831f0e1c19f416f808a0d8c19e4163842206020b0c1c502cd039e14280e707ce043a0afc35d0679051e10a81be82870ad411a81ea82530cf41d0833e80db07241a6806c81e70ecc0794119853a134208bc43b028903e61da80f909210456141827b0305044e00781e702ed042612d801e80af048420d8056820f040c07e83e107a104160f782eb03e501a6119839f00d103ee0f281e1005903e62d382fe81ef0e1c19d40f584da061206fc19500120f640ba830501b7060c166827b0039035613f818281930e9406540b3832e0a040c1407783ae06ec0de80770165031616982cb097502f621c82cf028902ee21b81488167003c0eb84b5016605dc1548237005902ce0eb800f096a0a0c0bb40b184320612056c41d005d02a60b982af02e9027e0cb8182813b014419d409b850e03f2048c37d065d023e02884bb030206ec162827d011b08ec155802c81130ef417f4085832e11c201bc16302c200240ca803681070d04180408189161234158807d884604fa03dc3dd07d6040203cc369078101de02181bb058e06f203ac4b3094d01be0438083047a0322035c4b30919007600e841280cb00741984059803a09e2017c01d08b500b600e82f68047074c0dd401d805a01ac017802d05da0bcc06280230a1a141c00e84a50936159c0f6808d070e142c235846d00b201d403284c90252013c1af8011010900be2868023005a141c00e84a50936159c017850d0a0e00742528023005a126c28583d708d9019606280650ef2118c3c94065805a0194035c0df08c61db2032c50d0a0e007425281f70a1611b40c38065038e0b7c0d540658a1a008c0168507003a129424d8567005f135439d401d805e01ac00e8065087e00bc035801d00ca031427384b680cb0314032878e80d701ac3cc84c100d61e5c037806b0f3203143c7802f0a16142427386a5049201da037c02f00d61e6427a84f7005a03d4285850909b60a3c14884c100de01de266868c80df1e64016850b0a12091c33c806f020a1b12037c6d90a16142427e82f305ce03ec07c826b0c52183c10e875b028e09cc33781f904ed01ae01784f308be1dfa032c4e70f2d016622c82f308f900fe0278002806706e417f402f8f0200b43b7850d0a16141c233845f0ec21e6c23685670e92127c1eb84a4804700fc0198059005a008c228844b00ca041c201806b03ee119c06285090ef2037c3c0872b05220fe435081b1005e15ac23c847e80d71144225803f006601942018059005a041c22c8179004601bc249838b00d6119c150406b892601ac4be809b129901be02c850d0a0e01bc1ba84a9126101be02c80c500ee01bc233877880ef050c02c406f8046016401f803300ca07f4228844b080600b4083850908ce1cac14883f90d4200bc23d84790bc900fe02c8179005a008c286850708b2112c17982e7071a086c254807700f2036c3b44033805a0bb417980c503da01640bc80230a1a142c22c845105e2022c03d846d08d600cc0d2801b064a0db401f84e5025218d42fb806f0c9608a424c839f00d2046405e407b80b2008c03d80c50a1a142c2368467030e1de406f873b0f02071c234407b80b205e4179802d05ce0874286850706ea128a019c50d0a160bcc178846d08d600cc0d24079805a05e417982e70436031428685090176119c33286670ef211ec06a40778046045407b871680cb011c286850b08b21154236846b03420194193405980b20204285850d08da061c22c844b01120e341ba8023018a1d842b380750e92256403c84de80b30204286850b08d611b422c844b01120e341c5802d018a0bcc17680770ace01d410c84f103da25641a880c508b211441b880230a12112c17682e7053e100c09e8059011e01f403d40778a1a142c235846d08b2112c044838d005a008c062845505e60bc417682e70e9602440d084f1064e256400b800303e2027404f804700ed020622c844b01120e340168023018a0bcc17882ed05ce02a43a580810122003c49a40a9805a03142b3807512b204a2044c02d00460314286850b08b2115417982f105da0b9c236846b01121d2c04881a1064e02a404089590eaa03143ac802d05e60b9c10d870d0baa0dec0848112815302243aa80c50eb20b9c17882ed05e600b43a580230152086c38685d506f6042408b40a98112008c062875901520d34379850b0a1a11b417382f105da0bcc016874b0122068422c846b08aa13ba054c0890eaa143417382f105da0bcc016874b0a0e02a40fb84a9031d02a6011839306f202343ad4091818a1d64286850b08d60c54236818705e60bc439b81a5038e0c9423a874e8113023401682ed05e603142b381ed0a1a142c236802304a202cc058809109b2071c1eb8088812302cc07b80c5004602c4286850b08d60c540b7856700ea094401682ed05e607b4236818708b211443bd86e50e821c5c1bb81c702ce0c0c2aa855702fa083c4998021035a06bc0568959044e0ae410180a906e20244122864700de19342f884c309f102ce286850b0ace0944011802d05da0bcc06281ed08da061c28480b30f1e1d040e386510ca6059c23c84dc8167008c12880c5096e01d417c85670a1614342368187005a02cc2ab845f0e76071c0b340b385da0bcc06281ed1266166c195832f069a) (ReplayFast.packedGroup 6 0x73e02181ce887f118c206443b88c621a20f0c1e1049510de1a0806a871b0e34441443588be221a219c46310bd08be24b822e88570da42a3400b8016000a09cc1cb0272059a210c0cf10410f3e146824a861700541858305059e0f0c1e743df859e068c18243bb8102092a1c6c46310e90406080887d08ce219a080c46508c6218a05ec195017a01d205dc0fd01760402191c26b060d0c7e167838d03e1097e12d841904bd0afe440846310e50ad6191831e8483231422f88ce83d7119c429415f90fa24641fb89088197200c1bd888080e7253c0af848d056a07aa013c241075601cc01380ca847708ec15f4361802212b218fc31f005d0cde2168433066d0916025824486af033442a42a586c20d5c0174135876a0a942484121826a1f140908804873307141cc42c9838a156c164439582a60a2c1ef40ab809603dc0c78387082e0364055815108010db61b687e508c61f7a1b6c46708ca1fca102c205052600b219ec0d10fa9029621980a48047008c0164317863204aa17fc3bb062e0bfa156c5010a0612f2002c005095909f616382ac82fb09f40be412982520cf41b0802e85d30d7c07b4243872a025206ac28701a908de121846a82fb08dc0be81a4829f11240a7409985d20262166c29306d9031e20b80c6808b09ac08040398b1a000c01c80450079082616882cd01f904d621581c5038e1f22090c1c50396203a051c433086a128a04dc26b008e053404d80fd0242039414d802d0842082412080a281cb03941254121826a0a54090442b8f860724403442386960f9a1d0c2a3069a02bc2cb852500bd02260448981095d06a600981a882e7068419281728703042c1c040f38a4a16140308301024e03ca199c1cb06650e060008038802f005c06d42d9802a00fa12ac34f03960b64180424587020cea0d4c1a904d6096c122401d84aa0072033c19d00cd05262188149080207bc02580a1082e0cea0a4c4310291095e132825704950aa6163808c827b0aa409e40c7885e0e8401740ad87d2054a04cc4330159019e0c08325001600c401d83ab0006026403380c6884308240bf441d846e0694171821a883707140d6441984d20a64125425f8026097c0ba8177047600b2209c1490205103622e887885fb218c231886685d7166c1974251928a24f412882fc80b3092c02c81bc85c30a1c0d2423985c20bac10f40c78472031a169c2d30289050e244814309190ab6156802c88130c8418543ed801a24d2145c3ed0516054a203c409080e23640e587e6881322743ec81c91131101e0e381c50fd909160bb81750496091404644058966128a1d1c3e9074600ba1efc3df0201100e1f9888287eb0e9c185415588ce2372096c1c50fc102d60aa80b502590fae0a6812084470c641bd822284f30a5c13c40ff821603fa06ec29101b90ba61d0828f863a0c22141c1c5063503b6174828301d905760ae828e840f057410340ad82ba02b21d3c15d074d04f60ae813c872705741c943a582ba0e9206dc15d01b501de0ae807683d305740f440fb82ba03ea046c15d0119023e0ae808e803b057400e406582ba019202cc15d00b100be0ae802e805b057401643e7876a24e20c7c04b031d05ce00b8173087a121c237414f808e053c21443dd80161632196c3f306590f6e004853481ef012c07b43d3838a0f4c0b043d9894212321ebc21103750cae2d0832a87ab103420483b0879300542b7415d88ae11341e8815c80670ed401943c188e606b21dbc95106a50e9e1e183c5005d0a7e165829e8727004c1c943a587160614168802c873f0d2c49c4393803e02340bb438f87ca054a1c6c3e907a90e2e0c1823703090de60cb801e86ef0b8c170826085bf0ddc43982df11f10dde13d890b07f221d213dc3f507e621fa123c23b0855085e21083c8827b09ec12340f1842e03d2076c0ed01e2108409e42078426081a1b9c051053208340df4371802e05d213cc04d04f204821b6c1d5037906460c882050301016e259848d09120ad402d436b86960cb21a8c3f309c102b6185830907b602b21a2c26302f50ce60d08108855f0e8c15742ed88ce0bb212fc01304bd0cc60fb8094862b05040904207840e00b211fc3ad047d0c1e0ce818280ef010c03b4305896611aa17dc45d11fd0bde1a788cc848711c4121815885e7051c17688c485e3243c22e890c85db1184232891285cf206c22f881e85bf0fdc48042d583820c0a167c4b308dd0b161a587e08587065c0b942b388321222158c86d08ba21aa12fc1d504bd0abe2278449074e100419c42a183ae05da06dc3d9032e05d406d8172851f045400e4285838e06b2133c26706010a060e481ae84ff07141814279856606f2139c3b704e509de45681cb0fb509ce1da884284db071c161408986320222133c4d30b1103be09980ee845f139c2714139890a08bc2ab4033863200ca043c00d06d604e40434251861e0caa123c2c50059026e133809b0305091616381848467118c40841e983d2078c016422988be118c40f422786320bfa111c2ff126e0cba10ec4631015080e1f9893a83fb0344400408f811e06120fcc00d09ad049614e812481af013406b414788ca0dca08bc049028d037e16a8116806f00dc06f41f382e600040de41f1896611b20f7c407088a10120f6c20b030907ae20c813e83c30ab409f41d3846e)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c44282d910ad035606880cf08c6043a04dc06501cd009e061806f01aa118c173809b004e0344021837b08be041c1f980cf065e216400a8415046e0b5a06ac06f01aa0344067845f110e0b6442c410f90da0b6442240d588c601ba061c32700de014405b80cf01a2118c07e882480df01bc40980c301aa2034135830309f607040e2881700d60da43e340d5902a030c10880d703f9030e40c845d103501be03780c311da09ac22588d7060613ec0e081c5120601ac1b487ea818701bc061826b01e20efc225819911aa00b406884fb060621bc47781c1052a12cc1dd40c384d603c41df844b03320e5401680c301aa0c0c0e0810f096601ac040848b06ce0782087c143080d0356067883b04b20352061c183030e06140fb819900ce019406180e7080e059c2ab8933035a23743d987e7015e101c08285f9098e17d2073c35d026502f60e980bc81ab092c14a843281270a542214091899a1304343406f82ba035403788f111b6019c13583bf09f606141c58303121a08e410f81c5074a082416387ef006a0f84087824b01ce10aa037c09301aa085c17d83f306fa117404888dd127a09ac0ff83c104da071417887f311e605b4183806f008503560ae80d501eb09ac1df81850716055c07a80cf0496096442740d58656019c02cc26b077e06141c58183041a055c07a80590496013412c80d481270574047809300ce09ac1df8361030a0e2c11c821f074a082401a83e1021e0f4400a8337007e0d74203830301a20ac2195c45d11e50c9e1698432811f0dcc028808f04d60efc0c1815700b104ce09982a2802300441b4805b0619082e10580bd03d901e61df807881e703cc2cb42dd8f4e16cc3d142c988c61fa2157c36300d503560c280bb01aa043c22383e108250a8e05e818485230fcc1b581c505ad09be151826f0665085e48c845d122907a62d98822828703441608042826712cc0a1407983d201aa037c011008201e41b4806f06420c34099821683eb07d42bf412788aa010a049c8f308ba23c202ec093024e0172083c10712310a1622e88da846f07143fc416f9142117444f414f88be118c47b40e988c6238a070c46311e90336164834b0655026e22f808788c6239a013c45f08c62472012c14b019a026c0708027008600940438285029e0fb41488255120a1fac16f80e91211033607080870199009e070858d004e09540aec90508ba2422070c0e10136163401380d102ba10fc21a415d881a21f2074c1af092e03a204dc09b0049053e12a890a819b109444d40a5885e053a012c02502ba0294066804282bb0094052815d0086118c1ab415d804a038621980a5808e038413580a512f1041e22f892a814f071c3fb40a1819e214a03dc0d110f90096012858d004e012c1df80a104d60c1c0c283950032057403d823702de11040a48385020d01ee03d82ae814300944ac83dd04d6061405383850142041a012c04b0b1a09ac0a6802501c10956231821988be24920bac17508dd009e02583870432009c07b418189ce0952053c04b067e0cec20b840108620b72013c0a7004e060218ac2dd08010abe157832685bb012c224838508510b4e026829d04d60b740c1820d00b1049e0938314848b0b4c06c415d86b20912086c011081d03f61b9826b01ae04640ae897e81eb0efc07a40c788c62252052c14d004b03f4081810d004a02941e840c18756031c060442588be118c45240e18136038220fc463114509861df826b01c206141c58239043e098414d824a81c30efc135814d083e0382202c0cf10510fe6026800a868b095c1034023840e008a169c42501810b160ef806a825f04bc02141af838a06ba07ac02d041a03d2150c411058905b614883f908a205b2036c29100d90a1e00782a084bb01d41698404848f15741a24175815a11b2092c94702ea091c0bb401f84ba007a02bc29d009a25b409282cd00ad0816273834d090101ce1ae807281db0a1c0764157841a081205ac1570169115602680b688a31274275444f808e002a226c9790865111614581f08877119c0584437838a0d2c4c1443381a2010a037c07906d20c74037438d808202da1c0c0cf1075074e0e9831e86bf033c41e430988ca23fa155c4650f79033606880cd10950a16470845f11ad09f623388d684f700544bc422388c21eea01cc015064a042c0188355007106ee02788688373034444d4101870203aa065c1fb05090196008835f097206e40328308816311944844049809208540dd40438196010c08080b100ce0efc135818503060e2c1068205017600b402c824b01ce000412c8409021d032e080814b0163040415f838d044621b443e888b07e6117c44382bf04d603c40c2838b016207dc06580bb019e255c06a8825051a1112111c101086610ec1118463019e208a111c46304d606141c5845d10f203c405880bb01aa00b412c84fb049621dc155827d027f12cc245408784d602c2021c38d0086021c08ec46310e1021e08082bf08c6222c1f980cf08be2094443826b030a02c4444880301760ed408582230f51010e1c68101057e217c437843704f6113413d887b07ce0d041a580cf0fa6208c02181df023a021c2478293027d10de13d8437089b21dc1a483e710f510de434827b10fa09ac181887b038211741f3843710f1112e10882dc888b00b4221c2590495) (ReplayFast.packedGroup 6 0x158c4a183910f79029e068812e8057005401540a386ca0a3a00fc01f04b601ec0bb824b04d203ea036c01f002a096c0bb81e501f609a412582c700f60a7c0ca82ec806700cc21e82b7063a0e9a02cc46508ce243a017c05909660c2c18e8325064200bc051838902a2129c081817d063d0196032809500da00542c680a680db01b400a896d04b60dc414380ed04bd01b60378179002a029c4bc83ed08ca119c046836d02be21f403688fe814f1194233881a80f7096c14d807a812b005400c858d012902860bc84650022228204dc9790085025604a804308ce06e204ac27b0031024e00a835b06aa0ad41fa4065811600640328091803e097a032c065011b11940aa406f88ca119c48c4065811a07ec0d3808b08ee005412d810902ee061c0e08465035a15942ae817b04c6092c146823b00f6019414d8921123e246c15f83f700dd023623381fb002a096c0bb83710382061c0d684610aca15ac232855d127a05ec131824b011a0a3412d801f00f60aa414d82cb01220dd4255888701a22492048c95701c6100a046c4651231022617c82a0810f114c0604083800a107203dc01f072501e61748064801b00340774073804a224200fc19f003d0096012800480830ed449d40198082001400c888e80df08bc4ad405986ce0f142a3404581a2049a020c01908ca228201ac383096607c416783e907460a941598128806700541aa835b00570e9c204802e80030d74259805b00e60004186402780ea06541c180c502890066002801188ce031a002c011000a226c002841f002300140138011000a006401380cf012620aa013c019004e118c00280930809009e002846307390066002842502dd00460688860800b006400280331039001600c80050022009c0198041123609ac2258183030a238c0c381f7006a0c0c0158923038224f403583410815010601980270032086201ac37b05b500ce23180278032242400c80050022242c135845d120a112c0c1818511ae061c0fb83030056241c0e281c7128a1fac481802700c6212c1de80830081009e0fb804303de0b7c05d80dd0516024200cc027003200142318229019e1ffc04984328033009c002803500220164068804306f6033c00c826b03060c0c0668185030e070c0fb8045006600ac08f8945127a094404a809705fe0cbc1a3834302b602fc21383f30a361e840db4059804e117c00c800500b2112c06880cf0086024c4224059864e239a01ac035004e0064002801104d6060c0c28187033a07dc48f80330f7d00d600c8005064e237a013c011000a006401380351232034414880430fe6018c05040458ff6018c42d403580320162013c019000a23fa00cc4630022001400c802700de10cc1358183030a0c0c0c381f7038207140e3802b128a16ac03c83b506020d0403d83f309220f3426284cb099e011401a828b01be1a3a03dc06b122101e63f8806307fd01be13580f103da0c0c0e081c7077e23ec068802d0966039c0214041817a0b54035402b8ab215ac0b4807b0361009e0028027003200ac068804300220104067809301e20ed442383f304060f9c1cf8841068201e43e74041819e024c421402b800a009c00c843301260d7a00cc011000a0064068804308ba23f448a82910fde0104015800280b3009c46e401986460062013c005064d006602c8284800b009c00c8011010e023404d806f000a09ac13f87f480df069c05380bd0f82249c0c1806f030e022442a409b88c602360438027003209ac1818185038207140e387eb120611041b183d8810f0064013808711c601441b9821107ae026c25d817f03360232043c019004e118c043409b8422092425d40878896235a013c01904aa0064013890880df0c0c2d98106804f006422e890480330064013801100de118c04380cf04d606140c1830303ee061c0e28033060e0b72019c31700661624126893301a9021e06880cf10b6024c444406f8032009c008806f08c6112c068886d04d6060c0c3830701261ed4044884480df112c23188e88033009c008806f01a2033c17c826b060607040e281c7010e00fc04d801b012621341578018813709ac04983070f49021e0f487d280f709341e7406f804e112c06880cf10d2024c41d402780f601bc22f80cf08c62164135802680f701bc03d808701a203f4231888680f7117c037c06f04d601ec0d3838b030a0c0c10f81c5058e1fcc12585b306ed01ee46e82d300f501be037845d01a221e4027803f005709ac0d3838b030a060c10f8209058e00ac072826080df117407a88da804f0c0c2d982368023004403780e1002201bc013809b0186024e13580f1077e024a061c0d10239026e06784631091009e008814f00dd004603780270136030c22580e908c609ac1818011020f07143fa40d5879e06c2061c06f004e026c22580e908c6029e1cd8922813701bc12a802780ce01bc06180270136029c11980d50022118c1cc87ca81ab08cc219826b0582048418140a780de030c013809b01aa029c06880430966082c13580f1077e0c0c01681c101cf0a541dd40a781aa026c23180d1008609ac1608303038a029a06ac09b01aa004423188df0f6a23ac3f4837b07e602bc19785990a5a0cc415140d58136118c46f87b511ca0dec068826f00860b0416440938332024c016409b8136035406880cf08c6)) (q (ReplayFast.packedGroup 6 0x75c0ef889280ff018c1b6402d805a023c073402d811e00b203bc19300fd00b6016829d00dd00b6016806f81a20bf2016c0a700ee01a41da80510106134425d8235038201bc04a80ad012e05ac126841904960884132802d0196076c45f818106d9025e05380ad01ba01a40678077076a12ec0fb85550ab214b44a28301068202741ba8097028209e44188345009502b603a804a814f01dc03483b50106134425d823500de025402584630426029c01682570159029e0ed81dd0fca06044664077809e014405b83e3019e02d2037c06f07c625b4036406f88c601dc03740a38fbe0d3c45f4095803201d407440838106231a00fc013003d00f6031803c80ef01dc053408388c6234a03dc1a501060b94060405b911a22e406688b500c61f74208806903960cb4273850e809f0f2c45b403b85c60bbc10d80c0806b016c0da8305059e0a241c74027917a009c45480f500fa22ec029804b096601ec44780d110c6013c05f8095014600d405e818707a60a3401d824a80f7033c068883100f6218a03ec045118d009e07b88bd118e011445d80510096008c03e80270366033c12b883081ef22f407ac3b5118503ce03182ba81e322f4077c0d110c6018c1f140ed86de2312075c00f03ce0b0a05cc7b1018a233a05ac463106d01fe059846c80970bb40254061802a096c092402180420ebc03f83b50602162c11882ad0222034c05c8007007e035402283f1112e22c4180858f0ab61624499822b038a06bc0b08437083601841128271049e0ae405a40b9822203ac23180b881d70ed4180858b04620ab42d4858f0ab61624499822b0f5a22a444781c5035e05840b581ad00c206340c5824f05720f5405a40b9876a0c042c4822b0172234c1f980d480ff0ed4009833900fe23143d888af08be017c00f88cc80430ed41f3813501aa013c07583010b1208ac02980210172051c23180870f5a22a4447828301b902e602988c50f6222bc008845f038a233c18d808701b9008602780eb0602161c10780130b1a037403f88c50f620c440578021030e042203fc01308ba118c3d688a900be007c45f406991a2118c461404984ee071c096404780920854023405f8392099c1808589045624cc02f831b035a0a0405c8069057201fa074c425111d039e1e388ca81cb22a423188ae81c7054c04240e1832604540b840df832e058a04fc197032207640f9809f027a05c206ec21d101103262108864808f011c064823d066901762aa85590a5a094c02e40d59192118c45d40cd819e20ba064c0d901920cd2011c023019706f40df81dd040d01f6268829300f9031e06788bc810303440dd80808053065c0f880b3005103161bf8325060a0f941ef40c38296001203ec13f00fa01aa060c02f035502fe1c1804f07f60cfa056c0cf106d02ae003803e8103033c075883a80470a4c14c802280eb0854055406f81a2219a036c2bb1179012e0a38240801b0284233800d0876033c02585b300d9012e06780d1009607ec036846502f20db443e80bf009e062407580748097033c232817900da0bcc40d804b01d60202006c0ad08ce000c23280c100aa02c4068804300de245c1da80cf00aa05e41f9820307ce0d04061801b00b201b417681f900b6078c00682e10889030e02c807500da0bb4085805b001903060bc846506da000c03780a9921202a448b40bf838a0bd205dc04701d502b60328467000201b423280cf1211028602a80a080eb119423387bc80af211406788e2803b015c03a801d09d102a61f98422814f014416680570232007606b81d105a200b400e826512fd0296067806c8103021c0c780f70156105c0a4831480db11940f540558876119c03680cf08ca214a01dc967010100260b9800903420f6c19280a900aa00ea043c38701ee063c0438244812b013c04a833e81470e1c12e409587f6097203dc013007d01b6048806c80eb01340ea8297037901b621d806d011a119c232801304b6163440d810903f603440bb818710fa070403d83530496091c2b2406d80ea01b421d8003012a11942338916812b096c089809507e6010402c409588ca096c0898929008203441f7888b00f6048a03ac43b00ea000c0368095014611943fd40a387e6004c02084650fee007c19e409588ca1ff203ac00300da004c12d817703820d2c03783f301e60daa036c00100cb119c23288f2808b0fcc1cf403d8276011c0a683eb026e0ff421680ff014900a616780ad03e100060008091005100e602880ea805300a41e48000805f01d421c81948053119c0588045000300a403680008007119c18440018052000c00082ec8007023423380b1002a00a40518039005e0c9400a80030216040401e844f086500be01480950072005401782230312034423080430fde25e40e28161076e2062017c02f055605e40c4846506da206c0e283b702c100e61c68432805300a40b2806500b100a60468059012a00a42338465014e00e43de40a7838e00541c885571266032c2c6881a805700542264029811a029c05d832500620dfc01483c3078a00ac1d4846f034611aa05dc0a7012a005423380bb089a1fac3db8903121623e4483834d0312139c09c40bb88ce025405d8407102e0edc20383910f71029e2328467017e029c48440bf87da119c232890f0177119c232881b012a071c23384650196) (ReplayFast.packedGroup 5 0x2fc037402b8002010c00a80d1007e0bf2011c00100461ec423187ac8047071402180010046118c01580dd028e00d418d85250b2e0cb4041403580020d041a68547006a22fa015c32902ca00aa011c32902ca010c00080150046113406e40238652001400082f901a6022c05788c500460dec0fb82430835010e00080e6800b011c00280630002014c03c804d0085014e02380050095013606880e6808f005406d800100c601bc073403b81a600ec00080470002013201dc03b08ce235201dc03b107200bc453403b8076014c4168025108609cc42383f3008a01043e780eb1081014e023804d804a0392023c25b06f2039201dc83f04fa22ac017c1a9004900164ac8004805b12cc01d807b02e9008e06e80d506f6118c3d880ad116e20dc025802f04ba25bc185401d8032209c05d87aa8017002c011809f008e0074011800b032e027c0c88175005a056200ec01d01c1011e01180df001500b622983ad01c5008e061800a803b01dc059823f0109002e073800b00460a9c00580d101220322005c02d0046002c02380530039011e02980e90032113c023402d80460134016888c809b033c016896d105d00b601680d5001601a403884228017033c01180690016013408680230fae25b43e6400b801600b406a80970682023c044845f00d6016a044c3490112018c4194097805a03541f3807187e6020a02dc7e300c620d2026c82f00c61f72011c00b005a03540b2802306ea0dec06e80d10086036410a804a8047002c01680d500d2020c04b809d02ca0344021800b08c6033c02d804b009a0a740118257106d016e0678165005a035402d800b08c6029c05a80dd00e2005441b40b58016118c01680d5015b2334137836c814f018c41b409d87e60ed418c822701f2162418982ea812f00b406a808307e601a404b809d0082108c3d781cf0fc102760168165086605940058463005a035402d83f90f61025e01680d501060fcc034800b012e03741bd8463065e165c2ce85850b52012c04e87b1018a22da04ec12b0622124204bc02d02ca0344021804b053a045a01ec0f30fbd002e45e802d01aa03c43ef800b069a22fc036804d07c60a7412b80cb01d9002e45e82bb005a035445e806901e21f7c03e88b3012e0ee4418804d01060cb42cb852512da0a7401e800b04ae223c06e87ad00960ccc06588be812f00b406a80f10fbe22f403487530ea20344431804d0106033c4188095053a22fc12b8023009502561f9832d0b3a16a41d8811b0b2e08042dd84e7040a121425e84bf09c60d4411681cd04ea131415e849503e901f61da807c811f00b406a8349011e1f5c0ec8088811f))) (q (q (ReplayFast.packedGroup 4 0x1d440d80d110fa0464031829d01ae07041b681f7072202bc02e400981ce01a400a801908c600440688013001100660028165009601a4073800b002a118c068886700c6021c1b6802d05ee008200ac0e7001603bc06887df10c6009c0518020800f0d3c02f4005800a003423380070072235a003c005001a119c01c8080800b001423188cb000a001c23180d1001300fc4334005917a02ac15d40018002001400f8067001200c4192837f117a1f7c3a8875306820ecc1e18069002a020c1ef80d1117e218c04a80d5017e024a00ac01f00ce012a004c01f000a00040058009003e0004069801500320f7400e40158002002c002801f00ce006c024837f078a0c940828463002a233403480830262139c322830f0622194c04c86568037117c231801f00ce006c00080b8803b019c00d8073003a10ca00fc015003e036c012401f804600040268043003e000402580470065007e00080d50056007c041402b8002002c17c803a803f000406a805300da0004011888f009601a43a98751008600ac002800b006a007c03088bf07660252029c0230086000423187b108c6000406a802b002a0344029886708c60054000897901ba0dec1d0801f1199014e04d8018809b0044447402b800a0db2011c00506da000400580e50002008c01580d4808f) (ReplayFast.packedGroup 3 0xe007802500520024001845f08c6119c00080110026216c42487d110ae0ed400340138002119c231845f000600240128029019e0046493885511ea1fd449183bd000d003e012800f01b50026233800b08c6000402b400380060016231800108ce20dc06780e68007118c0008025006e1f0406787a6800300bc002800100960024008846708ca00340018909011a24641f980a906da245c1f3804106820b1402c40118002002400280e701aa0044034807d0079004600280d501ce0004004846300d2020c06883b510ce011403f400580020014004c065009d001602580050012119c232800d014224243de808d00a2)) (q (ReplayFast.packedGroup 1 0x340034005800a22f2003c00711ae00041c04007800e0004052800a800f02c4005400580020f8a001c005004a005c001845f08c6000442c80cf04a9) (ReplayFast.packedGroup 0 0xc0008007004a0012000c055072e00240008830801301541cb80c6800f)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16829 : (runProg 6 (evenMask 217) (s16829,get4 s16829 0) p16829).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h75 h89 h99 h116 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u121 := posOk (f:=f) (i:=121) ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mpr h121)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u114 := (R u121 (R u113 Z2508 113) 121)
  have u115 := (R u121 (R u113 Z2512 113) 121)
  have u117 := (R u121 (R u113 Z2515 113) 121)
  have u97 := (R u121 (R u113 Z2518 113) 121)
  have u81 := (R u121 (R u113 Z2519 113) 121)
  have u52 := (R u116 Z2628 116)
  have u122 := (R u121 (R u113 (R u89 Z2928 89) 113) 121)
  have u123 := (R u121 (R u113 (R u89 Z2934 89) 113) 121)
  have u125 := (R u121 (R u113 (R u89 Z2937 89) 113) 121)
  have u105 := (R u121 (R u113 (R u89 Z2939 89) 113) 121)
  have good : Claims4 f s16829 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z7073 u99 99),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1167,(R (R Z2344 u105 105) u125 125),Z4854⟩,⟨⟨Z293,(R Z7466 u123 123),Z293,Z293⟩,(R u96 Z1446 96),(R (R Z2755 u50 50) u53 53),Z5679⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),(R (R Z7775 u99 99) u125 125),(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R u48 (R u32 Z3280 32) 48),Z6088⟩,⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z2007,Z3618,(R (R Z6600 u99 99) u125 125)⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z7189,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,Z1199,(R u112 Z2387 112),Z5213⟩,⟨⟨Z346,(R (R Z7537 u99 99) u123 123),Z346,Z346⟩,(R u32 Z1532 32),Z2823,Z5745⟩,⟨⟨(R Z665 u73 73),(R (R Z7817 u123 123) u125 125),(R Z665 u73 73),(R Z665 u73 73)⟩,(R u116 Z1858 116),Z3341,Z6204⟩,⟨(R u116 Z1031 116),(R u112 Z2058 112),Z3670,(R (R Z6711 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z7233,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u96 Z1244 96),(R u48 Z2465 48),Z5455⟩,⟨⟨Z380,(R Z7601 u99 99),Z380,Z380⟩,(R u32 Z1578 32),(R u51 Z3004 51),Z5856⟩,⟨Z724,Z1924,Z3437,Z6388⟩,⟨Z1095,Z2162,Z3826,(R (R Z6867 u105 105) u123 123)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),(R Z7409 u123 123),(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R Z1359 u122 122),(R u51 (R u49 Z2588 49) 51),Z5541⟩,⟨⟨Z497,(R Z7669 u105 105),Z497,Z497⟩,(R u96 Z1643 96),(R (R Z3126 u53 53) u57 57),Z6000⟩,⟨(R u112 (R u96 Z822 96) 112),Z1958,Z3514,(R Z6448 u125 125)⟩,⟨Z1134,(R u112 Z2275 112),Z3868,Z6966⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R Z7098 u99 99),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1180,(R u48 Z2352 48),Z5001⟩,⟨⟨Z299,(R (R Z7486 u122 122) u123 123),Z299,Z299⟩,(R u96 Z1457 96),(R (R Z2781 u114 114) u117 117),Z5701⟩,⟨⟨Z591,(R (R (R Z7780 u99 99) u105 105) u123 123),Z591,Z591⟩,(R (R Z1761 u97 97) u114 114),(R u112 (R u96 Z3306 96) 112),Z6112⟩,⟨Z992,Z2023,Z3635,(R Z6620 u122 122)⟩⟩,⟨⟨⟨Z180,(R Z7206 u99 99),Z180,Z180⟩,(R u32 Z1210 32),(R u48 Z2408 48),Z5310⟩,⟨⟨(R Z351 u67 67),(R Z7569 u99 99),(R Z351 u67 67),(R Z351 u67 67)⟩,(R u96 Z1546 96),(R Z2838 u115 115),Z5788⟩,⟨⟨Z676,(R (R Z7848 u123 123) u125 125),Z676,Z676⟩,Z1871,Z3378,Z6296⟩,⟨Z1044,(R u112 Z2070 112),Z3703,(R Z6791 u123 123)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7255 u123 123),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u121 (R u89 Z1293 89) 121),(R u112 Z2474 112),Z5476⟩,⟨⟨Z404,(R Z7610 u123 123),Z404,Z404⟩,(R u96 Z1601 96),Z3009,Z5864⟩,⟨Z748,Z1930,Z3455,(R Z6400 u125 125)⟩,⟨Z1105,(R (R Z2185 u105 105) u122 122),Z3830,Z6896⟩⟩,⟨⟨⟨Z281,(R Z7425 u99 99),Z281,Z281⟩,(R u89 (R u75 Z1398 75) 89),(R (R u51 Z2600 51) u52 52),Z5565⟩,⟨⟨Z504,(R (R Z7685 u122 122) u123 123),Z504,Z504⟩,(R u96 Z1648 96),Z3181,Z6032⟩,⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z1969,Z3522,Z6480⟩,⟨Z1141,(R u112 Z2285 112),Z3874,(R Z6980 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),(R Z7116 u123 123),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1187,(R u48 Z2363 48),Z5056⟩,⟨⟨Z310,(R Z7494 u105 105),Z310,Z310⟩,Z1486,(R Z2786 u114 114),Z5707⟩,⟨⟨Z618,(R (R Z7790 u99 99) u125 125),Z618,Z618⟩,(R u51 Z1773 51),Z3322,(R Z6136 u99 99)⟩,⟨Z1016,(R Z2028 u99 99),Z3654,(R Z6680 u122 122)⟩⟩,⟨⟨⟨Z185,(R Z7218 u99 99),Z185,Z185⟩,(R u32 Z1219 32),(R u112 Z2431 112),Z5414⟩,⟨⟨Z356,(R Z7577 u125 125),Z356,Z356⟩,(R u96 Z1558 96),(R Z2866 u52 52),Z5815⟩,⟨Z697,Z1899,Z3392,Z6336⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z2104 u33 33) u57 57),Z3759,(R Z6816 u123 123)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z7262 u99 99) u122 122),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1327,(R u112 Z2479 112),Z5484⟩,⟨⟨(R u9 (R u1 Z424 1) 9),(R (R Z7630 u122 122) u123 123),(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,(R u96 Z1606 96),Z3075,Z5871⟩,⟨(R u75 Z768 75),Z1946,Z3465,(R Z6413 u99 99)⟩,⟨Z1122,(R (R (R Z2236 u99 99) u105 105) u123 123),Z3854,(R Z6915 u123 123)⟩⟩,⟨⟨⟨Z285,(R Z7451 u123 123),Z285,Z285⟩,(R u32 Z1424 32),(R u116 (R (R Z2678 u114 114) u115 115) 116),Z5586⟩,⟨⟨(R Z509 u73 73),(R Z7737 u99 99),(R Z509 u73 73),(R Z509 u73 73)⟩,(R u96 Z1654 96),(R (R Z3207 u122 122) u125 125),Z6048⟩,⟨(R (R Z931 u81 81) u114 114),Z1974,Z3533,(R Z6536 u99 99)⟩,⟨Z1145,Z2300,Z3884,(R (R Z7006 u99 99) u122 122)⟩⟩⟩,⟨⟨⟨⟨Z87,(R Z7141 u99 99),Z87,Z87⟩,Z1193,(R u112 Z2377 112),Z5143⟩,⟨⟨Z329,(R Z7503 u99 99),Z329,Z329⟩,(R u89 Z1503 89),Z2796,Z5738⟩,⟨⟨Z652,(R (R (R Z7796 u99 99) u123 123) u125 125),Z652,Z652⟩,Z1822,Z3333,(R Z6160 u122 122)⟩,⟨(R u116 Z1022 116),(R u48 Z2045 48),Z3663,(R Z6696 u123 123)⟩⟩,⟨⟨⟨(R Z189 u67 67),Z7228,(R Z189 u67 67),(R Z189 u67 67)⟩,(R u96 Z1235 96),(R u112 Z2435 112),Z5427⟩,⟨⟨Z365,(R Z7596 u125 125),Z365,Z365⟩,(R u32 Z1574 32),Z2959,Z5837⟩,⟨Z715,(R Z1919 u97 97),Z3397,Z6356⟩,⟨(R Z1089 u81 81),Z2146,Z3787,(R Z6851 u99 99)⟩⟩,⟨⟨⟨Z263,(R Z7288 u123 123),Z263,Z263⟩,(R u89 Z1339 89),(R u112 Z2484 112),Z5501⟩,⟨⟨Z472,(R Z7655 u99 99),Z472,Z472⟩,(R u32 Z1628 32),Z3108,Z5938⟩,⟨(R u48 (R u32 Z796 32) 48),Z1954,Z3495,Z6432⟩,⟨Z1128,(R u48 Z2261 48),Z3862,(R Z6950 u99 99)⟩⟩,⟨⟨⟨Z289,(R Z7457 u99 99),Z289,Z289⟩,(R u32 Z1432 32),Z2748,Z5650⟩,⟨⟨(R u75 Z548 75),(R (R Z7769 u99 99) u105 105),(R u75 Z548 75),(R u75 Z548 75)⟩,Z1712,Z3236,Z6064⟩,⟨Z936,Z1989,Z3566,(R Z6584 u99 99)⟩,⟨Z1149,Z2315,Z4810,(R Z7032 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R Z7080 u123 123),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81) u97 97)⟩,Z1173,(R Z2345 u125 125),Z4875⟩,⟨⟨Z295,(R (R Z7472 u105 105) u123 123),Z295,Z295⟩,(R u96 Z1450 96),(R (R Z2757 u50 50) u53 53),Z5686⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R (R Z7777 u99 99) u105 105),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,Z1749,(R u48 (R u32 Z3283 32) 48),(R Z6092 u122 122)⟩,⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z2017,Z3620,(R Z6604 u105 105)⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),(R Z7193 u99 99),(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,(R u32 Z1203 32),(R u112 Z2388 112),Z5257⟩,⟨⟨(R Z347 u67 67),(R (R Z7550 u105 105) u123 123),(R Z347 u67 67),(R Z347 u67 67)⟩,(R u32 Z1533 32),(R (R Z2834 u115 115) u117 117),Z5749⟩,⟨⟨(R Z669 u73 73),(R (R Z7825 u105 105) u123 123),(R Z669 u73 73),(R Z669 u73 73)⟩,Z1859,Z3352,Z6216⟩,⟨(R u116 Z1035 116),(R u112 Z2061 112),Z3672,(R Z6729 u123 123)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7235 u122 122),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u96 Z1245 96),(R u48 Z2471 48),Z5459⟩,⟨⟨Z400,(R (R Z7602 u99 99) u122 122),Z400,Z400⟩,(R u32 Z1580 32),Z3005,Z5859⟩,⟨Z738,Z1925,Z3451,(R Z6392 u122 122)⟩,⟨Z1096,Z2177,Z3827,Z6887⟩⟩,⟨⟨⟨Z275,(R Z7414 u99 99),Z275,Z275⟩,Z1360,(R u51 (R u49 Z2589 49) 51),Z5557⟩,⟨⟨Z498,(R (R Z7671 u105 105) u123 123),Z498,Z498⟩,(R u96 Z1644 96),(R (R Z3130 u53 53) u57 57),Z6012⟩,⟨(R u112 (R u96 Z823 96) 112),Z1960,Z3517,(R Z6460 u99 99)⟩,⟨Z1137,(R u112 Z2279 112),Z3870,Z6967⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R Z7105 u123 123),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1181,(R u48 Z2360 48),Z5028⟩,⟨⟨Z300,(R (R Z7488 u123 123) u125 125),Z300,Z300⟩,(R u96 Z1458 96),(R (R Z2782 u114 114) u117 117),Z5704⟩,⟨⟨(R u75 Z593 75),(R (R (R Z7781 u99 99) u105 105) u125 125),(R u75 Z593 75),(R u75 Z593 75)⟩,(R (R Z1762 u97 97) u114 114),(R u112 (R u96 Z3309 96) 112),Z6116⟩,⟨Z1001,(R Z2024 u99 99),Z3637,(R Z6640 u105 105)⟩⟩,⟨⟨⟨Z181,(R Z7213 u123 123),Z181,Z181⟩,(R u32 Z1215 32),(R u48 Z2410 48),Z5312⟩,⟨⟨(R Z352 u67 67),(R Z7571 u105 105),(R Z352 u67 67),(R Z352 u67 67)⟩,(R u96 Z1547 96),(R (R Z2839 u115 115) u117 117),Z5801⟩,⟨⟨Z692,(R (R Z7851 u123 123) u125 125),Z692,Z692⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3380,(R Z6316 u99 99)⟩,⟨(R (R Z1064 u17 17) u53 53),(R u112 Z2071 112),Z3704,Z6793⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z7258 u99 99) u105 105),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u112 Z2475 112),Z5477⟩,⟨⟨Z405,(R (R Z7616 u105 105) u123 123),Z405,Z405⟩,(R u96 Z1602 96),(R u51 Z3016 51),Z5865⟩,⟨(R Z749 u11 11),Z1931,Z3456,Z6402⟩,⟨Z1114,(R Z2188 u122 122),Z3831,(R Z6899 u123 123)⟩⟩,⟨⟨⟨Z282,Z7430,Z282,Z282⟩,(R u89 (R u75 Z1400 75) 89),(R u116 (R (R Z2675 u114 114) u115 115) 116),Z5580⟩,⟨⟨Z505,(R (R Z7687 u123 123) u125 125),Z505,Z505⟩,(R u96 Z1649 96),Z3182,Z6036⟩,⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z1970,Z3524,(R Z6484 u122 122)⟩,⟨Z1142,(R u112 Z2286 112),Z3875,(R (R Z7002 u99 99) u105 105)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),(R Z7128 u99 99),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1189,(R u48 Z2364 48),Z5101⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z7496,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,(R u89 Z1497 89),Z2787,Z5721⟩,⟨⟨Z622,(R (R Z7792 u99 99) u123 123),Z622,Z622⟩,(R u51 Z1782 51),Z3326,Z6140⟩,⟨Z1017,(R u48 Z2038 48),Z3656,(R Z6684 u123 123)⟩⟩,⟨⟨⟨Z186,Z7222,Z186,Z186⟩,(R u32 Z1221 32),(R u112 Z2432 112),Z5417⟩,⟨⟨Z357,(R Z7588 u99 99),Z357,Z357⟩,(R u96 Z1559 96),(R u116 Z2867 116),Z5816⟩,⟨Z702,Z1901,Z3393,(R Z6340 u122 122)⟩,⟨Z1070,Z2136,Z3760,(R Z6820 u99 99)⟩⟩,⟨⟨⟨Z247,(R (R Z7263 u99 99) u123 123),Z247,Z247⟩,Z1333,(R u112 Z2481 112),Z5486⟩,⟨⟨Z459,(R (R Z7632 u123 123) u125 125),Z459,Z459⟩,(R u96 Z1607 96),(R Z3077 u52 52),Z5872⟩,⟨Z774,Z1950,Z3488,(R Z6415 u99 99)⟩,⟨Z1125,(R u48 Z2248 48),Z3859,(R Z6937 u99 99)⟩⟩,⟨⟨⟨Z286,(R Z7453 u99 99),Z286,Z286⟩,(R u32 Z1425 32),(R u116 (R Z2679 u115 115) 116),Z5597⟩,⟨⟨(R Z510 u73 73),(R (R Z7739 u99 99) u123 123),(R Z510 u73 73),(R Z510 u73 73)⟩,(R u96 Z1656 96),Z3222,Z6052⟩,⟨(R (R Z932 u81 81) u114 114),Z1976,Z3536,Z6552⟩,⟨Z1146,Z2312,Z4767,(R (R Z7007 u99 99) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z141,(R (R Z7143 u99 99) u123 123),Z141,Z141⟩,Z1195,(R u112 Z2378 112),Z5164⟩,⟨⟨Z340,(R (R Z7532 u99 99) u105 105),Z340,Z340⟩,(R u89 Z1504 89),Z2797,Z5741⟩,⟨⟨Z653,(R (R Z7801 u105 105) u123 123),Z653,Z653⟩,(R Z1844 u52 52),Z3335,(R Z6168 u125 125)⟩,⟨(R u116 Z1024 116),(R u48 Z2047 48),Z3665,(R Z6700 u125 125)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z7229 u99 99),(R Z190 u67 67),(R Z190 u67 67)⟩,(R u96 Z1238 96),(R u112 Z2437 112),Z5430⟩,⟨⟨Z377,(R Z7597 u99 99),Z377,Z377⟩,(R u32 Z1575 32),Z2962,Z5849⟩,⟨Z720,(R (R Z1920 u97 97) u117 117),Z3399,(R Z6368 u99 99)⟩,⟨(R (R Z1091 u81 81) u117 117),Z2150,Z3810,(R Z6852 u99 99)⟩⟩,⟨⟨⟨Z267,(R (R Z7290 u122 122) u123 123),Z267,Z267⟩,(R u89 Z1341 89),(R u112 Z2487 112),Z5505⟩,⟨⟨Z475,(R Z7656 u99 99),Z475,Z475⟩,(R u32 Z1629 32),Z3109,(R Z5942 u122 122)⟩,⟨(R u48 (R u32 Z797 32) 48),Z1955,Z3496,Z6436⟩,⟨Z1129,(R u112 Z2269 112),Z3863,Z6959⟩⟩,⟨⟨⟨Z290,(R (R Z7458 u99 99) u122 122),Z290,Z290⟩,(R u96 Z1440 96),Z2749,Z5652⟩,⟨⟨(R u75 Z557 75),(R Z7771 u99 99),(R u75 Z557 75),(R u75 Z557 75)⟩,Z1723,(R (R Z3260 u123 123) u125 125),(R Z6068 u99 99)⟩,⟨(R (R Z957 u3 3) u17 17),Z1990,Z3613,(R Z6588 u99 99)⟩,⟨Z1160,Z2336,Z4812,(R (R Z7034 u122 122) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z62 65),Z7083,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1175,(R (R Z2346 u105 105) u125 125),Z4900⟩,⟨⟨Z296,(R Z7481 u123 123),Z296,Z296⟩,(R u96 Z1451 96),(R (R Z2759 u50 50) u53 53),Z5692⟩,⟨⟨(R Z588 u11 11),(R (R Z7778 u99 99) u105 105),(R Z588 u11 11),(R Z588 u11 11)⟩,Z1751,(R u48 (R u32 Z3284 32) 48),(R Z6100 u125 125)⟩,⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z2018,Z3632,Z6612⟩⟩,⟨⟨⟨Z178,(R Z7200 u123 123),Z178,Z178⟩,(R u32 Z1206 32),(R u48 Z2402 48),Z5284⟩,⟨⟨(R Z348 u67 67),(R Z7562 u123 123),(R Z348 u67 67),(R Z348 u67 67)⟩,(R u32 Z1534 32),(R (R Z2835 u115 115) u117 117),Z5750⟩,⟨⟨(R Z670 u73 73),(R (R Z7828 u105 105) u123 123),(R Z670 u73 73),(R Z670 u73 73)⟩,(R u116 Z1860 116),Z3372,Z6220⟩,⟨Z1036,(R u112 Z2065 112),Z3677,(R Z6755 u99 99)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z7236 u123 123),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u89 Z1281 89),(R u112 Z2472 112),Z5471⟩,⟨⟨Z401,(R (R Z7603 u99 99) u123 123),Z401,Z401⟩,(R u96 Z1599 96),(R u51 Z3007 51),Z5860⟩,⟨Z739,Z1927,Z3452,(R Z6396 u123 123)⟩,⟨Z1101,Z2180,Z3828,Z6889⟩⟩,⟨⟨⟨Z276,(R Z7416 u105 105),Z276,Z276⟩,(R u89 (R u75 Z1389 75) 89),(R u51 (R u49 Z2590 49) 51),Z5562⟩,⟨⟨Z499,(R Z7680 u123 123),Z499,Z499⟩,(R u96 Z1645 96),(R (R Z3131 u53 53) u57 57),Z6016⟩,⟨Z883,Z1962,Z3519,Z6464⟩,⟨Z1139,(R u112 Z2280 112),Z3871,(R Z6969 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),(R Z7109 u99 99),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1185,(R u48 Z2361 48),Z5053⟩,⟨⟨Z308,Z7491,Z308,Z308⟩,Z1466,(R (R Z2783 u114 114) u117 117),Z5705⟩,⟨⟨(R u75 Z600 75),(R Z7787 u99 99),(R u75 Z600 75),(R u75 Z600 75)⟩,(R (R Z1763 u97 97) u114 114),(R u112 (R u96 Z3310 96) 112),Z6120⟩,⟨Z1003,(R Z2025 u99 99),Z3639,(R (R Z6644 u105 105) u122 122)⟩⟩,⟨⟨⟨Z183,Z7215,Z183,Z183⟩,(R u32 Z1216 32),(R u112 Z2428 112),Z5362⟩,⟨⟨Z353,Z7573,Z353,Z353⟩,(R u96 Z1549 96),(R Z2862 u52 52),Z5810⟩,⟨Z694,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3384,Z6320⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R u112 Z2073 112),Z3708,(R Z6809 u99 99)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7260 u99 99),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1307,(R u112 Z2476 112),Z5478⟩,⟨⟨(R u9 (R u1 Z411 1) 9),(R Z7625 u123 123),(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,(R u96 Z1603 96),(R u51 Z3017 51),Z5868⟩,⟨(R u75 Z761 75),Z1934,Z3460,Z6404⟩,⟨Z1115,Z2189,Z3842,Z6904⟩⟩,⟨⟨⟨Z283,(R Z7432 u123 123),Z283,Z283⟩,(R u75 Z1403 75),(R u116 (R (R Z2676 u114 114) u115 115) 116),Z5583⟩,⟨⟨(R Z506 u73 73),(R (R Z7734 u99 99) u105 105),(R Z506 u73 73),(R Z506 u73 73)⟩,(R u96 Z1651 96),Z3184,Z6044⟩,⟨Z920,Z1971,Z3525,(R Z6488 u123 123)⟩,⟨Z1143,(R u112 Z2287 112),Z3878,(R Z7004 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),(R (R Z7138 u99 99) u105 105),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1190,(R u112 Z2375 112),Z5137⟩,⟨⟨(R (R Z323 u3 3) u5 5),(R Z7499 u123 123),(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,(R u89 Z1498 89),(R u51 Z2792 51),Z5723⟩,⟨⟨Z634,(R (R Z7793 u99 99) u125 125),Z634,Z634⟩,Z1818,Z3328,Z6152⟩,⟨Z1018,(R u48 Z2039 48),Z3660,(R Z6688 u125 125)⟩⟩,⟨⟨⟨Z187,Z7223,Z187,Z187⟩,(R u96 Z1229 96),(R u112 Z2433 112),Z5422⟩,⟨⟨Z359,Z7592,Z359,Z359⟩,(R u96 Z1560 96),Z2890,Z5833⟩,⟨Z703,Z1906,Z3394,(R Z6348 u125 125)⟩,⟨Z1071,Z2144,Z3761,(R Z6827 u123 123)⟩⟩,⟨⟨⟨Z261,(R (R Z7276 u105 105) u123 123),Z261,Z261⟩,(R u89 Z1335 89),(R u112 Z2482 112),Z5487⟩,⟨⟨(R u9 Z463 9),(R Z7643 u99 99),(R u9 Z463 9),(R u9 Z463 9)⟩,(R u96 Z1608 96),(R Z3078 u52 52),Z5874⟩,⟨(R u48 (R u32 Z787 32) 48),Z1951,Z3489,(R Z6416 u99 99)⟩,⟨Z1126,(R u48 Z2254 48),Z3860,(R Z6944 u123 123)⟩⟩,⟨⟨⟨Z287,(R (R Z7454 u99 99) u105 105),Z287,Z287⟩,(R u32 Z1426 32),(R u116 (R Z2680 u114 114) 116),Z5624⟩,⟨⟨(R u75 Z544 75),(R (R Z7752 u105 105) u123 123),(R u75 Z544 75),(R u75 Z544 75)⟩,(R u96 Z1657 96),Z3223,Z6056⟩,⟨(R (R Z933 u81 81) u114 114),Z1977,Z3540,(R Z6560 u122 122)⟩,⟨Z1147,Z2313,Z4801,(R (R Z7020 u105 105) u123 123)⟩⟩⟩,⟨⟨⟨⟨Z158,(R (R Z7156 u105 105) u123 123),Z158,Z158⟩,Z1196,(R u112 Z2385 112),Z5189⟩,⟨⟨Z341,(R Z7534 u99 99),Z341,Z341⟩,(R u89 Z1509 89),(R u51 Z2805 51),Z5742⟩,⟨⟨Z658,(R Z7813 u123 123),Z658,Z658⟩,(R u116 Z1856 116),Z3337,Z6184⟩,⟨(R u116 Z1025 116),(R u48 Z2048 48),Z3666,(R (R Z6704 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z191 u67 67),Z7230,(R Z191 u67 67),(R Z191 u67 67)⟩,(R u96 Z1241 96),(R u48 Z2457 48),Z5436⟩,⟨⟨Z378,(R (R Z7598 u99 99) u105 105),Z378,Z378⟩,(R u32 Z1576 32),(R (R Z2967 u50 50) u57 57),Z5852⟩,⟨Z721,(R (R Z1922 u97 97) u117 117),Z3433,Z6372⟩,⟨(R (R Z1093 u81 81) u117 117),Z2156,Z3813,(R (R Z6854 u99 99) u123 123)⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z7398,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,Z1347,(R u51 (R u49 Z2586 49) 51),Z5508⟩,⟨⟨Z478,(R (R Z7658 u99 99) u123 123),Z478,Z478⟩,(R u32 Z1636 32),Z3115,Z5956⟩,⟨(R u112 (R u96 Z813 96) 112),Z1956,Z3500,(R Z6440 u122 122)⟩,⟨Z1130,(R u112 Z2273 112),Z3864,Z6961⟩⟩,⟨⟨⟨Z291,(R (R Z7459 u99 99) u123 123),Z291,Z291⟩,(R u96 Z1444 96),Z2750,Z5662⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z7772 u99 99),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z3264,Z6072⟩,⟨Z967,Z1993,Z3615,(R (R Z6592 u99 99) u122 122)⟩,⟨Z1161,(R (R Z2342 u105 105) u125 125),Z4848,(R (R Z7036 u123 123) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z63 65),Z7090,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1178,(R (R Z2347 u105 105) u125 125),Z4903⟩,⟨⟨Z298,(R Z7484 u123 123),Z298,Z298⟩,(R u96 Z1456 96),Z2776,Z5699⟩,⟨⟨(R Z590 u11 11),(R (R (R Z7779 u99 99) u105 105) u122 122),(R Z590 u11 11),(R Z590 u11 11)⟩,Z1753,(R u112 (R u96 Z3300 96) 112),Z6104⟩,⟨Z989,Z2019,Z3633,Z6616⟩⟩,⟨⟨⟨Z179,Z7202,Z179,Z179⟩,(R u32 Z1209 32),(R u48 Z2405 48),Z5309⟩,⟨⟨(R Z349 u67 67),Z7568,(R Z349 u67 67),(R Z349 u67 67)⟩,(R u32 Z1535 32),(R (R Z2836 u115 115) u117 117),Z5785⟩,⟨⟨Z671,(R (R (R Z7830 u105 105) u122 122) u123 123),Z671,Z671⟩,(R Z1866 u99 99),Z3375,(R Z6224 u122 122)⟩,⟨Z1042,(R u112 Z2067 112),Z3697,(R Z6762 u123 123)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z7237 u125 125),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u121 (R u89 Z1284 89) 121),(R u112 Z2473 112),Z5475⟩,⟨⟨Z403,(R (R Z7604 u99 99) u125 125),Z403,Z403⟩,(R u96 Z1600 96),(R u51 Z3008 51),Z5862⟩,⟨(R Z747 u11 11),Z1929,Z3454,(R Z6398 u125 125)⟩,⟨Z1102,(R (R Z2183 u105 105) u122 122),Z3829,(R Z6892 u99 99)⟩⟩,⟨⟨⟨Z277,(R Z7421 u123 123),Z277,Z277⟩,(R u75 Z1394 75),(R u51 (R u49 Z2591 49) 51),Z5564⟩,⟨⟨Z501,(R Z7683 u123 123),Z501,Z501⟩,(R u96 Z1647 96),Z3163,(R Z6020 u122 122)⟩,⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z1967,Z3521,Z6476⟩,⟨Z1140,(R u112 Z2281 112),Z3872,(R Z6973 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z7113,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1186,(R u48 Z2362 48),Z5054⟩,⟨⟨Z309,(R Z7492 u99 99),Z309,Z309⟩,Z1475,(R (R Z2785 u114 114) u117 117),Z5706⟩,⟨⟨Z617,(R (R Z7789 u99 99) u123 123),Z617,Z617⟩,(R u51 Z1771 51),Z3318,Z6124⟩,⟨(R Z1014 u52 52),Z2027,Z3641,Z6676⟩⟩,⟨⟨⟨Z184,Z7217,Z184,Z184⟩,(R u32 Z1218 32),(R u112 Z2429 112),Z5389⟩,⟨⟨Z354,(R Z7576 u123 123),Z354,Z354⟩,(R u96 Z1556 96),(R Z2865 u52 52),Z5813⟩,⟨Z695,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3388,Z6332⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R u9 Z2096 9),Z3756,Z6813⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z7261 u99 99),(R u65 Z238 65),(R u65 Z238 65)⟩,Z1325,(R u112 Z2478 112),Z5480⟩,⟨⟨(R u9 (R u1 Z415 1) 9),(R Z7628 u123 123),(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,(R u96 Z1605 96),(R u51 Z3019 51),Z5870⟩,⟨Z765,Z1943,Z3462,Z6412⟩,⟨Z1121,Z2203,Z3847,Z6905⟩⟩,⟨⟨⟨Z284,(R Z7444 u99 99),Z284,Z284⟩,(R u32 Z1420 32),(R u116 (R (R Z2677 u114 114) u115 115) 116),Z5584⟩,⟨⟨(R Z507 u73 73),(R Z7736 u99 99),(R Z507 u73 73),(R Z507 u73 73)⟩,(R u96 Z1652 96),(R (R Z3205 u122 122) u125 125),Z6046⟩,⟨Z923,Z1972,Z3528,(R Z6492 u125 125)⟩,⟨Z1144,Z2295,Z3881,(R Z7005 u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),(R Z7140 u99 99),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1192,(R u112 Z2376 112),Z5139⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z7500 u125 125),(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,Z1500,Z2795,Z5724⟩,⟨⟨Z647,(R (R (R Z7794 u99 99) u122 122) u123 123),Z647,Z647⟩,Z1820,Z3331,Z6156⟩,⟨(R u116 Z1019 116),(R u48 Z2044 48),Z3661,(R Z6692 u122 122)⟩⟩,⟨⟨⟨(R Z188 u67 67),(R Z7225 u123 123),(R Z188 u67 67),(R Z188 u67 67)⟩,(R u96 Z1232 96),(R u112 Z2434 112),Z5423⟩,⟨⟨Z360,(R Z7595 u123 123),Z360,Z360⟩,(R u32 Z1573 32),Z2958,Z5834⟩,⟨Z704,(R (R Z1918 u97 97) u117 117),Z3395,Z6352⟩,⟨Z1076,Z2145,Z3763,(R (R Z6849 u99 99) u105 105)⟩⟩,⟨⟨⟨Z262,(R Z7285 u123 123),Z262,Z262⟩,(R u89 Z1336 89),(R u112 Z2483 112),Z5497⟩,⟨⟨Z471,(R (R Z7653 u99 99) u105 105),Z471,Z471⟩,(R u32 Z1627 32),(R (R Z3101 u122 122) u123 123),Z5934⟩,⟨(R u48 (R u32 Z793 32) 48),Z1953,Z3491,Z6420⟩,⟨Z1127,(R u48 Z2259 48),Z3861,Z6946⟩⟩,⟨⟨⟨Z288,(R Z7456 u99 99),Z288,Z288⟩,(R u32 Z1431 32),Z2734,Z5649⟩,⟨⟨(R u75 Z545 75),(R Z7764 u123 123),(R u75 Z545 75),(R u75 Z545 75)⟩,(R u96 Z1658 96),Z3224,Z6062⟩,⟨(R (R Z934 u81 81) u114 114),Z1988,Z3564,(R Z6572 u99 99)⟩,⟨Z1148,Z2314,Z4804,(R Z7029 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z7168 u123 123),Z159,Z159⟩,Z1198,(R u112 Z2386 112),Z5192⟩,⟨⟨Z342,(R Z7535 u99 99),Z342,Z342⟩,(R Z1516 u125 125),Z2807,Z5743⟩,⟨⟨Z659,(R (R Z7815 u122 122) u123 123),Z659,Z659⟩,Z1857,Z3339,(R Z6200 u99 99)⟩,⟨(R u116 Z1030 116),(R u48 Z2050 48),Z3668,(R (R Z6708 u122 122) u125 125)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7231 u105 105),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u96 Z1242 96),(R u48 Z2462 48),Z5453⟩,⟨⟨Z379,(R Z7600 u99 99),Z379,Z379⟩,(R u32 Z1577 32),(R (R Z2971 u50 50) u57 57),Z5855⟩,⟨Z723,(R (R Z1923 u97 97) u117 117),Z3434,Z6384⟩,⟨(R (R Z1094 u81 81) u117 117),Z2159,Z3823,(R Z6861 u123 123)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z7402 u99 99),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,Z1350,(R u51 (R u49 Z2587 49) 51),Z5531⟩,⟨⟨Z496,(R Z7665 u123 123),Z496,Z496⟩,(R u32 Z1642 32),Z3121,Z5964⟩,⟨(R u112 (R u96 Z819 96) 112),Z1957,Z3510,(R Z6444 u123 123)⟩,⟨Z1131,(R u112 Z2274 112),Z3866,(R Z6962 u99 99)⟩⟩,⟨⟨⟨Z292,(R (R Z7460 u99 99) u125 125),Z292,Z292⟩,(R u96 Z1445 96),Z2754,Z5671⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R (R Z7774 u99 99) u123 123),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),(R u48 (R u32 Z3274 32) 48),Z6084⟩,⟨(R (R Z984 u81 81) u115 115),Z1996,Z3616,(R (R Z6596 u99 99) u123 123)⟩,⟨Z1164,(R Z2343 u105 105),Z4850,(R Z7051 u123 123)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16829 ok16829)
