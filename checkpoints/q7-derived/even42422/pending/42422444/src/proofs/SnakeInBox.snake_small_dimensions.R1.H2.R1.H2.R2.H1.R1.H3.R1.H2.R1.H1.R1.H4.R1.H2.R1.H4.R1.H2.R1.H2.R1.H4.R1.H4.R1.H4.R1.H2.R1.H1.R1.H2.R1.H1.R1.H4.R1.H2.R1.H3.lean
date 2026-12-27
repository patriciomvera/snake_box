import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s27858 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043618171436002656284) (lf 57349) (lf 57349)) (node (lf 168228903354419) (lf 17249026170) (lf 168228903354419) (lf 168228903354419)) (node (lf 16443449557) (lf 111055640870934) (lf 16443449557) (lf 16443449557)) (node (lf 114852675792889672658419804) (lf 134153707094086) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 17043571204103) (lf 9372062976718496792620) (lf 17043571204103) (lf 17043571204103)) (node (lf 4094124085) (lf 891787497708077064) (lf 4094124085) (lf 4094124085)) (node (lf 8389369885) (lf 135247849472026) (lf 8389369885) (lf 8389369885)) (lf 3277083)) (node (node (lf 10404369013426366930954) (lf 9150666044325327929434) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1459212463588810756) (lf 9002758782482003574796) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 974919) (lf 9224281854147646013476) (lf 974919) (lf 974919)) (lf 3293515)) (node (node (lf 97318121824393) (lf 270362) (lf 97318121824393) (lf 97318121824393)) (node (lf 100344237589254090412032012) (lf 9529868302) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104933028021) (lf 1098987168514752562) (lf 139104933028021) (lf 139104933028021)) (lf 3383707))) (node (node (node (lf 2617434119) (lf 6862945487022662680606) (lf 2617434119) (lf 2617434119)) (node (lf 1098981675520925860) (lf 639585915622244360) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135254427492550) (lf 13288128534) (lf 135254427492550) (lf 135254427492550)) (node (lf 1153061708849987774) (lf 9076897073632771997770) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 82209907429036952849055752) (lf 9371846809433940754486) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228341815) (lf 8707754990291166740488) (lf 4228341815) (lf 4228341815)) (node (lf 8523604047) (lf 13556596762) (lf 8523604047) (lf 8523604047)) (lf 3309861)) (node (node (lf 52228882915343) (lf 738678858701897736) (lf 52228882915343) (lf 52228882915343)) (node (lf 12027664488512367419398) (lf 891789697536802828) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 15906726091) (lf 11140481062) (lf 15906726091) (lf 15906726091)) (lf 3539285)) (node (node (lf 1417261) (lf 1157554857747251238) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 9224263827654508593166) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528440148023) (lf 1108015258624950322) (lf 66528440148023) (lf 66528440148023)) (lf 8043681215233716191248))) (node (node (node (lf 109961364504713) (lf 8855274911780210950174) (lf 109961364504713) (lf 109961364504713)) (node (lf 3825655861) (lf 909801896485765128) (lf 3825655861) (lf 3825655861)) (node (lf 14564368585) (lf 1126029657402867734) (lf 14564368585) (lf 14564368585)) (lf 3285391)) (node (node (lf 14295670941) (lf 8043708259921224646714) (lf 14295670941) (lf 14295670941)) (node (lf 17114325167) (lf 129751499767816) (lf 17114325167) (lf 17114325167)) (node (lf 761937) (lf 7305658340891777351716) (lf 761937) (lf 761937)) (lf 3162419)) (node (node (lf 1319065) (lf 738678858970333196) (lf 1319065) (lf 1319065)) (node (lf 14027399367) (lf 909805195020648462) (lf 14027399367) (lf 14027399367)) (node (lf 139104396091597) (lf 9224263840848648126502) (lf 139104396091597) (lf 139104396091597)) (lf 3285391)) (node (node (lf 1062952877965025420) (lf 1157554859760517188) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 999913480378728590) (lf 90162369609750) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1144050111280234678) (lf 8707773037675025088580) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9371864807339775852568))) (node (node (node (lf 24740957921293) (lf 8043618178033072422952) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416524441) (lf 7231862342004387381256) (lf 12416524441) (lf 12416524441)) (node (lf 138003542139083) (lf 882796790993436698) (lf 138003542139083) (lf 138003542139083)) (lf 3211535)) (node (node (lf 84628054252200188107210760) (lf 9371900864724097204300) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548449) (lf 747674506507796492) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 7305793448880598712356) (lf 1712289) (lf 1712289)) (lf 3522881)) (node (node (lf 3691372583) (lf 141300398063638) (lf 3691372583) (lf 3691372583)) (node (lf 129206509478091) (lf 7453223274187839537166) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577896691) (lf 135251071254566) (lf 16577896691) (lf 16577896691)) (lf 3506553)) (node (node (lf 7583703087) (lf 1157560357721391178) (lf 7583703087) (lf 7583703087)) (node (lf 16174948557) (lf 90165456699414) (lf 16174948557) (lf 16174948557)) (node (lf 1702429936633724986) (lf 9224480030123436720196) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 6862945485923151052828)))) (node (node (node (node (lf 2483101701) (lf 9371783744745506291740) (lf 2483101701) (lf 2483101701)) (node (lf 31339638579237) (lf 6051162634893771505672) (lf 31339638579237) (lf 31339638579237)) (node (lf 1098999269854716100) (lf 134148203626518) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 114852675792886373586534460) (lf 9224471024023693590598) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 43433863667727) (lf 9297996778346138517550) (lf 43433863667727) (lf 43433863667727)) (node (lf 4094074909) (lf 1098953083654127624) (lf 4094074909) (lf 4094074909)) (node (lf 14832853149) (lf 1062957271447273498) (lf 14832853149) (lf 14832853149)) (lf 3391773)) (node (node (lf 51129237069837) (lf 9372063014101892137072) (lf 51129237069837) (lf 51129237069837)) (node (lf 116561924391109) (lf 76971317280780) (lf 116561924391109) (lf 116561924391109)) (node (lf 15369576617) (lf 1107975676206137380) (lf 15369576617) (lf 15369576617)) (lf 3490125)) (node (node (lf 11342766217) (lf 134151224066074) (lf 11342766217) (lf 11342766217)) (node (lf 121509793849541) (lf 7453367389375915655182) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104664330421) (lf 1062960569982206002) (lf 139104664330421) (lf 139104664330421)) (lf 3539327))) (node (node (node (lf 1122313) (lf 8043564129339985739806) (lf 1122313) (lf 1122313)) (node (lf 34638307680279) (lf 7231763262812585050120) (lf 34638307680279) (lf 34638307680279)) (node (lf 5973401673) (lf 111056177938454) (lf 5973401673) (lf 5973401673)) (node (lf 1056889) (lf 16509747282) (lf 1056889) (lf 1056889))) (node (node (lf 7674638256168252850316) (lf 9371909859828724056118) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 4228309039) (lf 9224263824355973709832) (lf 4228309039) (lf 4228309039)) (node (lf 14967070927) (lf 129749620506650) (lf 14967070927) (lf 14967070927)) (lf 3424553)) (node (node (lf 86441664369572614550765582) (lf 891801246032773128) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14362984647) (lf 9076689873965052117004) (lf 14362984647) (lf 14362984647)) (node (lf 68727060930637) (lf 7305793449980110340134) (lf 68727060930637) (lf 68727060930637)) (lf 3318163)) (node (node (lf 7315234829) (lf 1107976775717404705) (lf 7315234829) (lf 7315234829)) (node (lf 43435743043599) (lf 9002920913168100835342) (lf 43435743043599) (lf 43435743043599)) (node (lf 140204444672243) (lf 16778215474) (lf 140204444672243) (lf 140204444672243)) (lf 9371927853336512643088))) (node (node (node (lf 1006739467) (lf 8043681222930297585694) (lf 1006739467) (lf 1006739467)) (node (lf 3825639465) (lf 1107960283042856968) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 1108019656671526934) (lf 1794139) (lf 1794139)) (lf 3350935)) (node (node (lf 47832447000599) (lf 9298113878533520130106) (lf 47832447000599) (lf 47832447000599)) (node (lf 516145) (lf 137448081276936) (lf 516145) (lf 516145)) (node (lf 106390194915959185433296928) (lf 91270471270436) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3309875)) (node (node (lf 1315079681447624741) (lf 1157554856002420748) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 13490512009) (lf 1125977980355657742) (lf 13490512009) (lf 13490512009)) (node (lf 139104127590573) (lf 9002920926362240368678) (lf 139104127590573) (lf 139104127590573)) (lf 3457393)) (node (node (lf 3288719399) (lf 1126007669787672644) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 108856348983318) (lf 7583965263) (lf 7583965263)) (node (lf 13872528070710125068344) (lf 9224281871739832057924) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 6641539521041959993372))) (node (node (node (lf 42334217805837) (lf 7896044227642150830124) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341787) (lf 8707601867903835865096) (lf 4228341787) (lf 4228341787)) (node (lf 137453853442267) (lf 1062940778772611098) (lf 137453853442267) (lf 137453853442267)) (lf 3440913)) (node (node (lf 972878685320454280) (lf 9298239989218691383372) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105529) (lf 76971317084172) (lf 2105529) (lf 2105529)) (node (lf 1990891) (lf 9224254832549881741348) (lf 1990891) (lf 1990891)) (lf 3227973)) (node (node (lf 100617059377319) (lf 10805198870) (lf 100617059377319) (lf 100617059377319)) (node (lf 128656686547147) (lf 9002749776382260445198) (lf 128656686547147) (lf 128656686547147)) (node (lf 2007157) (lf 9224480013630762303526) (lf 2007157) (lf 2007157)) (lf 3244411)) (node (node (lf 3288670225) (lf 141303619682386) (lf 3288670225) (lf 3288670225)) (node (lf 1522266157846528083) (lf 1107975676205760534) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204578857179) (lf 9002920943954426413126) (lf 140204578857179) (lf 140204578857179)) (lf 9297933718055750565916)))) (node (node (node (node (lf 4630814725) (lf 8043708243428550230044) (lf 4630814725) (lf 4630814725)) (node (lf 64324987412517) (lf 7453115184498247565320) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 1062957271447273494) (lf 65426781003799) (lf 65426781003799)) (node (lf 9445872513899808129212) (lf 1098989367538106442) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 95668115996815) (lf 9371927869829187059758) (lf 95668115996815) (lf 95668115996815)) (node (lf 8389107741) (lf 882780299258789896) (lf 8389107741) (lf 8389107741)) (node (lf 16980353229) (lf 909835981346619418) (lf 16980353229) (lf 16980353229)) (lf 3522845)) (node (node (lf 12684861581) (lf 141303082745889) (lf 12684861581) (lf 12684861581)) (node (lf 1630279) (lf 7305793435686459179020) (lf 1630279) (lf 1630279)) (node (lf 16711753897) (lf 134151425392676) (lf 16711753897) (lf 16711753897)) (lf 3162451)) (node (node (lf 11879653513) (lf 1157536165915082788) (lf 11879653513) (lf 11879653513)) (node (lf 121509793849485) (lf 9002893891570336563214) (lf 121509793849485) (lf 121509793849485)) (node (lf 9150688575524852891828) (lf 1126010965704917042) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 9371648630159615164432))) (node (node (node (lf 40133852274697) (lf 6863008537417445982238) (lf 40133852274697) (lf 40133852274697)) (node (lf 93696104730989123407855638) (lf 78074452492296) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 1107996566926999574) (lf 5973385241) (lf 5973385241)) (node (lf 2105593) (lf 135255768875116) (lf 2105593) (lf 2105593))) (node (node (lf 1482905) (lf 9372026953419035902006) (lf 1482905) (lf 1482905)) (node (lf 8523341871) (lf 9002920909869565952008) (lf 8523341871) (lf 8523341871)) (node (lf 17114587351) (lf 137447141425178) (lf 17114587351) (lf 17114587351)) (lf 3195179)) (node (node (lf 999903581619609742) (lf 10805641224) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 40136939708425) (lf 1125976880844521484) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329504812) (lf 107763280150566) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3473761)) (node (node (lf 97318390243469) (lf 141303082745906) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912858300559) (lf 129751902421006) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204444672183) (lf 7453376426261984362564) (lf 140204444672183) (lf 140204444672183)) (lf 6862891440528599253016))) (node (node (node (lf 1812062219) (lf 8043744273325080887326) (lf 1812062219) (lf 1812062219)) (node (lf 8120639529) (lf 891787497707880456) (lf 8120639529) (lf 8120639529)) (node (lf 52232909905947) (lf 90163309215770) (lf 52232909905947) (lf 52232909905947)) (lf 3514795)) (node (node (lf 47832446984199) (lf 9371927876426256826426) (lf 47832446984199) (lf 47832446984199)) (node (lf 96718788214909369626001440) (lf 639588118403596300) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 2105567) (lf 882795691481907236) (lf 2105567) (lf 2105567)) (lf 3359031)) (node (node (lf 99517413531813) (lf 1157562552583929868) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270217) (lf 882783596853805070) (lf 14564270217) (lf 14564270217)) (node (lf 9298240007368015970476) (lf 11140743206) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178869)) (node (node (lf 105015105872015) (lf 1157554859894734918) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965257) (lf 134148203429910) (lf 7583965257) (lf 7583965257)) (node (lf 9445854497302812229816) (lf 1126007667170099268) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 7526983236581629083676))) (node (node (node (lf 112711552868493) (lf 9297996777246626889772) (lf 112711552868493) (lf 112711552868493)) (node (lf 8254873627) (lf 7453232278088559411208) (lf 8254873627) (lf 8254873627)) (node (lf 6241869909) (lf 1125991174495322138) (lf 6241869909) (lf 6241869909)) (lf 3211543)) (node (node (lf 32437539397643) (lf 9372081008709192351820) (lf 32437539397643) (lf 32437539397643)) (node (lf 9445588753034933305504) (lf 1125976880844062732) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1876165) (lf 108862657576996) (lf 1876165) (lf 1876165)) (lf 3211591)) (node (node (lf 12215238823) (lf 134151224066070) (lf 12215238823) (lf 12215238823)) (node (lf 44535388921925) (lf 9002758783581515202574) (lf 44535388921925) (lf 44535388921925)) (node (lf 68727329169461) (lf 1062957271447273522) (lf 68727329169461) (lf 68727329169461)) (lf 3375485)) (node (node (lf 11879702697) (lf 1157559260491448428) (lf 11879702697) (lf 11879702697)) (node (lf 1744981) (lf 91264968343574) (lf 1744981) (lf 1744981)) (node (lf 9372081034555501002938) (lf 13288226886) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 6863008536317934354460)))) (node (node (node (node (lf 4764803079) (lf 9150566931048665137180) (lf 4764803079) (lf 4764803079)) (node (lf 12416622757) (lf 9002641686692668473352) (lf 12416622757) (lf 12416622757)) (node (lf 135804653068487) (lf 1126007667169984534) (lf 135804653068487) (lf 135804653068487)) (node (lf 14093889002893308837950) (lf 9076861044835752968266) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 1187857) (lf 9371864822732938641460) (lf 1187857) (lf 1187857)) (node (lf 16980091061) (lf 9076680864566774104072) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 1098987168514752538) (lf 8523604059) (lf 8523604059)) (lf 3522847)) (node (node (lf 17044242358287) (lf 137449759055994) (lf 17044242358287) (lf 17044242358287)) (node (lf 4899528711) (lf 107761535320076) (lf 4899528711) (lf 4899528711)) (node (lf 136354744303784) (lf 882796790993535014) (lf 136354744303784) (lf 136354744303784)) (lf 3293523)) (node (node (lf 163831125229612) (lf 1098968479837356068) (lf 163831125229612) (lf 163831125229612)) (node (lf 130306960629957) (lf 8707754993589701623822) (lf 130306960629957) (lf 130306960629957)) (node (lf 8523817079) (lf 135247849734194) (lf 8523817079) (lf 8523817079)) (lf 7896026197850478526480))) (node (node (node (lf 110511187435657) (lf 7527109338470707314718) (lf 110511187435657) (lf 110511187435657)) (node (lf 1107989974287311014) (lf 738665108095549448) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 134148203888662) (lf 14564384981) (lf 14564384981)) (node (lf 3195139) (lf 137455329034356) (lf 3195139) (lf 3195139))) (node (node (lf 1745077) (lf 8043699252721969889338) (lf 1745077) (lf 1745077)) (node (lf 12819292335) (lf 9127477256) (lf 12819292335) (lf 12819292335)) (node (lf 778333) (lf 16375513114) (lf 778333) (lf 778333)) (lf 3326251)) (node (node (lf 270361) (lf 1107974028146950152) (lf 270361) (lf 270361)) (node (lf 114912455614661) (lf 747675606019391502) (lf 114912455614661) (lf 114912455614661)) (node (lf 139104127639757) (lf 8707755006783841157158) (lf 139104127639757) (lf 139104127639757)) (lf 3178861)) (node (node (lf 130304812884109) (lf 141303753916466) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609439694991) (lf 135249460641806) (lf 122609439694991) (lf 122609439694991)) (node (lf 140204310192311) (lf 9002902928456405270596) (lf 140204310192311) (lf 140204310192311)) (lf 7822230218754297856024))) (node (node (node (lf 5033385995) (lf 9371927861033094037534) (lf 5033385995) (lf 5033385995)) (node (lf 12416639129) (lf 9127018504) (lf 12416639129) (lf 12416639129)) (node (lf 50033349713947) (lf 1062939679260966938) (lf 50033349713947) (lf 50033349713947)) (lf 3178761)) (node (node (lf 10256777044239291965446) (lf 9298276008120105762874) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564833) (lf 76971317051404) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 11006263332) (lf 1777873) (lf 1777873)) (lf 3408193)) (node (node (lf 125356406571173) (lf 1157562552718147598) (lf 125356406571173) (lf 125356406571173)) (node (lf 1486230763086635018) (lf 9529671694) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 13577380161132188794928) (lf 9003074048749571244070) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3408249)) (node (node (lf 104465350049934) (lf 1107994370789785670) (lf 104465350049934) (lf 104465350049934)) (node (lf 14027448521) (lf 90163309215766) (lf 14027448521) (lf 14027448521)) (node (lf 68727731871803) (lf 134153572876356) (lf 68727731871803) (lf 68727731871803)) (lf 8855148809891132719132))) (node (node (node (lf 112161729937549) (lf 9150539918246993887276) (lf 112161729937549) (lf 112161729937549)) (node (lf 137451705696443) (lf 9002758780282980319240) (lf 137451705696443) (lf 137451705696443)) (node (lf 8389369941) (lf 5503336474) (lf 8389369941) (lf 8389369941)) (lf 3473689)) (node (node (lf 50029859659787) (lf 9372026969911710318676) (lf 50029859659787) (lf 50029859659787)) (node (lf 46734412128261) (lf 7305658327697637818380) (lf 46734412128261) (lf 46734412128261)) (node (lf 15906676901) (lf 909817290185850916) (lf 15906676901) (lf 15906676901)) (lf 3490121)) (node (node (lf 10920724719606218145800) (lf 17247387674) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 59928551710733) (lf 891790796242960398) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664576213) (lf 909835981346619442) (lf 139104664576213) (lf 139104664576213)) (lf 3473789)) (node (node (lf 11879686289) (lf 17248977012) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 1107976775717404694) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 2072701) (lf 129755660517446) (lf 2072701) (lf 2072701)) (lf 7379535384781250838556))))) (node (node (node (node (node (lf 90117) (lf 8855274910680699322396) (lf 90117) (lf 90117)) (node (lf 168229171789875) (lf 1157562559563251828) (lf 168229171789875) (lf 168229171789875)) (node (lf 134705007206597) (lf 5503336470) (lf 134705007206597) (lf 134705007206597)) (node (lf 114852675792889672658419772) (lf 135253218738246) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 25840603766799) (lf 9372080991117006307372) (lf 25840603766799) (lf 25840603766799)) (node (lf 4094124077) (lf 909801896485994504) (lf 4094124077) (lf 4094124077)) (node (lf 14832853205) (lf 891820483057057818) (lf 14832853205) (lf 14832853205)) (lf 3293467)) (node (node (lf 10404369013426501148682) (lf 9298239996915272777818) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1459212463857246212) (lf 9076545758776975998988) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 974887) (lf 1062939679261343780) (lf 974887) (lf 974887)) (lf 3342667)) (node (node (lf 11879653543) (lf 1318938) (lf 11879653543) (lf 11879653543)) (node (lf 100344827939109294114947084) (lf 1098956382189010958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136905641074869) (lf 1107994367903711282) (lf 136905641074869) (lf 136905641074869)) (lf 3408255))) (node (node (node (lf 4764917767) (lf 8043537107742221467678) (lf 4764917767) (lf 4764917767)) (node (lf 1499191) (lf 6051171642093026263048) (lf 1499191) (lf 1499191)) (node (lf 1108007568621101254) (lf 1098987168514752534) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2105473) (lf 15838576722) (lf 2105473) (lf 2105473))) (node (node (lf 79724190736521) (lf 9371864823832450269238) (lf 79724190736521) (lf 79724190736521)) (node (lf 4228341807) (lf 108860778528776) (lf 4228341807) (lf 4228341807)) (node (lf 6375989279) (lf 1098989367538040858) (lf 6375989279) (lf 6375989279)) (lf 3326245)) (node (node (lf 52231030431771) (lf 1157515273314795528) (lf 52231030431771) (lf 52231030431771)) (node (lf 118211393167559) (lf 8707754992490189996044) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 1098969576328544294) (lf 16846250187) (lf 16846250187)) (lf 3359063)) (node (node (lf 7315267629) (lf 11140382753) (lf 7315267629) (lf 7315267629)) (node (lf 8707854109071898132620) (lf 909805195557945358) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523800663) (lf 1126029657402867762) (lf 8523800663) (lf 8523800663)) (lf 9371864802941729341456))) (node (node (node (lf 109962438246537) (lf 9150422816960100646942) (lf 109962438246537) (lf 109962438246537)) (node (lf 3825655849) (lf 74772293795848) (lf 3825655849) (lf 3825655849)) (node (lf 16711885013) (lf 16375513110) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 116560313417880) (lf 9298086856935755857978) (lf 116560313417880) (lf 116560313417880)) (node (lf 9371806279240076607646) (lf 9076861008551869251592) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1056857) (lf 7453232293481722200100) (lf 1056857) (lf 1056857)) (lf 3195187)) (node (node (lf 1319057) (lf 1157516373094875148) (lf 1319057) (lf 1319057)) (node (lf 114912455614601) (lf 9529638926) (lf 114912455614601) (lf 114912455614601)) (node (lf 139104396091565) (lf 909818389697478694) (lf 139104396091565) (lf 139104396091565)) (lf 3375473)) (node (node (lf 1062952877763625100) (lf 13154656324) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 999913480378695822) (lf 91262015455254) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2039929) (lf 111063828348996) (lf 2039929) (lf 2039929)) (lf 9372026936926361485336))) (node (node (node (lf 42333143965709) (lf 9372026945722454507560) (lf 42333143965709) (lf 42333143965709)) (node (lf 1531963) (lf 7305649318299359805448) (lf 1531963) (lf 1531963)) (node (lf 138003676356811) (lf 891803990382395418) (lf 138003676356811) (lf 138003676356811)) (lf 3244303)) (node (node (lf 10330573028833030774792) (lf 8855419052257054507084) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105533) (lf 76969169600524) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 7453367401470543560740) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3547567)) (node (node (lf 3154436103) (lf 111055640731670) (lf 3154436103) (lf 3154436103)) (node (lf 129207314784459) (lf 738668409717555214) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 137450094542886) (lf 16846332147) (lf 16846332147)) (lf 3539321)) (node (node (lf 3288703017) (lf 141303082745938) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 1062939679260966934) (lf 14027432081) (lf 14027432081)) (node (lf 140204713140467) (lf 909835981883523142) (lf 140204713140467) (lf 140204713140467)) (lf 8043537106642709839900)))) (node (node (node (node (lf 4630585349) (lf 8043681221830785957916) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864371) (lf 630578717978099720) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761367) (lf 891820483057057814) (lf 1761367) (lf 1761367)) (node (lf 139105067245805) (lf 9224480031222948347974) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 81605370651179753903570950) (lf 9371864819434403758126) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8389107765) (lf 1125974681821003784) (lf 8389107765) (lf 8389107765)) (node (lf 14832804045) (lf 13153894426) (lf 14832804045) (lf 14832804045)) (lf 3440925)) (node (node (lf 10478164998020239958042) (lf 9372081028500401651824) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125358017413317) (lf 9395650572) (lf 125358017413317) (lf 125358017413317)) (node (lf 16712081609) (lf 1125990074984054820) (lf 16712081609) (lf 16712081609)) (lf 3539277)) (node (node (lf 11879653541) (lf 141303619682330) (lf 11879653541) (lf 11879653541)) (node (lf 130305886871749) (lf 882783597793673230) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298276040563618513108) (lf 13556596786) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 5829873768000938803216))) (node (node (node (lf 13745036271623) (lf 6862999530218191224862) (lf 13745036271623) (lf 13745036271623)) (node (lf 30239992635415) (lf 7453124191697502322696) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120901719) (lf 1062960569982205974) (lf 8120901719) (lf 8120901719)) (node (lf 1056881) (lf 16778215506) (lf 1056881) (lf 1056881))) (node (node (lf 7674638256168252850312) (lf 9150566945342316298294) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 4228309023) (lf 909801897023062024) (lf 4228309023) (lf 4228309023)) (node (lf 17114587355) (lf 671770) (lf 17114587355) (lf 17114587355)) (lf 3457321)) (node (node (lf 122056529404046) (lf 1157533965012746248) (lf 122056529404046) (lf 122056529404046)) (node (lf 1646665) (lf 111060070252556) (lf 1646665) (lf 1646665)) (node (lf 68727060930605) (lf 7453367402570055188518) (lf 68727060930605) (lf 68727060930605)) (lf 3375457)) (node (node (lf 59927477723173) (lf 1157560355305472038) (lf 59927477723173) (lf 59927477723173)) (node (lf 100948774286038799349235726) (lf 1062927584633438222) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 136905775538391) (lf 1108019656671526962) (lf 136905775538391) (lf 136905775538391)) (lf 9372026932528314974224))) (node (node (node (lf 1812045835) (lf 8043699237328807100446) (lf 1812045835) (lf 1812045835)) (node (lf 3825639449) (lf 738665108095582216) (lf 3825639449) (lf 3825639449)) (node (lf 51133398278171) (lf 1126034055449444374) (lf 51133398278171) (lf 51133398278171)) (lf 3416479)) (node (node (lf 30238650327047) (lf 8855419042361449857082) (lf 30238650327047) (lf 30238650327047)) (node (lf 499761) (lf 9076897037348888281096) (lf 499761) (lf 499761)) (node (lf 1827037) (lf 9002758795676143108132) (lf 1827037) (lf 1827037)) (lf 3326259)) (node (node (lf 1315075283132653572) (lf 10805673996) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 14027399365) (lf 738668406630465550) (lf 14027399365) (lf 14027399365)) (node (lf 139104127393965) (lf 9076707902657212792870) (lf 139104127393965) (lf 139104127393965)) (lf 3482023)) (node (node (lf 3154436111) (lf 1157536168196784198) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 5503139862) (lf 5436465169) (lf 5436465169)) (node (lf 16712130805) (lf 1062957271447388228) (lf 16712130805) (lf 16712130805)) (lf 6715326497336932417564))) (node (node (node (lf 80999653353768227677749252) (lf 8043618180232095678508) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959840795) (lf 90169080578056) (lf 3959840795) (lf 3959840795)) (node (lf 1126021967399051466) (lf 11140382746) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3457297)) (node (node (lf 17044376608779) (lf 9372026965513663807564) (lf 17044376608779) (lf 17044376608779)) (node (lf 1450145) (lf 1062926485121351692) (lf 1450145) (lf 1450145)) (node (lf 16242262244) (lf 7453376408669798318116) (lf 16242262244) (lf 16242262244)) (lf 3260741)) (node (node (lf 100067236446375) (lf 129753177489430) (lf 100067236446375) (lf 100067236446375)) (node (lf 128657491853515) (lf 7231871352502177021966) (lf 128657491853515) (lf 128657491853515)) (node (lf 68727597867093) (lf 891820483057057842) (lf 68727597867093) (lf 68727597867093)) (lf 3277179)) (node (node (lf 7583703081) (lf 137449758998610) (lf 7583703081) (lf 7583703081)) (node (lf 185823237144659) (lf 91262820859926) (lf 185823237144659) (lf 185823237144659)) (node (lf 138005018534075) (lf 9076707920249398837318) (lf 138005018534075) (lf 138005018534075)) (lf 6862972507520915324956)))) (node (node (node (node (lf 1006706695) (lf 8043735265026314502172) (lf 1006706695) (lf 1006706695)) (node (lf 64325524299813) (lf 630578720125583368) (lf 64325524299813) (lf 64325524299813)) (node (lf 65426780905495) (lf 13153894422) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872510601273245884) (lf 1126010965704982602) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 113260302041231) (lf 9371765743541136310324) (lf 113260302041231) (lf 113260302041231)) (node (lf 12685107381) (lf 8707745983091911983112) (lf 12685107381) (lf 12685107381)) (node (lf 14832738461) (lf 108857154650138) (lf 14832738461) (lf 14832738461)) (lf 3359007)) (node (node (lf 14832345229) (lf 2105377) (lf 14832345229) (lf 14832345229)) (node (lf 5302198343) (lf 7453367388276404027404) (lf 5302198343) (lf 5302198343)) (node (lf 136355549839560) (lf 135250937036836) (lf 136355549839560) (lf 136355549839560)) (lf 3195219)) (node (node (lf 12416524425) (lf 1157554857613033508) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871693) (lf 9224254820455253835790) (lf 130305886871693) (lf 130305886871693)) (node (lf 9298262528114529304756) (lf 129749620506674) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 6862900443329807499280))) (node (node (node (lf 40134926082057) (lf 8043600158137004769310) (lf 40134926082057) (lf 40134926082057)) (node (lf 135802102669479) (lf 9002650693891923230728) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901705) (lf 1126010965704917014) (lf 8120901705) (lf 8120901705)) (node (lf 2105585) (lf 137454792163436) (lf 2105585) (lf 2105585))) (node (node (lf 1745049) (lf 9372062982216054931510) (lf 1745049) (lf 1745049)) (node (lf 8523341855) (lf 9076707886164538376200) (lf 8523341855) (lf 8523341855)) (node (lf 14967038111) (lf 15838576666) (lf 14967038111) (lf 14967038111)) (lf 3244331)) (node (node (lf 1318945) (lf 17248092168) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039095364) (lf 129751768203276) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1639378441399271468) (lf 9002893904764476096550) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3490145)) (node (node (lf 130304007577741) (lf 1318962) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858267791) (lf 9003074035555431710734) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775308983) (lf 891820483862380612) (lf 136905775308983) (lf 136905775308983)) (lf 8043483061248158040088))) (node (node (node (lf 122891) (lf 8855419026968287068190) (lf 122891) (lf 122891)) (node (lf 8120639513) (lf 909801896485797896) (lf 8120639513) (lf 8120639513)) (node (lf 52232909840411) (lf 891802890870751258) (lf 52232909840411) (lf 52232909840411)) (lf 3547567)) (node (node (lf 10256632915856673923078) (lf 9150666026733141884986) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564861) (lf 78074720927756) (lf 1564861) (lf 1564861)) (node (lf 1826977) (lf 891802890870865956) (lf 1826977) (lf 1826977)) (lf 3359035)) (node (node (lf 125906229502117) (lf 891801246435426318) (lf 125906229502117) (lf 125906229502117)) (node (lf 7969930299079227113608) (lf 891790796242763790) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9298226494919463764140) (lf 1098969576328806438) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3309941)) (node (node (lf 104465417232550) (lf 13288128545) (lf 104465417232550) (lf 104465417232550)) (node (lf 5436416017) (lf 135247849275414) (lf 5436416017) (lf 5436416017)) (node (lf 2056315) (lf 129755526299716) (lf 2056315) (lf 2056315)) (lf 7822131141761518780444))) (node (node (node (lf 112711552966797) (lf 9371783753541599313964) (lf 112711552966797) (lf 112711552966797)) (node (lf 94905178124558541550665754) (lf 747672310437429256) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 107756703334426) (lf 6241869901) (lf 6241869901)) (lf 3277079)) (node (node (lf 50029725442059) (lf 9298140911126400680014) (lf 50029725442059) (lf 50029725442059)) (node (lf 1613893) (lf 7231862344203410636812) (lf 1613893) (lf 1613893)) (node (lf 1876133) (lf 9002902910864219226148) (lf 1876133) (lf 1876133)) (lf 3342663)) (node (node (lf 1384489) (lf 141303619682326) (lf 1384489) (lf 1384489)) (node (lf 51132458688581) (lf 9076545759876487626766) (lf 51132458688581) (lf 51132458688581)) (node (lf 1675407239156768852) (lf 13153894450) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3391869)) (node (node (lf 11879702673) (lf 1157560360003092588) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369477) (lf 1062940778772611094) (lf 48933972369477) (lf 48933972369477)) (node (lf 9372081034554964132026) (lf 1098987168514850886) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 7896026204447548293148)))) (node (node (node (node (lf 1543626759) (lf 9298140883638609985564) (lf 1543626759) (lf 1543626759)) (node (lf 134702591025317) (lf 9076428662987640897544) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108007568621101254) (lf 909835981346619414) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204578889919) (lf 134153975529546) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 26939175837705) (lf 9372026952319524274228) (lf 26939175837705) (lf 26939175837705)) (node (lf 12684992669) (lf 9224254817156718952456) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 1126008766681628698) (lf 6376087583) (lf 6376087583)) (lf 3178789)) (node (node (lf 34636696870935) (lf 725156514947497992) (lf 34636696870935) (lf 34636696870935)) (node (lf 5839118407) (lf 9002893890470824935436) (lf 5839118407) (lf 5839118407)) (node (lf 136355549610152) (lf 891803990382493734) (lf 136355549610152) (lf 136355549610152)) (lf 3342675)) (node (node (lf 163830319906826) (lf 1157532867514368038) (lf 163830319906826) (lf 163830319906826)) (node (lf 130305886822541) (lf 108861181181966) (lf 130305886822541) (lf 130305886822541)) (node (lf 69827109511255) (lf 137447141425202) (lf 69827109511255) (lf 69827109511255)) (lf 9371765723749927010320))) (node (node (node (lf 110512261177481) (lf 7822257243650597011486) (lf 110512261177481) (lf 110512261177481)) (node (lf 135252682408119) (lf 747672307484508168) (lf 135252682408119) (lf 135252682408119)) (node (lf 14564384969) (lf 137447141425174) (lf 14564384969) (lf 14564384969)) (lf 3227907)) (node (node (lf 12147990681) (lf 8855355991966666555450) (lf 12147990681) (lf 12147990681)) (node (lf 12819292319) (lf 1098953083654389768) (lf 12819292319) (lf 12819292319)) (node (lf 778329) (lf 16509747226) (lf 778329) (lf 778329)) (lf 3457325)) (node (node (lf 270353) (lf 1125988426656464904) (lf 270353) (lf 270353)) (node (lf 119310502125765) (lf 78068681195534) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104127639725) (lf 108862791794726) (lf 139104127639725) (lf 139104127639725)) (lf 3244397)) (node (node (lf 846773498580074636) (lf 141304022384690) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 122609439662223) (lf 137448483930126) (lf 122609439662223) (lf 122609439662223)) (node (lf 1144050661371822294) (lf 9076689904751377694788) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 7896017195049270280216))) (node (node (node (lf 614411) (lf 9372026940224896368670) (lf 614411) (lf 614411)) (node (lf 16711622839) (lf 1098953083653931016) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694811) (lf 11006148634) (lf 67626072694811) (lf 67626072694811)) (lf 3211529)) (node (node (lf 1253401) (lf 9372080998813587701818) (lf 1253401) (lf 1253401)) (node (lf 2105535) (lf 9395421196) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 1098968476816916516) (lf 2105561) (lf 2105561)) (lf 3440961)) (node (node (lf 1368103) (lf 10804740118) (lf 1368103) (lf 1368103)) (node (lf 1486237360156401674) (lf 1098956382188814350) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 1657395039200477232) (lf 9076861025044543668262) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3424633)) (node (node (lf 3288719405) (lf 111061479604298) (lf 3288719405) (lf 3288719405)) (node (lf 16174948559) (lf 882795691481792534) (lf 16174948559) (lf 16174948559)) (node (lf 69827243499579) (lf 135253084520516) (lf 69827243499579) (lf 69827243499579)) (lf 9150296715071022415900))) (node (node (node (lf 112161730035853) (lf 9298113870836938735660) (lf 112161730035853) (lf 112161730035853)) (node (lf 137451705696443) (lf 9076545756577952743432) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241820701) (lf 129749620244506) (lf 6241820701) (lf 6241820701)) (lf 3490073)) (node (node (lf 50031738740763) (lf 9298140915524447191126) (lf 50031738740763) (lf 50031738740763)) (node (lf 1459212463857270853) (lf 747674509460684812) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 16443547845) (lf 8707773020082839044132) (lf 16443547845) (lf 16443547845)) (lf 3162443)) (node (node (lf 10920724719606218129416) (lf 10805198874) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 44535388872717) (lf 909805195020877838) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664576181) (lf 108857154650162) (lf 139104664576181) (lf 139104664576181)) (lf 3506557)) (node (node (lf 16174686381) (lf 16510099574) (lf 16174686381) (lf 16174686381)) (node (lf 12544308438262711230532) (lf 1125991174495322134) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 68727732084845) (lf 9003074066341757288518) (lf 68727732084845) (lf 68727732084845)) (lf 7527109337371195686940))))) (node (node (node (node (node (lf 141837671120900) (lf 9150422815860589019164) (lf 141837671120900) (lf 141837671120900)) (node (lf 168229171806259) (lf 5239505895649074839560) (lf 168229171806259) (lf 168229171806259)) (node (lf 14832804037) (lf 129749620244502) (lf 14832804037) (lf 14832804037)) (node (lf 114852675792889672658288700) (lf 137452242026566) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 43432789811215) (lf 7527109347266800336942) (lf 43432789811215) (lf 43432789811215)) (node (lf 4094124061) (lf 74772294025224) (lf 4094124061) (lf 4094124061)) (node (lf 14832853197) (lf 909834881834975258) (lf 14832853197) (lf 14832853197)) (lf 3326235)) (node (node (lf 1286173) (lf 9372026973210245202010) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 882782497342373900) (lf 117111747322053) (lf 117111747322053)) (node (lf 581671) (lf 11006525476) (lf 581671) (lf 581671)) (lf 3391821)) (node (node (lf 101716168335497) (lf 1056794) (lf 101716168335497) (lf 101716168335497)) (node (lf 100344827939109294114897932) (lf 1107963581577969678) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 139104664461525) (lf 1126008766681628722) (lf 139104664461525) (lf 139104664461525)) (lf 3473791))) (node (node (node (lf 4765048839) (lf 6862963501421172195358) (lf 4765048839) (lf 4765048839)) (node (lf 31339772796951) (lf 6124958618387998687240) (lf 31339772796951) (lf 31339772796951)) (node (lf 135254830145734) (lf 1107994367903711254) (lf 135254830145734) (lf 135254830145734)) (node (lf 1056895) (lf 1099008059235991634) (lf 1056895) (lf 1056895))) (node (node (lf 114908697043081) (lf 9371873831031705026614) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341791) (lf 9002902895471056437256) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 1107996566926999578) (lf 8523603999) (lf 8523603999)) (lf 3309863)) (node (node (lf 34636696838159) (lf 1157516372826439688) (lf 34636696838159) (lf 34636696838159)) (node (lf 13826064583) (lf 108861046964236) (lf 13826064583) (lf 13826064583)) (node (lf 137454793089226) (lf 1107976775717503014) (lf 137454793089226) (lf 137454793089226)) (lf 3359067)) (node (node (lf 3020201997) (lf 11141128230) (lf 3020201997) (lf 3020201997)) (node (lf 8707854109071898083468) (lf 8707773007988211138574) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523800631) (lf 16375513138) (lf 8523800631) (lf 8523800631)) (lf 9150566924451595370512))) (node (node (node (lf 109962438312073) (lf 9297996769550045495326) (lf 109962438312073) (lf 109962438312073)) (node (lf 3825655833) (lf 9126985736) (lf 3825655833) (lf 3825655833)) (node (lf 14564368537) (lf 16509747222) (lf 14564368537) (lf 14564368537)) (lf 3318163)) (node (node (lf 30238650343447) (lf 9371873833230728282170) (lf 30238650343447) (lf 30238650343447)) (node (lf 516157) (lf 134149546344456) (lf 516157) (lf 516157)) (node (lf 729121) (lf 747687703600218148) (lf 729121) (lf 729121)) (lf 3227955)) (node (node (lf 1351717) (lf 891801246301208588) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 1098956382188781582) (lf 14564270279) (lf 14564270279)) (node (lf 132507057627309) (lf 8707773021182350671910) (lf 132507057627309) (lf 132507057627309)) (lf 3408241)) (node (node (lf 8707709976289488437388) (lf 17248583748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465229) (lf 3355656214) (lf 5436465229) (lf 5436465229)) (node (lf 113643749955258445950812216) (lf 9002920942854914785348) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 6198817663272125448220))) (node (node (node (lf 42334217707533) (lf 9371765739143089799212) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094124059) (lf 7453223270889304653832) (lf 4094124059) (lf 4094124059)) (node (lf 1126021967399051466) (lf 909818389160312858) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3375377)) (node (node (lf 12416393353) (lf 9298140910026889052236) (lf 12416393353) (lf 12416393353)) (node (lf 1515697) (lf 882782497342177292) (lf 1515697) (lf 1515697)) (node (lf 1925349) (lf 882795692421578788) (lf 1925349) (lf 1925349)) (lf 3178821)) (node (node (lf 3691307015) (lf 111061479538710) (lf 3691307015) (lf 3691307015)) (node (lf 129207314800843) (lf 8707601871202370748430) (lf 129207314800843) (lf 129207314800843)) (node (lf 16846348531) (lf 9076897053841562697766) (lf 16846348531) (lf 16846348531)) (lf 3187075)) (node (node (lf 3288702993) (lf 1318994) (lf 3288702993) (lf 3288702993)) (node (lf 16174948497) (lf 11006148630) (lf 16174948497) (lf 16174948497)) (node (lf 140204713140459) (lf 8707773038774536716358) (lf 140204713140459) (lf 140204713140459)) (lf 6862963500321660567580)))) (node (node (node (node (lf 2483134469) (lf 8043699236229295472668) (lf 2483134469) (lf 2483134469)) (node (lf 33538661834789) (lf 7231754255613330292744) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 909834881834975254) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 1062960569982271562) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 81605370723245044522893318) (lf 9150566940944269787182) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4094009373) (lf 7305793433487435923464) (lf 4094009373) (lf 4094009373)) (node (lf 16980353237) (lf 1098986069003108378) (lf 16980353237) (lf 16980353237)) (lf 3473693)) (node (node (lf 85837127663781805736280076) (lf 9372081032898448162936) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125358554284229) (lf 1098955282677383180) (lf 125358554284229) (lf 125358554284229)) (node (lf 16712081577) (lf 129753378816036) (lf 16712081577) (lf 16712081577)) (lf 3359055)) (node (node (lf 12416524453) (lf 141304022384666) (lf 12416524453) (lf 12416524453)) (node (lf 112713566560397) (lf 8707745986390446866446) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298276040563618513076) (lf 1098989367538040882) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 6862891436130552741904))) (node (node (node (lf 13745036271621) (lf 7822230222052832739358) (lf 13745036271621) (lf 13745036271621)) (node (lf 65424633258023) (lf 639585919380340744) (lf 65424633258023) (lf 65424633258023)) (node (lf 5973401625) (lf 13556596758) (lf 5973401625) (lf 5973401625)) (node (lf 2105599) (lf 1126034055449444434) (lf 2105599) (lf 2105599))) (node (node (lf 7674638256168252833928) (lf 9298140897932261146678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8523341879) (lf 8707773004689676255240) (lf 8523341879) (lf 8523341879)) (node (lf 14967070879) (lf 134148203888666) (lf 14967070879) (lf 14967070879)) (lf 3506473)) (node (node (lf 122058542678175) (lf 88519813513224) (lf 122058542678175) (lf 122058542678175)) (node (lf 44535120453701) (lf 9395912716) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129722466349) (lf 882796791933206566) (lf 62129722466349) (lf 62129722466349)) (lf 3408225)) (node (node (lf 59926403915789) (lf 141300398063666) (lf 59926403915789) (lf 59926403915789)) (node (lf 12322848423588720623630) (lf 9530130446) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 136905775538359) (lf 1126034055449444402) (lf 136905775538359) (lf 136905775538359)) (lf 9372080975723843518480))) (node (node (node (lf 106507) (lf 9371864810638310735902) (lf 106507) (lf 106507)) (node (lf 8120639541) (lf 747672307484540936) (lf 8120639541) (lf 8120639541)) (node (lf 67626206978075) (lf 1126035154961088534) (lf 67626206978075) (lf 67626206978075)) (lf 3449251)) (node (node (lf 47830836371463) (lf 9150566947541339553850) (lf 47830836371463) (lf 47830836371463)) (node (lf 466993) (lf 9224470989938833129480) (lf 466993) (lf 466993)) (node (lf 1827033) (lf 9076545771971115532324) (lf 1827033) (lf 1827033)) (lf 3391797)) (node (node (lf 1315079681179164676) (lf 17248124940) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 14564270277) (lf 747675606019424270) (lf 14564270277) (lf 14564270277)) (node (lf 9298240007368016167116) (lf 9224281855247157641254) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3506545)) (node (node (lf 11142112670088899641358) (lf 108862456348742) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7583965261) (lf 129749620047894) (lf 7583965261) (lf 7583965261)) (node (lf 16712130777) (lf 13154009156) (lf 16712130777) (lf 16712130777)) (lf 6862900449926877265948))) (node (node (node (lf 81000834017446539126980612) (lf 8855274919476792344620) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8254873651) (lf 9224110701968642834440) (lf 8254873651) (lf 8254873651)) (node (lf 137453719216330) (lf 1098969576328445978) (lf 137453719216330) (lf 137453719216330)) (lf 3490065)) (node (node (lf 32437673631771) (lf 9298276018015710412876) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105521) (lf 9395453964) (lf 2105521) (lf 2105521)) (node (lf 1941733) (lf 891802891676336164) (lf 1941733) (lf 1941733)) (lf 3293509)) (node (node (lf 11678318759) (lf 1318934) (lf 11678318759) (lf 11678318759)) (node (lf 128657491869899) (lf 8707610878401625505806) (lf 128657491869899) (lf 128657491869899)) (node (lf 68727597867061) (lf 909834881834975282) (lf 68727597867061) (lf 68727597867061)) (lf 3309947)) (node (node (lf 7583703057) (lf 15839010924) (lf 7583703057) (lf 7583703057)) (node (lf 185823505580115) (lf 891803990382395414) (lf 185823505580115) (lf 185823505580115)) (node (lf 9372081034555501134042) (lf 9224281872839343685702) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 8043564128240474112028)))) (node (node (node (node (lf 1543577607) (lf 8043744272225569259548) (lf 1543577607) (lf 1543577607)) (node (lf 11363716799950966136882) (lf 8707493781512778776584) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103367511432038939215052822) (lf 1098986069003108374) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 115457138711704186634616894) (lf 129755928952906) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 113261375783055) (lf 8043618184630142189620) (lf 113261375783055) (lf 113261375783055)) (node (lf 12685058221) (lf 107761266884616) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 1062958370958917658) (lf 6376087639) (lf 6376087639)) (lf 3440927)) (node (node (lf 990895282853224588) (lf 141303619682337) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 43435608825863) (lf 882782498282045452) (lf 43435608825863) (lf 43435608825863)) (node (lf 136355549839528) (lf 137449960325156) (lf 136355549839528) (lf 136355549839528)) (lf 3227987)) (node (node (lf 6789194545579406164104) (lf 11007172644) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 130306155323589) (lf 7453376396575170412558) (lf 130306155323589) (lf 130306155323589)) (node (lf 9298276040562678857908) (lf 671794) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 8043492064049366286352))) (node (node (node (lf 79791760605864921497911300) (lf 9371765731446508404766) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 135802505322663) (lf 9224011622776840503304) (lf 135802505322663) (lf 135802505322663)) (node (lf 5973286937) (lf 129749620506646) (lf 5973286937) (lf 5973286937)) (node (lf 3162371) (lf 9224480052113669275756) (lf 3162371) (lf 3162371))) (node (node (lf 1482909) (lf 9372080996614564446262) (lf 1482909) (lf 1482909)) (node (lf 12819325111) (lf 9224281838754483224584) (lf 12819325111) (lf 12819325111)) (node (lf 17114587343) (lf 1099008059235991578) (lf 17114587343) (lf 17114587343)) (lf 3260715)) (node (node (lf 270367) (lf 1098966828892192776) (lf 270367) (lf 270367)) (node (lf 12101460473106039095304) (lf 137448349712396) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132507057873101) (lf 7453376409769309945894) (lf 132507057873101) (lf 132507057873101)) (lf 3514795)) (node (node (lf 103915460010125) (lf 2105394) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609439695047) (lf 9076861011850404134926) (lf 122609439695047) (lf 122609439695047)) (node (lf 140204310421719) (lf 8707755023276515573828) (lf 140204310421719) (lf 140204310421719)) (lf 6862900447727854010392))) (node (node (node (lf 5033287691) (lf 9150566932148176764958) (lf 5033287691) (lf 5033287691)) (node (lf 12416639157) (lf 74772293828616) (lf 12416639157) (lf 12416639157)) (node (lf 67626341195803) (lf 909817289648668698) (lf 67626341195803) (lf 67626341195803)) (lf 3383707)) (node (node (lf 10256777031044749778950) (lf 9298239979323086733370) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1564857) (lf 76967558955020) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 909817289648783396) (lf 2105565) (lf 2105565)) (lf 3350935)) (node (node (lf 125355869667493) (lf 10805690382) (lf 125355869667493) (lf 125355869667493)) (node (lf 1663051) (lf 78070828711950) (lf 1663051) (lf 1663051)) (node (lf 9298240007367613317292) (lf 1107976775717765158) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342709)) (node (node (lf 96768768655502) (lf 17248600134) (lf 96768768655502) (lf 96768768655502)) (node (lf 7583965201) (lf 137447140966422) (lf 7583965201) (lf 7583965201)) (node (lf 69827377979483) (lf 9003074065242245660740) (lf 69827377979483) (lf 69827377979483)) (lf 7895918118056491204636))) (node (node (node (lf 94568470151309) (lf 8043699245025388494892) (lf 94568470151309) (lf 94568470151309)) (node (lf 12752224443) (lf 8707610875103090622472) (lf 12752224443) (lf 12752224443)) (node (lf 8389369947) (lf 108856349179930) (lf 8389369947) (lf 8389369947)) (lf 3408153)) (node (node (lf 50031738724379) (lf 9371927887421373104206) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734412161093) (lf 7305649320498383061004) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 9076689887159191650340) (lf 16443613413) (lf 16443613413)) (lf 3408201)) (node (node (lf 22542605918217) (lf 141303753916438) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551710789) (lf 9224119712466432475150) (lf 59928551710789) (lf 59928551710789)) (node (lf 1675405039931916340) (lf 1098986069003108402) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3416479)) (node (node (lf 16174686383) (lf 1126029660020228204) (lf 16174686383) (lf 16174686383)) (node (lf 51132995625029) (lf 11140382742) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298289549712696230074) (lf 1107994367903809606) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 8043600157037493141532)))) (node (node (node (node (lf 2617368583) (lf 9371927859933582409756) (lf 2617368583) (lf 2617368583)) (node (lf 16443220149) (lf 9224002615577585745928) (lf 16443220149) (lf 16443220149)) (node (lf 122060287959238) (lf 108857154650134) (lf 122060287959238) (lf 122060287959238)) (node (lf 9445881521099733975230) (lf 135253487173706) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 82209907429036952849072140) (lf 8043618185729653817398) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 16980091053) (lf 7453376393276635529224) (lf 16980091053) (lf 16980091053)) (node (lf 8523604055) (lf 111056177938458) (lf 8523604055) (lf 8523604055)) (lf 3227941)) (node (node (lf 52228882915351) (lf 1157502079175065608) (lf 52228882915351) (lf 52228882915351)) (node (lf 5302181895) (lf 9076680866765797359628) (lf 5302181895) (lf 5302181895)) (node (lf 1117024664285675688) (lf 909818389160411174) (lf 1117024664285675688) (lf 1117024664285675688)) (lf 3391829)) (node (node (lf 163831125213194) (lf 1157533967026012198) (lf 163831125213194) (lf 163831125213194)) (node (lf 130306960629901) (lf 9002902898769591320590) (lf 130306960629901) (lf 130306960629901)) (node (lf 8121147479) (lf 15838576690) (lf 8121147479) (lf 8121147479)) (lf 8043618164838932889616))) (node (node (node (lf 110512261243017) (lf 7896044219945569435678) (lf 110512261243017) (lf 110512261243017)) (node (lf 135252279746726) (lf 74770146312200) (lf 135252279746726) (lf 135252279746726)) (node (lf 16711885015) (lf 15838576662) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 14295474329) (lf 9298077849736501100602) (lf 14295474329) (lf 14295474329)) (node (lf 17114325175) (lf 1107960283043348488) (lf 17114325175) (lf 17114325175)) (node (lf 778321) (lf 16778215450) (lf 778321) (lf 778321)) (lf 3506477)) (node (node (lf 1319071) (lf 725157614727577612) (lf 1319071) (lf 1319071)) (node (lf 13490512069) (lf 882783596853772302) (lf 13490512069) (lf 13490512069)) (node (lf 130307900154029) (lf 9002902911963730853926) (lf 130307900154029) (lf 130307900154029)) (lf 3309933)) (node (node (lf 1062952877965025444) (lf 891820487016497220) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 999913480378728646) (lf 9224470993237368012814) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1144050661371822262) (lf 9224263857341322543172) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371765728147973521432))) (node (node (node (lf 1155085) (lf 9372080983420424912926) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 1125974681820807176) (lf 12416622761) (lf 12416622761)) (node (lf 67626072629275) (lf 1098968476816801818) (lf 67626072629275) (lf 67626072629275)) (lf 3244301)) (node (node (lf 10330428900450345598984) (lf 9372026963314640552008) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1548473) (lf 1098955282677153804) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 1107975676205875236) (lf 1777825) (lf 1777825)) (lf 3473729)) (node (node (lf 3154452519) (lf 141298250317846) (lf 3154452519) (lf 3154452519)) (node (lf 1486237360290619402) (lf 7231862345302922264590) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13577380161132188794928) (lf 9224434977634488516646) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3449251)) (node (node (lf 3288719401) (lf 141300800831562) (lf 3288719401) (lf 3288719401)) (node (lf 14027448465) (lf 891802890870751254) (lf 14027448465) (lf 14027448465)) (node (lf 1702429936701104186) (lf 137452107808836) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 9297870667660967264284))) (node (node (node (lf 918828892453732493) (lf 9298140892434703007788) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16778756283) (lf 9224119709167897591816) (lf 16778756283) (lf 16778756283)) (node (lf 8389369933) (lf 409626) (lf 8389369933) (lf 8389369933)) (lf 3522841)) (node (node (lf 50031738707979) (lf 9372026971011221946454) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953868503918762827780) (lf 8707610877302113878028) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 16443547813) (lf 111061680865316) (lf 16443547813) (lf 16443547813)) (lf 3244363)) (node (node (lf 92919941079177) (lf 129753177489434) (lf 92919941079177) (lf 92919941079177)) (node (lf 51132458639373) (lf 78070828908558) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028069) (lf 1062958370958917682) (lf 139104933028069) (lf 139104933028069)) (lf 3539325)) (node (node (lf 16174686377) (lf 17248993398) (lf 16174686377) (lf 16174686377)) (node (lf 134704738771141) (lf 107756703334422) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329366109) (lf 9076861042636729712710) (lf 68727329366109) (lf 68727329366109)) (lf 7822257242551085383708))))) (node (node (node (node (node (lf 872488965) (lf 9297996768450533867548) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 630578716367486984) (lf 1482805) (lf 1482805)) (node (lf 16443416773) (lf 409622) (lf 16443416773) (lf 16443416773)) (node (lf 114852675792889672121417788) (lf 9076897071433748742214) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 43433863553039) (lf 8043618181331607306286) (lf 43433863553039) (lf 43433863553039)) (node (lf 8389107771) (lf 9127215112) (lf 8389107771) (lf 8389107771)) (node (lf 16980353243) (lf 107757643005978) (lf 16980353243) (lf 16980353243)) (lf 3375389)) (node (node (lf 33537051025421) (lf 9372063002007264231514) (lf 33537051025421) (lf 33537051025421)) (node (lf 1026937276964864197) (lf 891789696731332620) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16711983273) (lf 1098968476817178660) (lf 16711983273) (lf 16711983273)) (lf 3457357)) (node (node (lf 12416524455) (lf 2105370) (lf 12416524455) (lf 12416524455)) (node (lf 114912724082829) (lf 7305793436785970806798) (lf 114912724082829) (lf 114912724082829)) (node (lf 139104664461493) (lf 111056177938482) (lf 139104664461493) (lf 139104664461493)) (lf 3506559))) (node (node (node (lf 79187223900077411688054791) (lf 8043555122140730982430) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 34638307680295) (lf 639585917232857096) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973401685) (lf 1126008766681628694) (lf 5973401685) (lf 5973401685)) (node (lf 1056893) (lf 16375513170) (lf 1056893) (lf 1056893))) (node (node (lf 7674566190327676371080) (lf 9371900852629469298742) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8523341883) (lf 9076689871766028861448) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 1126010965704917018) (lf 14967070935) (lf 14967070935)) (lf 3408169)) (node (node (lf 52231030431767) (lf 88519813251080) (lf 52231030431767) (lf 52231030431767)) (node (lf 14362935495) (lf 9002902897670079692812) (lf 14362935495) (lf 14362935495)) (node (lf 1941613) (lf 1125991174495420454) (lf 1941613) (lf 1941613)) (lf 3391835)) (node (node (lf 7315234853) (lf 17248337958) (lf 7315234853) (lf 7315234853)) (node (lf 1695823) (lf 111060204470286) (lf 1695823) (lf 1695823)) (node (lf 7986667575) (lf 16509747250) (lf 7986667575) (lf 7986667575)) (lf 9298140877041540218896))) (node (node (node (lf 900812294652559497) (lf 9371783745845017919518) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 8120639543) (lf 1098953083653898248) (lf 8120639543) (lf 8120639543)) (node (lf 14564270233) (lf 16778215446) (lf 14564270233) (lf 14564270233)) (lf 3326211)) (node (node (lf 47830836387863) (lf 8043735281518988918842) (lf 47830836387863) (lf 47830836387863)) (node (lf 516153) (lf 135249057988616) (lf 516153) (lf 516153)) (node (lf 1056849) (lf 8707610890496253411364) (lf 1056849) (lf 1056849)) (lf 3277107)) (node (node (lf 10773132750418941878276) (lf 1157533965281181708) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 119310502125705) (lf 1107963581577740302) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127590605) (lf 111061815083046) (lf 139104127590605) (lf 139104127590605)) (lf 3441009)) (node (node (lf 1433647) (lf 1157560357318737988) (lf 1433647) (lf 1433647)) (node (lf 5436465225) (lf 107756703137814) (lf 5436465225) (lf 5436465225)) (node (lf 13872528070710259286072) (lf 9076707919149887209540) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 6346391615862070296604))) (node (node (node (lf 42334217674757) (lf 7527109346167288709164) (lf 42334217674757) (lf 42334217674757)) (node (lf 67624059232283) (lf 738665111182671880) (lf 67624059232283) (lf 67624059232283)) (node (lf 122060556427466) (lf 91264968343578) (lf 122060556427466) (lf 122060556427466)) (lf 3408145)) (node (node (lf 14563877001) (lf 9371927886321861476428) (lf 14563877001) (lf 14563877001)) (node (lf 1515681) (lf 891789696731136012) (lf 1515681) (lf 1515681)) (node (lf 1990885) (lf 107763145932836) (lf 1990885) (lf 1990885)) (lf 3195205)) (node (node (lf 10846928735012546469894) (lf 141300800765974) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 119860593524939) (lf 90169483231246) (lf 119860593524939) (lf 119860593524939)) (node (lf 137455464251635) (lf 9224471006431507546150) (lf 137455464251635) (lf 137455464251635)) (lf 3219847)) (node (node (lf 7583703085) (lf 2105426) (lf 7583703085) (lf 7583703085)) (node (lf 50033618231379) (lf 1098968476816801814) (lf 50033618231379) (lf 50033618231379)) (node (lf 139105067229403) (lf 111063962566726) (lf 139105067229403) (lf 139105067229403)) (lf 8043555121041219354652)))) (node (node (node (node (lf 4630618117) (lf 9371864809538799108124) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299827) (lf 7305541231908302716936) (lf 64325524299827) (lf 64325524299827)) (node (lf 47834326425623) (lf 107757643005974) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445872513900345000124) (lf 13556662346) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 113811198713999) (lf 9298140893534214635566) (lf 113811198713999) (lf 113811198713999)) (node (lf 8389107757) (lf 7453367386077380771848) (lf 8389107757) (lf 8389107757)) (node (lf 14832803997) (lf 1126007667169984538) (lf 14832803997) (lf 14832803997)) (lf 3490077)) (node (node (lf 10478164998020239958028) (lf 88520082333708) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125358554316997) (lf 1125976880844259340) (lf 125358554316997) (lf 125358554316997)) (node (lf 16174882985) (lf 9003074047650059616292) (lf 16174882985) (lf 16174882985)) (lf 3457359)) (node (node (lf 11342749833) (lf 141298250432548) (lf 11342749833) (lf 11342749833)) (node (lf 130306960629963) (lf 107761669537806) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298276040563618382004) (lf 1107996566926999602) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 8043483056850111528976))) (node (node (node (lf 22541666230281) (lf 8043591150937750011934) (lf 22541666230281) (lf 22541666230281)) (node (lf 65424633258007) (lf 8707502788712033533960) (lf 65424633258007) (lf 65424633258007)) (node (lf 8120901717) (lf 1098989367538040854) (lf 8120901717) (lf 8120901717)) (node (lf 2105597) (lf 134156257230956) (lf 2105597) (lf 2105597))) (node (node (lf 1286297) (lf 9371927874227233570870) (lf 1286297) (lf 1286297)) (node (lf 4228243487) (lf 111059801817096) (lf 4228243487) (lf 4228243487)) (node (lf 14967038159) (lf 135247849734170) (lf 14967038159) (lf 14967038159)) (lf 3162411)) (node (node (lf 999903581619609742) (lf 1157554855733985288) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 48933166964805) (lf 1098955282677645324) (lf 48933166964805) (lf 48933166964805)) (node (lf 68726792233005) (lf 8707745999584586399782) (lf 68726792233005) (lf 68726792233005)) (lf 3440993)) (node (node (lf 90673421238059478307602444) (lf 141300800766002) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912858300615) (lf 1098956382189273102) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204444672215) (lf 1126035154961088562) (lf 140204444672215) (lf 140204444672215)) (lf 5829873772398985314328))) (node (node (node (lf 5033271307) (lf 8043735266125826129950) (lf 5033271307) (lf 5033271307)) (node (lf 3825541145) (lf 882780298318921736) (lf 3825541145) (lf 3825541145)) (node (lf 52232909905995) (lf 747687700647411738) (lf 52232909905995) (lf 52232909905995)) (lf 3482023)) (node (node (lf 47832447049751) (lf 9298140900131284402234) (lf 47832447049751) (lf 47832447049751)) (node (lf 1056825) (lf 6051171644292049518604) (lf 1056825) (lf 1056825)) (node (lf 1827025) (lf 9224119724561060380708) (lf 1827025) (lf 1827025)) (lf 3424565)) (node (node (lf 1315079681447600132) (lf 1157559254048997388) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 13490495625) (lf 78068681228302) (lf 13490495625) (lf 13490495625)) (node (lf 9298240007368016167084) (lf 1062940778772971558) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3539313)) (node (node (lf 97318524477583) (lf 1062958374515998790) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 213014) (lf 5436448785) (lf 5436448785)) (node (lf 16712114393) (lf 1098986069003223108) (lf 16712114393) (lf 16712114393)) (lf 7379409283991684235292))) (node (node (node (lf 95118293082253) (lf 9150422824656682041388) (lf 95118293082253) (lf 95118293082253)) (node (lf 67623924949019) (lf 7305658325498614562824) (lf 67623924949019) (lf 67623924949019)) (node (lf 137453853434058) (lf 1107976775717404698) (lf 137453853434058) (lf 137453853434058)) (lf 3522833)) (node (node (lf 50029859676187) (lf 9372062994310682837068) (lf 50029859676187) (lf 50029859676187)) (node (lf 2105505) (lf 1098955282677186572) (lf 2105505) (lf 2105505)) (node (lf 2007269) (lf 8707755005684329529380) (lf 2007269) (lf 2007269)) (lf 3342661)) (node (node (lf 12215189671) (lf 2105366) (lf 12215189671) (lf 12215189671)) (node (lf 1679437) (lf 91268994875406) (lf 1679437) (lf 1679437)) (node (lf 66528305913909) (lf 107757643006002) (lf 66528305913909) (lf 66528305913909)) (lf 3342715)) (node (node (lf 11879702701) (lf 17248911468) (lf 11879702701) (lf 11879702701)) (node (lf 185823505596499) (lf 909818389160312854) (lf 185823505596499) (lf 185823505596499)) (node (lf 9372081034555501134010) (lf 1062958370959016006) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 8043591149838238384156)))) (node (node (node (node (lf 2617319431) (lf 8855419025868775440412) (lf 2617319431) (lf 2617319431)) (node (lf 11363716799950966136868) (lf 76974940848136) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 135804250415303) (lf 1107993268392067094) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093889002893577273406) (lf 9003074068540780544074) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 113261375897743) (lf 9297996781644673400884) (lf 113261375897743) (lf 113261375897743)) (node (lf 12685058205) (lf 9002893888271801679880) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 13288128538) (lf 6376087631) (lf 6376087631)) (lf 3490079)) (node (node (lf 1302559) (lf 134151224172660) (lf 1302559) (lf 1302559)) (node (lf 5839069255) (lf 8707745985290935238668) (lf 5839069255) (lf 5839069255)) (node (lf 131956697792680) (lf 9076897052742051069988) (lf 131956697792680) (lf 131956697792680)) (lf 3277139)) (node (node (lf 3959791627) (lf 17248321572) (lf 3959791627) (lf 3959791627)) (node (lf 130306155323533) (lf 891790797048430606) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023543) (lf 134148203888690) (lf 2023543) (lf 2023543)) (lf 6862963493724590800912))) (node (node (node (lf 79791760605869319544422404) (lf 7379535385880762466334) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 104465954168998) (lf 74768535699464) (lf 104465954168998) (lf 104465954168998)) (node (lf 8120901657) (lf 671766) (lf 8120901657) (lf 8120901657)) (node (lf 3187075) (lf 135256305746036) (lf 3187075) (lf 3187075))) (node (node (lf 1745053) (lf 8043681238323460374586) (lf 1745053) (lf 1745053)) (node (lf 12819325103) (lf 1062924286098554888) (lf 12819325103) (lf 12819325103)) (node (lf 14966972575) (lf 1126029657402867738) (lf 14966972575) (lf 14966972575)) (lf 3309867)) (node (node (lf 270365) (lf 1157559253780561928) (lf 270365) (lf 270365)) (node (lf 12101460473106039078920) (lf 78067070582798) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 132507057873069) (lf 891803991187963942) (lf 132507057873069) (lf 132507057873069)) (lf 3539297)) (node (node (lf 130303739076749) (lf 141303619682354) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 134149948997646) (lf 113813078204559) (lf 113813078204559)) (node (lf 135805995245751) (lf 108864805060676) (lf 135805995245751) (lf 135805995245751)) (lf 8043492068447412797464))) (node (node (node (lf 221195) (lf 9298140884738121613342) (lf 221195) (lf 221195)) (node (lf 12416639145) (lf 1062924286098096136) (lf 12416639145) (lf 12416639145)) (node (lf 67626072694859) (lf 90165456699418) (lf 67626072694859) (lf 67626072694859)) (lf 3424519)) (node (node (lf 10256777044238889312262) (lf 9372026955618059157562) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1564849) (lf 882782497342144524) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 90165456814116) (lf 1810593) (lf 1810593)) (lf 3375425)) (node (node (lf 125356406538405) (lf 17248141326) (lf 125356406538405) (lf 125356406538405)) (node (lf 1486237360290627659) (lf 1062927584632979470) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1974385) (lf 129753513033766) (lf 1974385) (lf 1974385)) (lf 3252619)) (node (node (lf 104465417232526) (lf 1098987171535028294) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448525) (lf 747687700647411734) (lf 14027448525) (lf 14027448525)) (node (lf 69827377979451) (lf 9076861041537218084932) (lf 69827377979451) (lf 69827377979451)) (lf 8043492070646436053020))) (node (node (node (lf 112160656195725) (lf 9371864818334892130348) (lf 112160656195725) (lf 112160656195725)) (node (lf 137451705696443) (lf 91268592222216) (lf 137451705696443) (lf 137451705696443)) (node (lf 6241869853) (lf 111055640870938) (lf 6241869853) (lf 6241869853)) (lf 3424537)) (node (node (lf 32437673615371) (lf 9372026966613175435342) (lf 32437673615371) (lf 32437673615371)) (node (lf 42336097181701) (lf 90169349013516) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676933) (lf 9224263839749136498724) (lf 15906676933) (lf 15906676933)) (lf 3457353)) (node (node (lf 26940786647049) (lf 137449758998550) (lf 26940786647049) (lf 26940786647049)) (node (lf 42336231399437) (lf 882783596854001678) (lf 42336231399437) (lf 42336231399437)) (node (lf 1675407238955171892) (lf 1126007667169984562) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3441021)) (node (node (lf 11879686313) (lf 1157562559026380908) (lf 11879686313) (lf 11879686313)) (node (lf 64327135158341) (lf 1098969576328445974) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372076526007534436538) (lf 1126008766681727046) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 9371765730346996776988)))) (node (node (node (node (lf 4764852231) (lf 9372026939125384740892) (lf 4764852231) (lf 4764852231)) (node (lf 16443154597) (lf 639585915353808904) (lf 16443154597) (lf 16443154597)) (node (lf 135254830153943) (lf 1062958370958917654) (lf 135254830153943) (lf 135254830153943)) (node (lf 1153061709118423230) (lf 137452510462026) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 82209907429036952849072136) (lf 9371783759039157452854) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564735) (lf 891787498513547272) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 1062960569982205978) (lf 6376054815) (lf 6376054815)) (lf 3260709)) (node (node (lf 34636696870927) (lf 88519813021704) (lf 34636696870927) (lf 34636696870927)) (node (lf 5839052807) (lf 9224254819355742208012) (lf 5839052807) (lf 5839052807)) (node (lf 16846266603) (lf 91264968441894) (lf 16846266603) (lf 16846266603)) (lf 3424597)) (node (node (lf 163831125229578) (lf 1157536166049300518) (lf 163831125229578) (lf 163831125229578)) (node (lf 8707854109071898132676) (lf 9076689875064563744782) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8121147447) (lf 1099008059235991602) (lf 8121147447) (lf 8121147447)) (lf 9297996761853464100880))) (node (node (node (lf 92369178460297) (lf 8043618172535514284062) (lf 92369178460297) (lf 92369178460297)) (node (lf 135252682399910) (lf 882780298318888968) (lf 135252682399910) (lf 135252682399910)) (node (lf 14564384921) (lf 1099008059235991574) (lf 14564384921) (lf 14564384921)) (lf 3260675)) (node (node (lf 14295670937) (lf 9371864826031473524794) (lf 14295670937) (lf 14295670937)) (node (lf 12819226783) (lf 1125974681821265928) (lf 12819226783) (lf 12819226783)) (node (lf 761945) (lf 1126034055449444378) (lf 761945) (lf 761945)) (lf 3522863)) (node (node (lf 1319069) (lf 88520081489932) (lf 1319069) (lf 1319069)) (node (lf 110514274869385) (lf 891790796242731022) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091621) (lf 9076689888258703278118) (lf 139104396091621) (lf 139104396091621)) (lf 3342701)) (node (node (lf 1062946280693858444) (lf 107762944720964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8191291231262545068174) (lf 9224480000436622770190) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1117028513516011702) (lf 909834882371895364) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 8043618169236979400728))) (node (node (node (lf 15944059559941) (lf 9371765736944066543656) (lf 15944059559941) (lf 15944059559941)) (node (lf 16711622837) (lf 738665109035188232) (lf 16711622837) (lf 16711622837)) (node (lf 104576584825608357357895706) (lf 1125990074983677978) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293453)) (node (node (lf 10330573028833030774806) (lf 9371873843126332932172) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1548465) (lf 1107962482066112524) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 1125990074983792676) (lf 2105553) (lf 2105553)) (lf 3506497)) (node (node (lf 2751782919) (lf 17247387670) (lf 2751782919) (lf 2751782919)) (node (lf 120410416455883) (lf 7305649321597894688782) (lf 120410416455883) (lf 120410416455883)) (node (lf 1153054011597390000) (lf 134151559610406) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3473785)) (node (node (lf 3288719377) (lf 17248632906) (lf 3288719377) (lf 3288719377)) (node (lf 14027432137) (lf 909817289648668694) (lf 14027432137) (lf 14027432137)) (node (lf 1702428837122097210) (lf 9224471022924181962820) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 9371657643955939688476))) (node (node (node (lf 1171471) (lf 9372026947921477763116) (lf 1171471) (lf 1171471)) (node (lf 16778772667) (lf 882780298319118344) (lf 16778772667) (lf 16778772667)) (node (lf 6241755165) (lf 134148203626522) (lf 6241755165) (lf 6241755165)) (lf 3244315)) (node (node (lf 10404224882845128286218) (lf 9372081014206750490710) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1459208065542299652) (lf 91268860657676) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 15369543845) (lf 9002920925262728740900) (lf 15369543845) (lf 15369543845)) (lf 3260747)) (node (node (lf 11342766245) (lf 141303082745882) (lf 11342766245) (lf 11342766245)) (node (lf 59928551661581) (lf 1062927584633176078) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104933028053) (lf 13288128562) (lf 139104933028053) (lf 139104933028053)) (lf 3359103)) (node (node (lf 32439284441139) (lf 16778535034) (lf 32439284441139) (lf 32439284441139)) (node (lf 14564368581) (lf 108856349179926) (lf 14564368581) (lf 14564368581)) (node (lf 68727329366077) (lf 9224434995226674561094) (lf 68727329366077) (lf 68727329366077)) (lf 7896044218846057807900))))))
set_option maxRecDepth 524288 in
private def p27858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18c445980bb125e10ac1a4834f0c6622c40f583c30e8e193435489d1084610dc3de803d10be14140bc442b84a2094c42f803d0f79108e05d892f06920d3c3168633116207ac1e187470c9a1d6c33b89110c6222cc31788b50c4617242e3856d0846224c07080bf0f790f0e05d862d0c6622c431184df09aa13442ae83cd07920f5445188a50f360e9405183c283d707ac0f6885f00761e6a211c597017618b426d84d106922744211841311510cce05d862d0c6622c431788b5060a228c294834f125d06be1ea80a0817713b40d7862d0c6222cc319862f09b61354268854d017610ac2178433086e22a445388a10f7a0c1420480bf0b1a158420f40bb8c6618bc0d7854d0a4e18b431888b3116a188c26d84d509a202ec2b4856b0ada229c4498409017e0304179838b060a1ef43fb88a10272120414883330c961a243b9810b0c0e119c457845b08ba2772199c62d0c6622c41e886311166094c09c862309b6134433a86f50eb2037c19985c70826165c20f88a88177149c3168631116618cc458862f116a188c26f82ef05da02ec3fb813709020a447878609059a094412987730ef6217c3de864b0ca21d14347855d021e0f441ea805d11421e6c01e80ac817718cc31781af0a9a153c293862d0c6222cc45886231e2217243ac875b0ec2192c32686510ee61d1c33d80bb0f7a04e407180291e121e6c78ac1ed07aa157205dc62f0c5a22d431180bd0176229c44984791e270a2c3044f1184a609343de80bb11253c3e14884810b921824786c7591e171dd43b94f0989be0bbc176807101593c1e1fc87090eb13c160088efd06053c0631886330a293bf637786a3029d26de350889f8e521bb233ec6530cf906be27285270c5a18c4459862f116a188c77e8145035e224c0ac856d0516093429e821711461b3c23e864d0eee18220d7cefd1dfe06bc28f852109ca18b431888b30c6618bc45a84df05c60b6c13b889f136e15ac4538f011dba1554781c1510a293c0631886330a253bfe27484e50c6218bc10f858c9dfb18b431888b30c5e22d477e88930ada1394274858d13f13bf627484e50c6218bc17482e30172162c11046bb8c5a18c4459862f116a15ac2b688a7051f02e444941af8a3e139402e85270c5a18c44598633116218bc45a82e305b605140db886502b2079c14781af0d7609dc327889f0d1a26dc2b588a7017e03043de87f70272280e240810e936f280c13689b69df725240d28992822b135417782e302293be61368e769def0fbc38bc0050e2e1d0431f4ef59c861c5232cc7650cb13bce22b83ec9de309b410142a98552090416847e99de20a1c14187e89de31f941478806848f10ac3148247055216847744ee187be3b82399c733021d04be16d84d1025d3bbe27981549dcf1324773872e9ddb132430a877f0e553b7e09f84891dbd3bae36682169dd30b4436d8ee78c9a1d6c2e34ee589e6055a771c56309d53b8618283529dbf12a427143bf87b212a476d83bf09c60d7c220830e9dbb0c1424583a09db7120c242830e9db31b6416843bf87b20efc2714ed78ac216f2095c13d02550efe19d83be9dab15942dd4ed384da0812768c6530e6d3b3e0b482369d9b19343ad473389921a243ba872c892704fc249807302291c263ba871c8d7b194439984c8870b0a3c23e852f035e0e1435e87350e111dfe3c0877e8ce31d9c3384ecb82e20652764c7750d993b1e22d83ed1d8b040c38a867f8eae19fa761c4f106193b0621783fa9d7f101c1104ebd89fe05620fbc1f7052a05440dd4ebb82823aa426d82f09d73043c10b868b1d6f1d743674eb58aca13aa759c151052a0882758c51f09da13aa757c51f09d53ab63a086b48c83040c34086410d6a067a755c3591cc339840ce444789ee13aa074c141088e03a2754c14101d13a9e1ad8ea58dfa1c5274fc2911d3d3a8e3ab86628da71e043694ea186de0d6a30cc6250c313a7e313848105a2043c36c8e9d8eea1a2274dc62b0ab63a6616887490e961b7274bc7150ed31d5c3b44e9589fa13aa391c7810e451c363a187810e193a4e1f687198e3215dc32287528e731d9439c4e9189e6087c0ac46738e8219ca747c2ed05b6074a746c4df05de0bb403880a88c7718ec0024e7b80a6072c0cf46b99cce19fa324c6490d71397635b8643800a19143214e5386ba398472346618ece1982378c6f10ece1c4a37ec7570df917b6317862d1cba394c73d85ec8d67004431ec6b3029618f434e46a38c921a8a729ce53136939e6319862f1cf13a2e1c6830e9d1339bc3574e879cb21c42726c0051c9a053a742c56d0ad63a0e1018e819cea0fb273fc7290e3139f63a087169ca7394c73dc5651c7d39e61c5854c9ca7112472e86310c5e18b42f782631cf2088c7294e799c7e18c431685bb0816279c73bc3ef040a39d638c87290d9139ce11589749ce31b04737c7650d3539b610882029cd71d043634e6986b6001437e8e678eae18ea732c05b06b5398e008814a9cc31adc380c7290e01397e1ba835a9cbb18bc31684d509a213a42918e4908ce17c272dc6fb1cb31d943724e578146025272ac305073d394e2de8e3e9ca30534727c0051c9b1a6c3b286349c97069c4cb4e4985c60b6c13a4e4780ae067a722c7670de1390e3ab86b29c8314144ea4e3f8a0627f271ec40b07d138ee1e881eb0ab5) (q (ReplayFast.packedGroup 6 0x1be0f380870c5a18bc478863311d601bc43b852b1d2227c205ec0870c5a18bc478863311d602f40a888770a56087c4f840bd8c6618b447583d503da04ec0f3805d028a18c4477862f11e2188c44c828b049a04943e082170d9a1b3c325864d0cce1b64345809d05a202f4501880e817b01fc318862f0c5a0bbc05e812f024e213408f898a824b18c431688ef086e093431788f1051618cc47583d503da04ec0f3805d028a188c26882ef05b6085c366864b0cce19d436c809d01be0b4403f812502622132113c4df05de0bb401d80ac83cf021c318862d11de18bc478863311d6089c44c85950b3e05440f38877101e14ac4f880c10ad623822cfc4f31e0116563168227043e22620f3c62d044e2264043862f11e218cc47584df05de0bb40a8818f10ee02b40f387a28b1f13cc319863102fe14522a8c58f1341089e318862d11de093431788f10516081c279863311d6137c17782ed05d20b6c2a8858d0ac214540c7817f015a08e43d18073027607b41ea859f137226ac1138e9a8aa318b431788f10c621544477458f847215561168072851f15b444c40878aaa021c3178633066618c4147815102a7054c28a45558c5e18b431888ef11e2226421985518ada27e2147c62f0c660a3c199451d85fe26dc0a544338c6618c431784f50b1a13a42a643c38d121dd433a40878c6218b4477862f11e2021c2b683c31131021e317863306660174293862d11d6188c26f84d105da0b6c276854d0a3e1484219880f00de1e8c09d81ed07aa15743a686510cda027403f81d70782222c04388de886718b431788f10c46135426882e305b604dc24082910c121dec328868f021a09ec23588bf01ea239a215c64f0e910f0e316862f11e218c4477856b01722382199c55509ca1542147c2ed05c606ea0f5c2ed05c606f20f3c105034214ac030807d129106be318862d0b79049e2ca84e70b1d02ee276851280e718b431988b1035e22841e88631116618bc45a833310ca14ac31181e70aba1d2432787310dba1d1c3268677051e02ec4f8856d112607ac3de8253027201cc21980c101be049c3fb43338c5a18c445981af017618bc45a82ed05c60ccc2b68893037a18cc318815302a21472199c62d0c6222cc0f587bd04a60a3c31988b1035e228421983d1017618bc45a862309be13544f885c90a521d7c451864f0dee0f0c19b833305e60e921e1c62d03d61ef40d788a1005200c4784879a83d701cc3168631116606bc4508433017618bc45a862305da0b8c21583c3017e02f444987f7051609342e481eb0eb2071432581451dd50f0e039862d0c6222cc31783c3116910ae14780730c5a18cc4588631116602ec31788b510ca14ac4f883c38ada02fc449428f8c6618c40d7828e866701743168633116218c445981af114210cc1e8862304a617243ad864d03d604e433487f700de1e6c0f680a083d701743168633116218c445981af114210cc31788b50c463c3c19985290f3601c44514073835e3b0c317862d116a18c445988a70ad618cc45881af114202ec26f84d505d207ac45183a500ba108c4f8852b10ca01c4039879b0fee0f0c128824d10be3acc44944238c6618c4147c4ef0a2507ae29482f5138106be05d862d0c6222cc31988b10c5e22d40d781eb114614a414788a70ad627c420d89c109de1454005859502e6081c4d882010d82087c31b89930d36053220dc4fb061d0a3e3168633116218bc45a81eb114614a431888b3051e10aa0f5c6330c62136c26a81eb08360c1428a84ef0811106e3168633116207ac42f81af005218bc45a84db05d2106c29588651e121e6c0178422883718bc31688b50c6222cc453856b06de02ec4f884ef083507ae0f580bb0d7627c41b785090dea106e0d7832b017618b4318862f09b613442ca858b040e15844f989e31362080436086370dca1d144e0833d13a2106c20688a88e8b002c17f46f583d61aec215c62d0c6222cc31788b50c461bd405c80b711261fdc1268f0e83d706bc01480bb0c5a18c44598633116218bc45a84df09aa14ac21588651e121e6c0f583a500ba01cc3fb83c3114e1bd4199828f8ada0a3a37ac62d0c6222cc21b80b30f790cce317862d116a0a44240863311620f540f6813b0c6222cc31182ef06650f0e317862d116a0a44240863311620f540f6813b0c6222cc31182ef0ad610bc199c5c90eb21d6c325864d0d1219a4397810d013a1324090807f025e20d20f5c62d0c5e22d421586311166188c1798305114e15ac21784790b921d64325871d07f5049e317862d116a188c26882ef05b6120414884c905a2049c0968834835f02ec3168633116218bc45a84df09aa0f0c295852910ca228c21581eb06660e9402e807100e61e6c3fb813b03da120414881af0cce192c344810e885718b431888b309b60ba4129842b08473aa43de41eb8c5a18c445988a7085e18bc45a856b0c6622c41e18529114614ac43280bb0c460bb417185c90eb6193433481eb1e1224dc3cd84ef03da16540d78f03038907ae31686311166229c217862f116a15ac31185c90eb61934334863311620f0c29488a30a56219405d84df09aa07ac0d7834f074906be02e80710f3604ec0d743c3817618b431888b30c6622c431788b50c4624bc1a4834f03d60f0c3a3864d0eb610ac21188a70ad610bc2e444238c5a) (ReplayFast.packedGroup 6 0xa4424086311212188c26a8515051e0184031887f017a05441d2889b0a4e1bb2147c137021d08de3168633026e18c44848675046e1f0c21b825301bd08de3168633046e226c3ac863112120bb417482e305b63aec3c080bf12e623e4217828f04a2218c01e8422851f18b431886331212188c3c085c8846f19d431686330c62242411b87c3051e10bc05988f8851f18b4319863112120934317890b0ada1d6431185c8846f093409b843701bd0306317862d0c66242c318890900ba1eb43e18139086e094c11b888b046e18bc3168633121618c448480c1113615b41478972846f18bc3168633121618c448480c1113615b443b885b0f5a1f0c129843700ba188c17482db018a01cc11d85970b8a1d6432586890cf608dc40f467b827212043a342378c5a18c431989090f5a1f0c12984370c4618bc48580c1113615b443b885b018a01cc17482db0476165c2e287590c961dcc366828b05c6085414780b7131623e423c86050ba609bc43240c1846e18cc31882e905c603042c786f5044118de3a586aa886704e421940c185d2030411b82e30b1e0882060c173040e18b4319887710b618c448487ad0f86094c21b81390c5e242c31182e905b615a410f81eb113218dc06280730476165c2b085c50eb2192c27780c1103e1204148875a8c6f18b431886331212094c21b81390c46037c4af895d12c219ec0088651029a1d8434d85c50c6e165c360879b04012266316863310ee216c3d687c30c6218bc17482db09f61aec2c58561047601cc062879a912718c43168ed68f3718b431886331212136c2688975083e1e6a33bc75d0ced222e40f84810e8e0f0c06f48838db60b4243bc4d105de0b6c096486584f2235a11bc62d0c661eb43e1896f0c6618b426882ef05d20b6c096823690bf0ba41718220846f216c062823700e521362788512906b04e407180a1101f19dc3ae86688fef117448247818c5e18b4319890b0c6224242b5856d11f202fc44d46d18f021b423d6c05d05de18bc3168633121618c4484862309aa134416d80b3016202bc09688f91136049c40f885b08f215ac14589150e8e262c34780ef0ca224143bd879188d2174c302475b8c46137c26a86890ee61d1c304805d0a4e0e923a4c7350cf51d1e148810e8ddb15b478940bb8c6618c405d46938aaa1caa335c4c90c9f19dc3ae872e8b2b193c33545558f021a4a2a8c4f7061d07ae27781ea8867038c1e1810e83d710cc3178631010e1554319858b09d215842a681eb02a615420f5c6330c5e10cc318858b09d21534093821f03d601ba219c0870aaa1654219464582fa1e8a2cac4ef02a510ce03786330c5e1b94039843309ce13a42b0854d0aa2136c268841f0c8a1652219c6e500e601bc26d84d1035e107c2ca86450aa202e421946e585d20b6c11b46458c6618c4316875a8aab01bc31986310c5e0ba416d84ef0a2a144c0b9832b0fee191437286ed0b1a15844e387470b1e08e42aa899a8e8f27040f5c1eb08351bb603784ef0c6618c428a851306561fdc0b986450dca27043d6841b8c6618bc316841b0e92242a372c2ed02e613bc03786310c5e18b426f82ef0dca16342c580c1040e087c1f881eb00f602b43a389931292051c03480650f211b960b9806f09d215842b186e5040e087c376880e8e8f0bb417181c508361d1a407c92f13ee264c005814d0d3618dc3608ef08dcb158c2b084e90c6218bc09383f1101e24bc4f189f700160c0437286370e220fb422d897e901f01bc376c37509aa134417482db08d208ec1b5807313c208bc4b3464580de18c431784d509a226c44d683750c8a26bc4c7821f1dfe16341b5856308d1191603786330c5e18b4008880f07e20c0437686450d42052c4d8852d0a5e242a407c6310c5e1354268858b09d2158c4d88375135e11a41b547f78c6618c431784330a9a13a405c858a8f83115c77c47bd88b63be20a3c011028e26dc1804551936227cc17482db0aa11eb610f81ea8f4713f40ab475b8eb614a4484879b8b4223f23adc6310c5e18b448685a111fd0306318862f0b1a03042c547498a5a220a3a3c62f0c5a18cc48584df05de0bb417180ad038a1eb444180650a5a252220dc6330c5a106a37bc6330c62146a2cac9b91ce626aa20dc5290a5e21fa147c6310c5e02dc05a812683cf18cc31884df09b60d4c2894087880e106a037c62d0c5e23c403780870c6623ac0f3852b03d621da0f3c06f010e18c431688ef0c5e23c417482e303ce088414789f083cf16540b981e68deb13bc28a4595810e01bc4c9862d0c6223bc31788f10dea23842b589f1024e106c211820713820cac008859505fd1bd604389b100de264c316863111de18bc47883f10dea270400883030b3e1b94103856d0c6e27c4360871109de16342b0856313c627cc4fb83eb07da16842ec82048deb021c03786310c5a23bc31788f10d7622642b6840713e11aee17482e31d7d19be1a7830a8b3f0c0c2cac9b70299079e2778f0082a718cc31881890a2904c6329866e817b0bb4037862d010e18bc478863311d60b8c0e288770a563bea037c06f1dde02f403786310c66054a05ecee500df079c316863111de18bc478806f0ada15ac44c88e102a2030403d406f83ce01740a286310c5a23bc31788f1017a1e8c037880f00f61204148815111320934092c1371d71))) (q (ReplayFast.packedGroup 6 0xfba35dc5db0bb2045234dc2ef11ea175c47942ef8c5e18b446088c50baa230a097c05b1d550226176807f05b6075c1aa84d509a20b8c13d846b0172022434d88c081130d5426a84d108d60bbc03f812f0d3620fc04488868d7325340d489ee8d5721ac2eb887c8d37261c22e8a008d332394471852b10e9198e08c801b011a001473386628d2704dc12780e28d1f00c40f28061106915e62bc858509d51a261ef848509c51a1e272855c8ab718ac2ad41e183c21562337c589091a183a12fc62f04be16042e8466d8522181a32ac4f10cdd194e27b830a85531324349812883ef0a2c31381db0a5e0aa40fb864e821f04ec031847f021d194609b828d00c2043a327c62708f215c430440ff800a1ae407f43f984a610dc264864f01bd0456317862d05de135426882e305b609d409688db10ba02e41fc85650bde04542f8464d8aca17ba325c6330c620cf4426425184a205ea311c38d00ed17b639a866c8b4307b41ea809c8abb101c186442f8ac2106e27784ea87f318bc3168631121a136c26882e905b6107c11d88ff00e616840678974870312043a383810c110f2e19f830a87031dec11bc7350d1d089e2b084ea83ef3c2c36c41eb89f613aa037c06f103a202407d87de80df01bc42380ef11a10456291846682170c141d240b9817209c413589ba818313542688466817b194c34c40b9931a09b44bc40ad9d321572037c0f501da2162034c271033900e6319862d018200e408a881e80730304317862d0c66242c318890909be0bbc17682e905c60b6c05c80ad1d761eac3e1803900de018c48e802f10c607ac4a7856d113607dc199841b129100e631686310c66242417682db05c60ba405c8ebb0f86094c21b84df05de030405687ab007218bc4858291090202f42b588f9044e3b7446e803100d102f626f80c1007213541d185270c5a18c4319890905da0b6c17182e901723aec3e18253086e18bc48586231e1d02e63168633005202f447c810b0f8618bc48584810522089c3188909086e02e2034c13700d1042e11380390c5e18b4319890b0522120409b80c10c62242431184df09aa0bb41718781017e226c085868b0d1e193432886cf0ef61a6c30481450a4e07143554227807218cc31684d509a20bbc16d8226817b00e4316863309aa134417782db017a089e096885b01de119c48240bd8c5a18c43198909085e18bc485856b00720a4424081370182188c26f84d502161a2c347864d0ca21c7c3bd83fb0c120bcc1d0806f03d60dfc4a740b9826e094c034c0e30786042a01cc3550c6618b401c89050c5a18cc16d84d105de04b442d849b01de18bc4858291090204dc171810b0d0e1954392845f0ba6176443240398c5e18b4319890b0522120409b803900d21f0c3c0810b13161a3c328877b046d01a6316863305b6134403482ef025a216c31784db09aa031c06288fd00e602e4234841f0a4616dc2f740b980d218b431982db09a20bbc096885b018a031c3188909086e00e4224862f12160a44240813704c60e0405c88f90ad6042c34589790c9a39dc38f83f8817318b431982db09a201a4177812d10b618bc48586311212188c26d84d5086e094c06380c511fa01cc20f84690b2e16dc2e984eb017215a42b68409113613fc35d40b9852212043028f0d0b8900e6316863305b6134403482ef025a216c07688d7023a18bc4858291090218c4484862309b60b8c13c85d3007223e405c80b311361f0c2b6824d086e031c30288fd0ee6107c32585970eb2171201cc62f0c5a18cc4858291090204dc06086311212188c26f82ef05da15ac21786050ee61ddc3bd864b0c9a194433a872d0e3e1a3c26483fb0e8e0dec05e835f11ee0f2c1e387ab11ba02b411380390052218c3e1825101c50e0617182db0a4609ea11bc2910902188c26a84d10ad21e42034c62f0c5a18cc4858481046e192c03486230c6224243b983810a4e1bb444d82910c1215a442f4381846e192c34485ed070218b431980c105c60bb403481c5035221fa1c0c62d0c66030417182ed00d2071477d887e80d318cc316862f121618c44848291046e192c3b984810c4601a429386090ad623e437680b9113501a61c082370c961c74317862d0c66242c24080c10c62242426f84d500d20e94179830511f215ac760406980de01a411b864b0d1217b2034c0c10c6618b417682e300d2070443f46cd89fe0c32355c3a3083601ba1c0c381031e1bda34dc56d049a085a1c0c2370c961a24317862d0c66242c2408137018218c448484df05de0bb405687ab0d5615b444d874700c221fc0a886f70c5a18cc11b864b0d360e0447c46ab8c6618b411b864b0d3623e43b986890c5e242c14884810c46181430485270ba618b431984df05da0bbc06080ad0f5618bc4858291090204dc26a84d10e8e042c03180bd074a101c23489e908b6241234dc62d0c66137c17682ef018202b43d587730e3a1a24317890b0522120409b86311212188c26a856b085e1824293874707f6018c17983a5017917b631686330c5e242c148842389020a3a1c0c58f0c5a18cc26f82ed05de030405687ab046e192c38286890c5e242c1488481026e1354268842305e60c140378063079e04344a183810bda0d544a8846b0fed108e279862d0c66137c17682ef018202b43d582370c961dcc344862f1216) (q (ReplayFast.packedGroup 6 0x14046f8833d0d0d07fe37d86ff0e0639bc73586490402080c0cd81c703fd0b560ce86c7040508fe19f8326847b08fc16a823c926f01dc0f7829b037924be475830292171adc44f870105fe217642e835891cf140c485444f878e140c6a843c7889e239c43f83c718b5247672c82fe922b0fac38a87110dfa39641ac885d05f5243647582fe889f10341e38cf111ce1044205844f078e016c1948327074e0cac1a483590df639645ed87451471239e1e3844f06ea339a43ec3db0abd20261ae85319d4a0fb2227c05b078e14c422747679cd60812298c33d1142316a227c50119e10f1e1e381a7089e202428085310ece016c43e8733192d22a60c1816c8ecf00446db4531878e113c40481a700b614c4454877506b20e9c192832b0ece21fc64548a980b600444544531878e113c0d3805b06ea14c4454c009152a0d244508c8a8837158c20d489b88b2226a404c411081a3084454840b034e016c1948327074e0d2440483590eea002454a48a9881a102c0d383751b6e0c9c1a48a95001214c64548c8a889f14c4227887f0a02239c64b48ff83363a243ab48e789e2016c19e8325074e0d6437f8e7d11cd1e4611788ee8a630f1c227836f0caa13c40d385010f222a8c004830f07e2016c2984791867a2432298c87d07d5113e205840d082223d461043d1861e0fc41f643c78a06332447f81a700b626944d18d3106ea113c1e3819b07a21bec1ad845918d50f1e00883750d6e1abc44f87011cde1ce418182ff078e0d62227c01106ea069c02d819d025e1adc357889f0e0239bc39c830305fe0f1e1ad814b0a620fcc1fa83c70f22113c39843d1854600447378e590e72053c0a582ff0a620a0412481dd07a23a6a47fc50311fd244619c83248be70cf419245f18be613a42f8490d89e22412457c175115d23fe47f890b8a0234ea484c00910c923fe47f805b09e20cf419283a7120a0d6437f8e7d07d60fc4761490586de0c2a47fc40d1a76102c47a48fd8ce2036247cce7d07dd1a5e34b82d091ef0e9c08b809691eb0cf419348f38422053a478c4f109d523be108820091d7396400248e78da60c32472c1a7029d238e0e5819a91c3028c02148df9cfe1c0446ec4591cca0fb41b783f10e8d191610f864491b7088c0b9816e91af004c32148d18c861b2410048c58c8e1c0c1ac48bf8bc613aa45ac5750e561b023a2c3750e8922ce1f882070b2122c651c800b17b522be004814a9157088c0b841ff844607fc0b58173029122a622c805b10fa1dd439988a786ba229620588a3874e0ca2450c459064a0c9c1d3840b11370d747528732913320241d3832506561d9e17f86e90dde390c351876691170dd443fc4590e663a94732487d8e2a1c447218e6f0ecd21de3ae814a90eb0e9c37e835c90cb0054321463d82e205bc0e381730c79218e02d84590e6609ac38a8e771c86088c0cf885f838e05c242ec32b10b70e9c192463d8c7a066a426c211103f080440ece71029d20260d3805b06ea00443ba83588e6f016c39b47f784d61b823efc6e90e5a14ca3bac6fb0e0639bc324876782961d960cd875d82e6071c0b64757801a052a0f5c56303d51d461358203033a081c0d081588e970fdc1f5474789fe0c3a3a0c3eb1d0e0c0a39dc5631d291cde22c826b06ba081439ac6cb0e051cce22c83ee8e6310ac36f4485890a11a2397c1370e651a3e1e9868e87f304e41fc4381826e0e02092c28902491ca63138f0e8df304dc74f469388621a4a0f0c62b03c119b6313866c8dc704dc3a3425784ae3b3a2e4c6290b91171e31485c6821b04dc08646158c4a185230bc6250c2d171631485c48c07189c30140a18276028204ec13b0139038e09c80e281bf04e406f40dd82720372070c13901c1181631386048c13189c30446018c4e1802303c6270c0d156631585588d7f1b8c35f46918dc61a4236ac7350df11a5e39a86968c8f1b5432346cb8daa1b2a342c6d50d091a0e39486828cbf1ca432f470f8e961c3a383c74b0e0d009e3ae80268e4f1dd439346818e821a02396c7570e7519763ab865c8cb71d9c32d472b8eca1d42264c73709911b7e39884c88dbb1cbc264466f8e5a132232bc72b09910b4636f82d08c6b1b7416840278cae009a002c6350009191e32380048c7318e4002409f8276027a094c1350251193e317866e85170a2c32745a1827616823e1c62b1e291eb62208ee08f570f7c76e479b84ba3aca053c143014d02ae0a180aa8153050c054412d827a04b22afc6330abd1e463158e3a8f03148473c46138c5e184a310c62d0c41174631885d08c3f18b430f461d8c5a1872308c62f0c21183e317860e89270a6c24946db82f20b4436d86a98eba1aa2370c2050d8e067236bc2d109923b4437046d387e20faa139c2d104e61b4c36b47738dae0b423b5c2d10dc61b823adc205033e1b1e75686c683b3028c03c41d583aa0b5c0ec466380a2198a0f3c15303cd1d6611182048d3714144d3463f8c7e0012326c62f0c5a1932177c2ef0d7618bc316869a8e4b08440a4471f8e821daa2cdc59b13a91c760e589a68b370ea44ef423985b60ba411c8a01134e27f44da89df045a279c03986310c5e115c45688ab0bae166c73b47058c6618bc01c89030bae232a37bc9e7081e25ba37ac05908ba0d72376c9a7136a08ac4b746d980b6394a367c5e11d2e) (ReplayFast.packedGroup 6 0x39bc0a7488180e622044f7488f8a5e0bea2cec07313de1674440c1a709e6265a2cec40b09ce18b431885bb13fa167420584e70c5a18c42dd89fd0b46220211fc23f0ab517be13a85ee819320f441880c90f69211e2ea8846911b01cc17682e309e606f23d2c38d06d114b6296852b11791bb601f85090081153e02c88a08a9b165c30a41e788160fba0f0c011060502ee0be815480e701cc19580ba80e701cc0e386330c6218bc17682e303ce13dc3258513069e1bb42a7854d03420e6c0dd858f03c21e944958947133a016c75d8007002e39723d2c5051286249402d8ebb000e006472e41e185da079c32582e30c6618bc27b86ed0a9e15341cd81bb0b1e07843d246ed8c6218b4274863303ce13dc28a807305da192c16d81d302d216f44fe86bb8a0227520f3c07305da0b6c27686bb03ce074a35dc88d06de2714318863309da1454376858f0a260d240b981e10c5e223c0d0854f0a3e265c00882ff0dd2390c37e8a010d76277a447c1e100e6071c28e89911246016c005819b05fe3964357451d80221472446c6310c6613b428a86ed0b1e05cc3178333034227140f089df00e6071c02d819b0d5e39bc73189968f533a1c1f547a5939614144cf47858d9639b23c0c4f509d51bb674780728d7701cc0e386330c5e016c0cd819f03421aec75083328c9b0b8c16d82750c990ba672e819e83c31484319862f05d213b4290862f0c6615341c9807305da0b8c16d81e103a51ace38f86b48d3708ec0b7408991f21baa039c4ed0112148403984ea87d3014432142399cfe227c1fb8301035f261c1f44089835e0224039862f0c5a277c50089c50a3e17bc1318239132e11ae27c84ea8473016c11c846b03421acc0ce446b8c6618bc174c4ed0a9d08e60b98eaa835f08e40b889df05d20b6c0d7823a8473174c26a84d108d6277c2e981af047115ae785866e835f01cc0d7862d0c6216ec205822313ce115c77c89b4877b115c1f743a180b60d62044c64b011107862c781ba832b0134370407389ce18bc31984e90a9a153c03989df0f0227141c9894d001e06540f089b506de0e8471f41e1934e07840b643a18aca15844f38a0113f20fdc1d041e1936a06841b786310c5e07844fc85631402279c1d083f1024e081c0a8881f132d0e8618186ef0dd61b2c73e82050d760fb20f0c1a1134e21342c7899680e701cc0cac22302e21bb2039c3550a4e18cc31884d509a20ef42cb85650ac2279c5008465136a27e422b888d00e6065415881e10bae1a6c73b8901093a0f543c2861883c30ac42cb86330c5e22b448185b707aa23ec0f0849d047f1d0c3bf8618832b18c43168115120e15b42b58e81040101ce04483bd13ce1594500845709aa0d5426884650c6618bc27384e90a9e153431684df032a1ea411f8072832b0224273862f0c6613a42a6854f06aa0ef44f385651402115c1d089b50ac227e426a84d108ca0dbc31885d70d3608143d286c91d1a1c040ca87a7874e0d5a1d0c4d509a21594232862f09be1e9c456823f9e1201c42db823f07412236318862f0c5a2244446888f0d37175c742459b8b3627f21dec9fd077a166e28189a6877b05c417482db0475065604486330c5e139c274854f0a9a0c940ca816d012a00ec784419581120c94319862f09ce13a42a7854d09be135417682e91e02192c1a483a1036e0652044c9d50d363ae4044859b12ae137c26883bd1d9d02262c7899709da079c75c89df0c6218cc28a817309be13441de862f05da0b8c4ac81bb073615341878ecf0a3e02224acc05b0c6618bc199836f07360d644a686fb04f7069473787568113134417182db1d2a09ec177808912b13b3e26882db025a025a3c2c1e108561e12760c17d02d93afe290839306d13aee026819a9d731e0429086330c6218bc26f84db05da0b8c27685130a9e153428a83530726063c0dd4eb3809a09b4370478189ee1e02756c52106d13aae2768f009d3f07b41ea8e998e9a156274ac48308d539e62728345064e10f42894e7383ea157a738c1d503ae07c40b74e679cfe0fba729c1c7115538ee0bf897f02de055c12a82b90475280e37e835893ef05540ab81a1040e0b524f9c32b064d27c63028f0b1db127a6111816e931b39740ce41fb89e6063c1a4898d02aa0c940fd887c93c7055c288859093c305fc4bf89dd82de27460e382230eb5271e0078950938331b41358d2293770a540f782f08e1b1c342ad498f87ee15da48ac98f0dd21bf41ac83a7122a0ca24dcc0051cb2257a4dbc15702aa081c0d082010d8e066a4d8c1fb0abd26be0c78156935b2ddc1988a2693573b342e449a58bfe11d436b49a3834205524d0c3db0649266e37e835a8437063410d87a2932711241f648df80b6237c35b86c90ea1263e17d832b064e24562058914931b13cc0c783490a2d262e1f589878656102c193497f82fe05b24bcc36f061d1d663ac817092eb09ac3ad485b867a216a4b9c34f1d8525be28b896783ea21f24b0c00b002a18ea4afc3750605257600a89518c76243437e885c929f08144a4ce6b0c7d2416727814a913311c4181468784d60812227c2990c25096e12d85d0878f0d04192433f845e08120ffc44f078e341402d81a703fe37341ba80110a0222646f841ff867e389c2808df1067a13c419283a7034e016c6ca8905042207fc1ac433f83d6)))) (q (q (ReplayFast.packedGroup 6 0xff420180b891db0e2c1b5480f834e203c0ce48e980ae191a44dc0591135236619383d906512356744814e8f0315843c048d38aca147c2fb48c98ebe116c76248c386d60f5c1b648bd80b626e245dc51f0ac6182c2fa4881809a06a41bc88808bdf002c2f748978e060d72449c38d06cd22261f68e970bbd21ee1df84a906d50396072803e90e30cf42788516903b138426b839f103917062b085c090df104473b425d809a097234cc0030d3121b6207822b1ced219e27084d711e213ac27683a4904f050c09e83b70125203e001880e903b050c09f8076901f207410147c78b96163216dc67711050b1616282c705b60a3a1eec2910c090976029893c81530f74054425584ba09540b7479f836e05623afc45b07dd070e1a48324837f06fc16f81c28eb307b41ea855a884b094c21b80e1101e027a210c425099a10822e2c2530b891cfe22d83ec8e3b110421c8326836b0dac1d783b503f2122423441b1836206d4039470d87d61c1674383008c9f0a6432742bb83a2024415d81708def0edc1b446e58a463ad235dc40f07d500de0b782b904aa00da35cc4ff02ad096612c816e83e72e046c583a91afd02a60f9808f01511a661fb84de8d1317c42fb85630c251a16192832904ef129c13b464d88ae2022325c56b0c0918ce34287028c6305f4316462f891602e2316c155052a055a25ac4b50c3d17be19882fe8b3b12d4310458f88ae14b22b7c18902d909de21d82768a5b0d7475283ee87130e2419d80b889c7050c0a0817d007d137e262830289b71c6c1f544d580a6191a262ce8707d912ce0a18141007d125e259812a87430dd41d043cd84b616b475843c98b66096a1e1c4bf098613142eb82a713e104362408f0b1d3a181c138810c849b09342b685c4877f0e2c75643ad853a152c30842f18a1213aa177c5370abd0bb620d861285c73b24785821504de181216dc3c301bd09fe1cd830a83f301ec03b81f9015509f600d86610ce2023445280d8830f061c119816e806f00dc4dd4277806e1a2211fc037077d045601b8ede817300dc2714073806e0bc201cc27d05a609fa01bc073006e02e44f74037806e00e4291864d13f902e62ce86330c6200dc01c85230c9a144c195851502e638fc4f380b90ac61aec4da89f9134e192c2c789c5132e0fdc0d38114828f069c39241158422051a05cc0370072148c317862d05c60b6c2f74071834e241201cc071140201cc31682ed05c60b6c05c8039022a08fc2b0827713de27f44da852b04da140c1778872847f280405c811500e608fc4f743618816399a05cc2e305b601c405c82770ac2279c50080730b3a18cc318862f09b613544f789f9136a17ec1368515075a23241b084090c961bdc4ea43ad8c5e18c446c89f9006e167403983f107ee15bc4e288971d161e6c35c887086c3167431986310c5e280403880b9136a09b417182db04ee01cc4f7856113f217ec4f3851309d200dc26d84d511920fac2048715060a1da42ef844906d502e64fe8599017227f403989ef0c620bb417182db04ee137c437850305df06f42c789a6847f17ec4fc420f9246215a0d1c0ef100d01c603989ef0b3a13ac50082e305b609dc0d1859d00e618cc318862f05da26d413680710bf627e42c6820f041621b2107c037140201c42fd89f9136a09b417182db04ee068c3168529041e21cc43385d506c621aa107c6310b3a18bc2c680730c660bb4171820b9e0606f2038c037140226d413682e305b609dc0d180730c6618bc17688d510e206f40e08071119e0d9446183c9041501c63178a0104da21c431988d500e222f41e6820b8c5e18cc46a81151226167431885150b1e054474789a70b1a225c44481c913f2082c10782b11d3501c608a8499089218bc438863111b218cc46a803714020dbc1b0807105de1e7c1e481ed0a661cfc32481990b320ac411f41a3806e18cc31786991c9626d413681a30dca2354296836106c60bbc46784970b1e18bc31988d5079200dc1aa8e8f11121c7438683ac8dcb00dc319852b0a5e00e445d85d506c61c1234cc59d09d5196e365820281830e3432a4037806e0304500459b894a0acc77644df8c6618c431788d90a56234a268c80d109603b445c44658f8e209c07a8824818318bc31680c11c9217c20a9c1c70eb100de26f84d500e6054c325839f0b3a18cc3188513065614540b985d313be134443d80370b360dd44cb89e70a3a115c0d084650d31166e0a9864b138900de4ef81530c96167431986310a260d2428a81730656137c26a8073073e21ec2c7859b0c6618c431789f9138a24cc4d385fb06ea002c00b874511d223b4373865b006e00d42818253086e0f540f685c70ab610ac3af459b8b1e1b94449859a928739fc1f641e786ba0e9c0f38328925709c40cf41539c82054c4d34905801218f20a9c07313be27bc2ce86330c62054c2c7805b0a2a05cc4ea8933132e00640d380091209249611582009247233c076881a920f09b43ad46998c6618bc34c490388b20fb2480c6fd11f701641ae48f980220bfa456c3f7060122867358200911b016c440ce611cc91676446859c90f701cc4f7487986de01ea2cec59d1102279c31884db09aa13c427789c5081227e41fb88788b3b279c2ce88810c5e136c26a84f109de13cc4e2840913f2265c1fb801107d621ec388856d1123) (q (ReplayFast.packedGroup 6 0xacc08f811b055e0aac03787eb0fe2267c0e9880312ae0f54212802f02d21f82078c0f109c20bac091855f1195048e0a080f10f7e082c466843704a60b1c09f880102861e7409e883f02660b8426b82eb03da0f5417689230c22184c091810905120a34083889510d620d4017899110c1048e09e883f027e0acc2e3806e8213048c1ea81ed0dae0b4408485ed0e92168408c80de824707b409142ed83da10dc129829105da048e091811d05a21d2406f42ed852212041ea81ed086e094c36b811b07f1082e16380f102821efc09f880102861e7409e883f0d561374173813305c2135c2b6820b049e09141258861113a225428681d3119601bc1ea84a505da184c2e885111246165c45b8481086a166a176c1410f7e04fc400813d107e04cc2b485830b02231c491847b0862192a163c0f1027a20fc355813f05c2135c3128627123201bc49185e505d9082e07887870ada082c0a087bf027e20040a1879d027a20fc355813305c2135c17582d11db2220c2f687490c6e3c2c35488b70cf221840178693118e0b1c30989230a161204336817b119605141ea852b014221ac02e81c48cf303c43c3856d041619e23c3c13d107e04fc15982ab00de074c44e456d827e03c4400813d107e0b8426b8289052222542b689228cf305043df81430f3a04cc16886370a2222da31bc749086a206a163c5690afe248c24086048417050c3ce81e903da218428688ca81e31aac0a1813d026604fc3db820b01da0a143ca80f10976130c25f8431085a10d421b884f10a2212442a82c70b5e01bc17e85b10ed607a40f688230a1e214a2d8c13d049e144441142fd89ba0b9c09e87890efa18542cb85d10ad215fc17e45af89a60b642d78620858f04f409f82a1054e20cc128c1d300dd03c609e820b01da050c3ca82850f6e04cc09f80f1104600bc0f4824f058e01bc4cf88530c560f5416d82a11066074c42a8835049e07a4017813d027e0b84175805d00c2119407181c50cf2051431b825085b7093c16d42c78f6e093c0a1813d01da1e5414281330c4a0a9c16d40f1827a082c07681430f2a1edc3558133027e0b8426b881901e20b1c1228253049620cc42a882f0a1a214c1ea81d300de096c2cb85b310a2127430a87870d7a251c2b6c5810c25096e09e80ed02861e5414284dd04be096c4a388570ad218143bc842b0eb1074e26982d90b621882078c20b01da04f407882a3054220a4419816982d20bac16c81d2873f171c30940f1841603b40a1813d0f2a138417580f103da0e7a078c20b01da20640a1813d0f2a0a143db8133110619dc40d884901e2144442a42fd8c0a215a078c20b01da04f417e882f0f6e050c3ca813310320a14441867705a2206c424850f10a608dc3b587210efa03c417084d70ada184c2b48589109e11ec4ce42fd8266082c0768819050a220c33b87b705fa038a4cec0e3021e0fec015802d121915b6105828501da1aac09e813f05c20bac4a388570cda18142b6852b105e11944c8c1510379206e01880e2903304f4315862910a6143442a42fd827a082c07684e105d60bf4315839f8abe214a17ec20b027a03b43db81430f2a00ac078802d0c8e1bbc0188849040e0a1435584dd026604fc27084d705a208dc08784d11032213c17e830513920e7c291841b0811206609f814107e2030a118c40f07dd082e09f82e109ae0504118881b0c26082c30ec5810afe030a16dc02f03d20b6c071420b827e08c440d87b71032094c21b820a8bfb166430a420b827e206431484d705c2184c2b4813d0fae0a940a1878f0266138417584ef0b92157c3b1881703da1dac14182810fce082c3f745c789a60b642f2842f0c4108c609e813f0fae0a940a1878f0f6e138414382311032094c21b85fd132217e42f8843704a6189c269813305b21dac3b185c70b2e18822fec13f027a1aac26982d913ea267430e806f027a04fc3eb84a50c4e050c3c78133133e205c0f683d50ed61b5c3b185fd0b91267e27082eb0abd2676313813f02861e3c09984e10b2e171c3b1876b132307940f687e71362205a118c5f90f6e08c42f88990932f160c40949918d5604fc0a1878f0da224ec018802f101614443f146d1828605043688511007d1b460a18141008108c626982d90c420a1c313813d027e1f5c15281430f1e1edc09984e105d6165c2d887f5018a09142af881703da09ac3b986d104611aae26982d90ba6187c3554959828604f43c981ed1081255e09e813f108603bc40241a3827a04fc0d147b1827a04fc0a087b101de1ed24a6c81901da21524a3c0ed0902215a3dbc13d027e05043db80ed0f6524f63148253086e3b9a355c4d705c2174c3088143027a04fc270806f1266244c3ce893d03ca07b435589b1119524f609f880109ae0b842e98611119e1204148813d107e129415981410f7e050c3ce8625026624f43b587890c32251c4658599119a142c45b83d3086a1b5a4a3c1330ed61d3c0a187590f3924f609e883f094a05043df81430f3a1894099824f04a62184466850d11960f54288855b116e1d3421a86bc8d2f03141228697025124ce09e813f0bb6175c1074913827a04fc2ea81a383462112482c38d0f4a0dac37b823f0615240619283290656102c38648e392021c5209dc1a5029504de02988e280d704dc09d804d00d5100e028864687fb) (ReplayFast.packedGroup 6 0x2302075c983027a20fc07581430f3a05043df80f105960a340838289052221ac44a88cf0a86232c0a8802f029221842b4879a82a3050c3ce83d501e2149c05085ed1d31052643580f10a7622540a1879d02821efc0178031005a00ac43088b70c860544350814905e215ec4cc456b8c120f3c2b540ad83da0f54056457d827e050c3c78801130603c40f281ed0fce150c2ab45798a82244a2b6c3d50e621f0a294c9830ada03c445d85690a4e04f409f8141038a01bc30e813f02861e343d881410346244c23a86010ef210ac3e188030a1a142c29487e08adb03c445d85691306149c0a1813d027e050407a80fb0f161ebc0e2806f0bb6156c3ee82870c061de421587c30fb2143428585290f89156e0a0813f0c39085609e813f130603c445d81c500de1f5c15287b70ad204cc133893304de16043f7824b1db23b2410a4557827a04fc40b80ed10a500ce4c187b702860504286850b008e155c498802f00661e822abc13d027e1f8c07688228a8f00bc12780a1020e1daa295c1430f3a05043df850d0a162184294c047005e24c2211c98308462332107c983027a04fc1074451854e1852211c13d027e25321eec983027a04fc44e883101de1fc21e1c5651d610e96108871907d50e8e078851f0bea17dc1cfc51f0a8e22fa164c52107260daa163c1a11d2109360a18141031e00fa020c14302820d3c020420b9cba3aea0e2c4d305b2187a0dec4ef0b96144a091c4ef0b961452085c253086e3ba2079c0f30bb2175c42c40f3908e20fa078c9830d560b8426b81230c26071409f80f101e603ec09e80f504161f2426b82e10c261f7414384750216050c3c5899f0fb20f540f6862b02821ebc35584d30266138417582d90c42187c15785650bea19bc36f85231e16165430385290a561f4423283a3037a01740a880a1005e1f12105c0f3027a03c407d80f5027e135c17086130fba0a1c23a810b02861e2c4cf87d907aa07b431581410f5e134c09982d90496082c3108597055e1b7436b8ecd054209343e581d30fb50abe09f813d02821ebc21684370faa16bc3ed420b89ae0b8430986ab038b17c44ff4123821604fc07880f301f6050c09e80f50f16267c3ec83d503da18ac0a087af0d5604cc2b481230fba11d414386050ef61af4218842d086e1f4c3ea87db0b0616bc3e4806f04960f0a091c569021604fc07880f301f6050c09e80f50f16267c3ec83d50c5605043d78133024616042c487db0fa6094c21b847113561b72091c10b027e03c407980fb028604f407a878b133e1f640f6862b02821ebc35581330f920a04125812300de0a9c3b587890c2d048e09f813d09ae0b84308856302861e2c1ea81410f5e134c09982d90c4217942cb84eb0af215f43e987db08e224f2085c0f101e603ec09f813d01ea050426982e109ae0b6424a849908a611443ea806f0c42187c2da89db0a4613ac2fa86130b0a161c06140f3828604f427082eb02461e4c07983d50abe2102079c4e105d6157c07887b101e6255c21b8133027a04fc09187cd08ee0714085806f09321af43a681430f261d64420410b81e21ec40798957027a04fc09187cd08ee134c09982d9021618842cb893c82f719f4071410b81e203cc4ab813d027e048c3e684770f6212542298451107a10dc09e84d305c2135c16c86210c3e165c2da89db0a4617d427586130ad216142e28f07107503ce0e2813d024603c409f817b021603cc24a8499107a16bc03741c5827a048c355813f05c2135c3128627123201bc1cf8844821704f409180f10f6210c421a883b106e042c2858959027a21040bd81430f261444410802f014217b43a6855a821704f40a18793027e1f3427084d700ba018c085883882f704f40a1879302d30f541e988410a1620da079c0f1027a04fc09187cd08ee050c3c987b102661af433784c90ef61ab474e87090cfa03cc420850d0a16208441b824f103503ce078813d027e048c3e680f308ee050c3c987b10d560b8427084d70aae07b40b485690c26068c33685290a5620e4232817b10760714415824b0cf6206c02e810b106d071609e813f0f9a0a440e2805d0845071617084e109ae0bac0e283a509e60544182851682f704f40a18793027e1f3417082eb0ae21b8c415805d038a05140a88821005e093c0bd4169827a050c3c9813f0f9a0b8426b83dd108a184c2bf8581107620ac125828910362672091c0f1027e0b8426b81410246184c0b4861d12ad05a609f80f101de267c24d813d02d201bc31284d705c2048c30985690c221a2429187b104a610dc27285c3028604fc3c6880307aa04cc27084d70a2617243b086bd08e611c43fd8e550ff9048e0a1813f01e203bc3c6899f10060f540f6813d02d201bc312812309361ec43558133034617c423a89f50416255c12984370dae1af42ff87610b91082e0a1813f0f1a1b4449d8031005e1fe428887e082d304fc07880ef09c20bac0b4855f100505a609180f101de134c09f82d90c42187c2cb820b12ae0abc23a88070bca05a2157c0f10f62050c09f80ef0f1a0f5424d81331279082e26982d90c42050c09f80ef0f1a0f540f6862b09361ec409982e109ae074c2d787f10ffe0314122896b085a172c3098971134a068a0b4c13f05c2135c23a8471100e1ff42bc86128247050c09f80f101de1e343d8813d0592))) (q (q (ReplayFast.packedGroup 6 0x1f5c0a087b305ce0b6421280c5021f08ec3fa4107827e050c019878f01d6027c332877f0bda200409e87d7054a05043d989830b2e041c2118425018a031c08e87f5102a18542dc806e820f021409f8033100204f43eb82a501e204cc086810f05a20a0c14087e70fde14ec2a481070b5213aa087c13f006620044c180f1027a18ac31289190aae01bc28f85e30a7e13aa086c141027e00cc3d9824504961fd43f781d3020d0216075813f006620044c1813d0fae03dc15281430f1e083c08684b908fa11e4268881301be021403785f1021e054404f8665023e1dfc2a64151828204fc3d981430f1e00c4016802b101624340a4c3051391047e06f813f0066200410782870c4e04f43eb82a502821ecc078852709ba0b9c09986670bda3c2c168860304a615a42e88422821f04f409f8033013b1f5c0a1878f05d60b6403f808303ae1fb2042c13f027a260c107810d08fa134401984d305b20214408859d0c3e15941d14085827e00cc107810d08f2204c09e898308fa134425c8801050e189c07587d7054a05043d981430f1e04cc04286970fea074c21182530c6a1654387809f013a00a4018805d10161eac3d6835506220eaa086c20f021a037e2e984d305b204f409f8983041e00cc06f8800821b04fc0198801050e189c075813d0fae0a940a087b3130603c429384dd05ce04cc30387710ef61df43bf876b048a094c12587f508461fbc0e9806f094a185435e85970862265c2e840eb827e00cc400813d0fae0a940a087b302861e3c4c180f10a4e04cc26384c1079e0f5426885570a8a150410787e901d6181c3be876b049e094c3f180ed8a1a108a075c98309a604f409f82d90ba6037e2eb807d8c3e01ba019c98301be03ac03e8269006501f60a1813d1306037c076879501e204fc31586270aae215c2a08543109601f4031890e81d7050c09e898301be03b43ca80f109a604fc16c81e503da11942ab85370a8603ac30f8621021315942fa40eb828604f44c180df01da1e540f6855701e204fc0f284650a8a212c2a18947041e0a1429380f30cda1dec11b810e806704f44c180df01da0a143db8133027e0b8426b8033097612fc2168431086e10d4428884f084621242d785b100de1dac17e85d3126615fc3074033827a260c06f80ed0f6e03c4293813f01d60914129824b1066108c41781d300de041c1078947126619b43bd8109093a21442d9803304b6155a084c143027a260c06f80ed0f2a04cc35e83d50066155a083c0f109ba0b8426b825f0b02234c30740eb828604f44c180df01da1e5414287b7026618d476c82d1085618dc07582db1306037c076813d1046212407885270ab2143c2ab40eb828604f44c180df01da1e5414280f10a4e04fc1e783d509a2155c2a08545041e1194030810c81bf260c0788143027a04cc09f8141107e1efc3ce80eb01be041c0a484230c5210dc08f88bb038a01bc159810902a2232a08fc1410f7e052421184370c52041c07581430f3a04f441f898301e204cc09f82e109ae0a2446582ed03da0f5408488cf0566047c08d860f00de109428f85e3005e00c443082f1116d0a2609e883f130603c4269813f05b20a24159806f058b187c1e18620851305043df8149084610dc08380df01d6050c3ce80f10266054631485270e52172446787630a861dac0f2886a8293041c06f80eb02861e740a087bf130603c429381330f0e052448b80ad119614342858861008e00bc49a414993061e1c08380df01d6050c3ce81410f7e04f441f80f10a4e04cc09f88bb038a01bc312852b119607b4084876b097e10c43be88c70c1215fc467410781be03ac0a1879d02821efc09e883f130603c42938133027e0b3c122825304960f74211889503a601bc25281070b02160c10788c7090210c430483810ef6018403186bd10d613441ea85451195041e0a087bf04a6108c12283dd049e218416680f109ba0b8426b850d079a232c3078151041d037e0a087bf01e2137417084d70ad20524467860f01be091412983dd079a108a06fc1430f3a041c43581e501d605043df89830266037c26184bf086e194421182370f0e0b4206fc4d70ad2050c3ce810710d605043df898309ba04f409f868f116e037c23f847b09a2231c182840881bf050c3ce81410f7e041c435868f116e01840f280eb027a20fc4c181330ca210cc3458237005e19dc43080df0a22046c211862905a105260a1879d020e21ac03081e502821efc09e883f130612040a48423086e094c37c811b058905260a1879d020e21ac0f281511196189c07581410f7e260c09987870a1a142c43088b7049e18dc168410781d6050c3ce81410f7e04f441f898301e2052410786270902041c16681e903da2184465850d0a8a108c45c8437079e018c147872f0d16047433b80de820f0524107848102861e7409e883f01e2149c26984e102a2232c2a288b9079e018c14485950e0e02741c1807f010a041a144c1430f3a03c40a4820f02a2232c2a288b901d61a3408741518902189c07581430f3a05043df813d107e260c0788527026604fc17683d508461e1c3e1874d0e9e10ac2f6876b0a8e091443083dd0a22074c45b806f086a129436f414981d6050c3ce80f10a86152c46588b900c611fc0a4868d051d05260a1879d07aa07b4078852708561562083c3550782) (ReplayFast.packedGroup 6 0x11c12984370c5204cc04180a10ec21d8c35e876b079e0f543fd88030a8a15043f440a1886e027e2cc85c4810704fc0a1878d130600cc3d8807d00621fe401787e103da143c401407d827a04fc4c180f100c622ec0e2806f00661f3424d81430f1a15a402387b104a610dc3148527026601f40418803013e0b2c0f287e50a8a150c3fd856b0345027e09f81330f62050c3c6813d0f9a126c0418803056603141e780a10af21fea041c1ed07aa031203ec98301e2018c45d8033089a112c4f54063827e00cc4c1806301de03e43d880c908e611c422587fd01ba03c44c1803300c603bc09f81430f1a01f44018527013e01fc04180eb0fd5037609f87fb02861e34018802d00561fe44868305137d027e0a1813f0f1a0f540f6809f0bda3a7a064c143027e00cc4c1806301de1e3403e88030936011c3d884370c5203c429381330ad901f609f80331306018c077849b008e1ec421b862901e204cc06e807d0fc2037c264867d028604fc3c687b104a610dc07180310191037e019898300c603bc09f807d0fc2050c3c683d30193143c3fc407d81e2260c01980ef01ba050c09f878d0936011c3d88253086e18a4269813d02660b6406483cf0ff615040d180df0ba6175403e40df81de04fc0a1878d02661ec424d80dd01920f3c3fd8541034615143f4802f03d2149c050860702361ddc33b80e081bb04fc23a8473034615043fd40c9805e07a4062c107099204c404f40a1828604fc3c68527026613041e787fb0a8a15043f481a30ed61df43034063808e260c01987b104a610dc0788143027a04fc3c987cd08ee018c410802f018a02841e783d510722104030c54508ca0a340308432818b04f4031882102861e4c0238033130603c426982d9018a0f3c1ea88391082188430f85350a820422062c7b1027a050c3c9802f027e1f3423b8253086e18a4293813305c2135c0bd877d0992115433681a30c1e178c7584063806604f409f87cd08ee050c3c9804713061ec412984370c5203c4293813300c601bc24c809d010220da050c983006604f409f806f014212643e68477008e1ec421b862901e2149c26e84d305ce04cc17084d705b2050435e877b0cda068c30788d307f208ec20f80c881430b8426b85d30c1e244a040c13d02861e4c099850f0101027601883d3010b05ec264406380c603c2040c56d1081018e26982d90589011e019898301e2149c0a1813d026604fc0a0804701de11dc07a87930f6a210c03185110a1a20dc0b48841086a18ac3e1874d0c6e1af4122849904a20f72031c0331306011c077813d01ea210c0a087b502861e4c078813f104200bc03188bb038a156c0378913096624ea031c9830066011c07a8141027a03bc3da81430f2600bc0f4884301e2149c26e82e7027e17440b4808101420174030806308ca20e42a5853d10ce068c2d485ad0b56159407980c912ed020609e81430f2605a40a087b5005e07a412786690bda19dc3a685591082142c04e8836808f00cc4c180f10a4e050c09f80c5010202143d8878d008e03741ea83d31006142c3fc40dd828604fc3c687e1005e07a406f809e808f050c09f878d0fc200bc127813d0f9a149c08c804710061f0c3a6874901b9011e0a181410a16011c48f40df828604fc3c687e1005e07a412786690bda19dc3a685591006142c3fc809d886a038a042c033013a165c4c18143027a04fc0a080fb0f161ebc06f87c5005e02143ec850b008e24c2042c13d028204fc4c1803301f61ebc0a1878b005e03c429387c30e861d343bf8085055e01bc2ed8450810b1d2412780e28103260c01980c501e2149c042851101da050c09e8133027e1ec43c687cd10061fe407c849b0c5607b41ea87c3086a00c43a685ed0daa1af404f80a1066e11cc2388081001e24ba076c033130603c42938143027a04cc09f814101fa03ec3c587af0fb21f3c31581ed07aa1f0c21a80310e9a10ac2f686d5013e028419a8337003e003c32386ef01be1b7c239889881bf00cc4c1813d027e126424a806f0b5e1f52062c13d027e255c07d87da813b00cc26e82e70a521742042c13f010a143440240858066260c09e813f01f614343ed40339306050c09f803310021e3c04281e903da1f8c2ab80ed006602144c1813f1002050c3c781ed0aae02740f487e303be1fb4166813d0fae05043d982d9086e037c07080c504ae1fd206fc033010a15f4107813f02861e3c0f287e701e2260c40081ed0aae1514406847d0596149c33a8f0b01be181a083c119024219ac070409d827e050c3c781e90fc605043d980310a1e202a042c13d027e00cc04e808481d70bac16c81d6810b021409f80331002260c09e87d7054a05043d9813305c2135c07585d304ce183c2b481c500de189410a8423086e094c4d5888281d704fc0198801130609940a0813f00661ecc04281430f1e03ac01787e30062202c288842304a618a4400813d0fae0a94078813311063b34083851f021a178c178410d81e204fc0198801027a1f5c15281410f66260c173813305b201bc46984a50d2e043a083c141027e00cc3d987e3101614442118253086e0b8426b860f0ad21722075c08501d604fc0198801027a1f5c15281430f1e03c426e82e70266027c2f68107023e108c2e8810d04be22ec3f7891905020b4208fc13f028600cc3c780eb027a)) (q (ReplayFast.packedGroup 6 0x4c41958327064a102c1d38267174a226c5ab410d976e04345b341e98422078a086c011021a1c4472c8238821b0bcc27283ed07d61124205836b064e07a41c883450812043211cc23709da004427281e106020dbc195836b06d211241d782390d421d4c0a6857502e6170c0b68e730a350996262830084871b2c13240a1975a05445b3824301410a1e22c828384d63a0a050c01109da02845ca8b9912be1bac73e8282850b11641ad428387da11645a940a189da0044050828197522ecc4af86eb1cfa1aec5a2427f8d42097e36481e384ca0532050c50109da004405081e3042209443648753040215d411185c304be139c2df85bd08720a020f1c131167609a40f040a18a0213b400882510d421b243a9827f042239b40a6814f0aea263c100828703c6170c3148223054202843dc828304bf2ed412f82668507139c2df85bd087e0a06258841c84ff00445bd813116762d3c011813c84d31bac73e86ba84872d9c2768243173a2e645bc8011042209a40f086ef04ef1a8c472426989ca0dbc1b5844907da3a4c388852f1121099e108801107d60e943888e6f1cb2053c29781e084872edc280801105e6139c272824303da102421c844508862e0410882510d421b243a9814d029e08041018575131e078c11182a1050e18a42df80a104be1eea128c89f1cfe0942121c243081e2d0a121c01102b613941f587110e3639bc72c86cb03c20c041b7833106d60da4254812b170208441d28201040605340a7882d0c4e0a84143824303c604d436d426582e627a4100425f8a02103c5a3425b82920d240e18189075e05b40b78e7300c6146a12bc1890089094e38d86ef04a30fac18b830082a308540a8424f8042074a125cb6907ee2d8a10acbb707ee2eb2107c20f16dd05465b7821516ce2e9c2768151176108de1088b80842b2d0c5b78b67041e2eb42728503177225545db84ed176208541b5836d11860dbc1c883b503c202e437784170d46052451881a7115d085622483ed0e361b2c0998b80841f14145cd41ed8906122c1b541e982921394480832711b20ed41a280b907220dac08a81f883cb074c38d873283a7016432341c588b223ea09dc6ef0275068e108814d02f739bc3608e6c82d3242c0b1819a82a300444af86e90dde390c351805b034e066c0ae814a82930d24193413d88b20164734413b93e60c02099c211124903c65be80f111e504c65bd837516fd0486136810e823f015c13589491cd9043e0d388d5101d04360a0813f0185042e1358e6c82130e4405c410788d200aa07ac21101e709bc22d8e8281e3069c5d540ef84ee0db2070c44901c103b61b480eb8d0a0db2071c023081e23a426d40e186de0daa06fc10501bb068403d40c98e2e0fb2062c0570ea102b614382e2814304e4085409f827224f204ec33907110216006813a81070e2c43d40818a4223b203ec4fb0ab901be0f782ee805b13e4016406589f21e7a031c43d0791018627b827e808f12441d6403389fe0c2a018c29d091a1842017c46f099611b2016c1b702a900ae269813d027e0b640788983005e01bc015861f0c42147c084402b827a04fc4c1802f00de00cc01580fb01ea03c4018802d08a612f425c804702821ebc12981430f1618a42938133038a147c2f1839f09d61f442a4846500ca0e0c385826900c100c62e981c4805b260c0158269027a04fc4c1802f00de011c019802b01ea050407d87af086e18a407884d305b200c40318465050600b423a84730fba1f441cf861e805b1df4293813d026604fc2648607005a1f72031c13f028604f43c5813300c613241e783d50fa215143ec4063827a04fc0314031808e260c019802b01ea04f40a0813f01f61ebc12981430f1618a4078813300c21194018806388ea11cc3ee854b0fa100c64c1813f027a00cc01580fb0266011c31480f502861e2c0a087af04a60184232802f00de03c426982d900621f7429d8549117e187a030c28303ca1daa018c047130600cc01580f5027a050409f80fb0f5e094c21b81430f1618a4078852702660a1c303876b0ef607b40f286bd0fb211941e785450fa100be0238983006600ac07a813d028204fc07d87af04a610dc0a1878b0c5203c429381330bb61264153802f0fba11d414386070ef61df435e876b079e0f540f287d10fb21514232402f80560a9c0198047130603d409e8141027e03ec3d7825302861e2c31480f10a4e04cc01784730fa215042a587d908ca0a0c056402f81e2260c019802b01ea03ec01682a70932176c023813d028204fc3d784370c5204cc32b877f0bf900b609f8143027a1e2c1e783d50fa215043ec402b808e18a4019898301e2050c09e8133027e1ec421b825300c622ec01580ef08ee1e4c0e2806f09320274019813d027e260c0788063117600ac07781c500de12640a1879308ee15a402387b1086e18a4099802d079e1af43b0809e805b00cc4c1802b01de04f409f80f100c622ec0e2806f0932050c3c98477008e1ec412984370c52149c41c802d00c204f40a18793026621041ea8084805b04f441b81430f2610dc314802f01022082015c0f100c622ec4c180330f62050c09e813f0f1a1f3407c807d006200b401587f9010611cc238844d0ff624340a487fc810700cc4c1813d027e1f340a1878d0f6203c403188bb038a01bc159849b0ad2) (ReplayFast.packedGroup 6 0x24c0a08d731ba6099410880090596322a1eac38d011a0bde2778dd8832f13cc0cb428391fa1b0a0cbc2f7011a13c4609808d003e14141cb805109e213942078119032e0db422483ef0e261c5438d86710cfe077c06c8103044609ac6688d19001205bc0c48a7e832f023400f83970232103c02884f1074e05041418d73032e1b0c08543d384de23221cbc4f119150e261358e6d0d8e203a197c119032d0bde27782f6865b13c460a42f7811a13c46ec41df803e100a07bc26d066d0236279839717ca0e5c27281df06d20e9c1b5831101ee13bc2078449003e01741f787130e363914330867106420cbc198832d07a6000c17b83830232036406a808b071202321e9c64700a2316a1cbc3d309de004427281df06d6112418880f7003e0f5402886470e360e5c1f643d587a613bc00884e503be0dac224831101ee007c5e883f707da135438d43d3881e13bc00884e503be0dac224831101ee007c1f7871b0c8e01442768c7d1966042465c426784d606720efc4ef062203dc13381df17c90f3e135839f831209160b789d102d9077e207831101ee13bc133836f003e01741c18051023234441fb83eb0e261c4438d86610ce2396432380d501b20bec0058435048a0cb4189808d03be022a1c1c505081e31741fb83eb1cfa1c4c375867105f60cac1988c4f149606240b782570446036c06b4267870600441b7801f04ce0c5c4868051179d099e1b78267072f0fdc6214383881e00441b7801f00ba099c1f9838300a20464486863f0c760cc419683130ce63a8c33180d501b2022c1c4c24503bf077c41a438386de099c16bc3f71971099e3d481e0832f1984338808d1ca6036207bc4ef05ae03c4049801101ee0d7c1c9836f07062b1447c801907121bba07bc3a700220e4c1b7838311f21bbc35186cb072e099c07b8e2f0032084473681971219099e47c86ef0d961a8c3738e450022099c00c890d0642103c6218011042239b40cbc197029d099e1338ac4872f36945438269180d0e0e1988317158a2b040848a8686bf0fdc1c142d789de024c6888a6b001609a45f240f189de03c2087c02317e103c6078810f09e23732087c4ed1a0a00446ca8e2719560844135810f1c4503c627780f08507141469840f1812603c40a080f104ca002400c84ed09e2374c14186a1073e190a141cdd91ae6099e10888e484cb13c454a414189e2339a01ac175115e0e5c01a40f189ca03c407b833105ae13b461e40f789da2b02078c4e506d61124078801101ee050416b8bcf188608441fb828282830cc418b8ac502130fdc13340f7950e369419883f704c903c66888a6b07ee0cc4005826481cf1c4c73b867101ee0362057c6a1029d024e07880a3015e028c27280930dda0db40a080e7021102be03b80af0dd903c61af80f109e22e1a1afc35f071a03c45c7435f89ca0dac22484f1079a03c45ae8b7717222cf4108840f07de1c6c28286cb16d608040c489e881270d7c04943cd81422e2a1e4c6cb0edd04261dc81088783008c20781e484d30cc41fb826906010eb622c805901910eae051893703b10e960d3827100ae26321d1c0190046290a049c0a3070e12b4049439f80ae322a1cbc1a1013201e21c4c8e919710e1e0518e5701260afc096438389ca0db41b4844906de137a110c0230e2e1aea0a8c99b0dd1028605080f1044205421c0ce6d0d821b147378e43029a1d740cf435190ea0ca21a3c6a105fb227c380885d11f107d60e1818902da05bc03181f485e3069c0a786a1113e39fc15ac98b0601088611080b10692095a13bc4590a623992110c27704410a8608480b9075e0da214bc37512a10a561b68369094e1212149c3b50211083e1a4804481e30284078820e85031b24736410d80b6043213bc297052a0ad416f8297052a02ac03a42158046190a078c21509da03c4103827716be2e545cc8011054109de078820716ce2eb400882811686004435d82510e221a843a98e59029e15dc0f0852f176103c627680f116d22ebc5ce8b450d760bc438840f1840e03c45af895304ee02c405a822105be0a54149807b00ea0bf41c3839108c602ac05c835104ad088612a822081e32d9c008820705e209543608711016a088414a807b06de07842cf86ef02e61a8c0b780f104461aec1008b3a866f17ec2ef4335829e14cc396869c84ef2e840088b990bf615dc13b8754863b39d41f542fd89ce13941b585f50722113a178c011040e39bc72c814f03c20684177c36f016a01ea050c215014102961cb80a500f10bb61ce811300f50b9613586cb11d2034410242e3914623ea16bc40f00460b5a16dc26b11190b5e1b5836908920e9c1f786f106410b46381831306b10b3e02b826b034e0b3631e82230dc10b2e135810e858b0b5c17281830d350ade16085bc856b01ec1f1807482130e1c08442af831205ba152c2b505490a9e1a38326854b0adc0b841f5864607d4191887d0a350a860d38efd12bd0a760d3819c85130534450869e84870b0430f41f583ea146a0f1c1b9036601ca086c37512be22f4374831d140502860a880a1021a2eb2098c6a30d96078a086cb67002204340988ba916b611642a783ed06561c1211cc01112be0dd437782430b3d04c60868b6709da04c437786eb0d9639f41f683eb08160c9c284816f044623bc5bd8459169d04c600881e10602))))) (q (q (q (ReplayFast.packedGroup 6 0x13c4608447f85ee2f2a18dc73306360d72085c10b015e01b427884ed1b950996278826488e7071c47b4397881e1cca057c0af072e0bde0d3846482170bdc1cb80af081e1ccc38d86cb02150e5e036839688cb09ac13386c71cd90bde27882f68707036c37642f780da00946e140af85ee01b603680af0706109627984ed17c50e0e279806d015e0e0c21284ed1a051096135806d015e009424d840f08b2218c43684ed198d0e0e2768c5885a313b424e406d87060b44057802500da11941ba8479062f13cc5f0406d870609ac02b80af004a1094036837508b221fc440835b062e0c6c37d86ff0e6e39643408e6b05f6040410183f508df0904092446589e62f7a216c4f317810c4e136819e85a30c4c01180af004a0e0c02b826b085a0dd4168800b09e6299c282839f198910b62798cf8870702bc2798382862702bc189840f015e0094135888b084a0fdc35d87150e36141472186cb1c8e08140e3822302e213cc661442589e611ca189c025084a0dd421683f70d761c5438886fd1cb20e8418982fa885b13cc2778c5c884b13cc62a426780ae099a1d5c0cf02050c5627684ac835b0eac72b40af815e00940d68c29179609ac18a83f989da30d218ac011034e0dd402d819d025e1adc44f8643062a0bfa110c05707f106b62768023015e00441108ca9023e06b2110c02306b202bc0088025085a047c64e40af89da009411080af179a12641fb8211050e1232057c011034e10941088465015d10960d38011004a11bc02b826b0dc2067428282230d6e18f473f864317de0c7c399422180220094011840f084a12cc1fb811f0442016c23f44b3804a11f40f2837e884b103c0118011004a069c0848359084a015c135898c86b3016c1ac449d89e61272256c4ef1ab112762778d0e893713b42798cfa835b13b40d6449989da13bc61f448d89da30aa23fc4ed193d11f627684ef1c2d11e602c84591d4e11de1fb890288eb00942778e1a85a3243432382d0870713bc0128c5506ea2f04011838318ad11ce2778cfe88cb0044128442d89de3842212c4ef19450c661fb831886b3004432386ef0e060dd41ac831311f104de026805715c502360d4819c804b13cc01281371a0901b627784f31a0d009609b806d180610941088137011a10b4006804d034a11c440f82230c7a0092046c425042201b409b808d00222b640d2814f0d3e39ac736826b17951096036813708d901b609b842508ca10940118137011a01b4584444d89da13bc6cf442580461094108844d085a11c60068470889b1094108802300221134238c04d034a3932226c023084a004408f8137011a2ba2212c137084a04dc008844d009a069410a86b709de099c656444d826e0234226446f89de2f42236c4ef187111962788d6e88ab12dc096442589de13c46e7437f89da13bc65a41ad89de3892036c137035a1a8403641ad8022190c0258c7880db13b463c804b0022001472c863b0cba364c1bf81ad121a17bc036875706561094542445389da364a226c4ef165d0bde27882f6826f13c422681371ae5113609b844c88a30fdc604444f87ee1aea226c08d161613b42778da507ee301c007840f00461aec3a0871b06fe191c0258c7a87f3085413583f8886713bc6884319863e0c643864137826e0234219844d001e13cc0a0444d826e13cc2788ce7026e0234277844d088a13cc219837f07ee1d042078be4889b13cc688444589da13cc686444389ca24bc323836f0e3610de4c9836a886713cc57b4137826e0044006842d811a13c458c4137811a1394282813700ae10b444f8e7f0c86085418f831907de11241b5836f05fe13c4609442d84d6015c35b86c9033a391c10281a5034e071c111817109da2bf209bc08d026e13bc278842d009a08545e3825117a104de28286a10d6e13b427784f1026e069402680851d76053c0ce8173038e08440b689c0826f2b545728aeb026e2bba216cae515de09461fb8250826f103c084408d89e20232078c4ed1ae1023604680f1026e35ba1c4c1c70add04de07884ef011a04dc6e7429d82061a0c364413789e613b46728dcb04220e2464340f1853a02342168137053a13bc0468c791806008c47486ef011a0c4427980f101260dbc2f78a84826f0a740468137085b00442798cd6826f13cc14e808d086e335c35086b700a613b46c981a7026e052c0cd875d1a3d0a76279829c87473b040be89dc853b13bc188829d01e20e4c1b78093011a10b4682801104220e8c21986a10d92053c73681a704d632a2219c011113e190c47c805706622952216cd071576004400c8331121a015c656429d89de023414e843318ae2f8402984430016299c1e7842c8887315c08c826b00a6007c27284370a0a18ec3648cc50cfe08140818223089205c41b681c7074e198a219c011042210dc13f801f086510de00f843580a6190a14ec01f1a0e32b461c801100a609ac1ea81190c761adc33f810308920b2414e8e2488671414218ccc500a613b472681a71a9d10b62828cc488571414664410f838e391a012c025021d0cd62fc8334884b05cc04c804282a7054c0cf4423834e1a8435b84098eca398a1fcc6b703390fce35b813687c70e441b5848900f50f76135865a87ab007c1f4426589de13b46ea4197991e09ac6bb408d89e6065c18880f107260e3404683d50ad2) (q (ReplayFast.packedGroup 6 0x74201427d8396046473d827d0d610e0602b826b06ff08ac4a742e58d921a1a15dc1cb0cc509fe28885be82a3016c0a8400189e609fc0008d04825b0dfc2114111834e066a072c3a11cb6257a03ac0a30576039409681e3039e01d4088807284ff00046ca82e500220e741d9839d00ae0e74172827f002200041f9821107010fce2768d4e879b1a8c36581e88767008408f438184d60e021cec27f000213b4654427f85ca0bdc00082e504fe0e740a282f30ad20f341d9829300b632721d9c04d07650f3600882e5042212f41ce83cd06fe000464e43cd85ca09fc1ce800105262d5213fc01104fe08ac1ddc1a7109909fe00d8001028a08440088431086a09fa1d9c3cd15a10e7617b8001004a324a096c0a31cae02441dd812c86ff0dd417e435f82de05b411184be86b30a3c3488720852f016414b42e580020b9218ac3bb076602e2181c41907760ca2172c4ef1c4d0b8e00d8642800313b4000429d8656153a0a8ce650c66040a089c0b90143028c089839d00ed024e14e820481170544181400189e60284045800b002200040498c59086629a2050c08b0022024c01284f319dd022e00080930142022c2b483f7120202641d38359004200541718c690756295a171c45911c611da045c08b0002024c05082d103a6008417183a70652102c226886306290b8e44d82e508990b4622c871b0e0604ce399840b05c502860008093004a35f464a845906be0eb41f680210e3634e417288628117024c1bf400189e6024c1f981330022126c149800f0022024c0008b65159e13d4050400180160044001800101260b441fb84ed18b229a408c808a85a3024c168413387e6024c20b844309360fcc20b8443026507d60a484ef03e904ce27680931b12102404c86a30d9611841088133029a080446d8d4488c3024c23e444389da0a4c0498bb081cb061407240d587ee035220bc3f3082e006c06a441789da024c1fb84ef1c5d102604983f708f90fce04984ed004a37e21afc02501260fdc2778dfa85f7069c20442db8e361bbc497830106de0cac1b58327089238f20bcc01b19b205e469081a700a60a8632183f2812713cc04941af835e0bea149c4e5070508e62058449064e0dac195836f05f506b61ba844282f312745c0410b814601da056c29308c611841504093812608e41ba835f035a0044085805908b211e4036813d0df61c0c0108015034e39bc72c87390c9222340a5814f03c214cc0cd81dd04920fd405686a702f1042e16d810a86bf00942778c7508f2360211cc09304720d7c0088cd886bf024c29384ef06be363463b83f700ae02643238021002a347454183ab83ea05221afc093075636941fb835f01320edc2468b80875731fc1fb835f01320edc2298b4e8473009427284ef1b020fdc6698c751af2004425d8057034e1a8435b814b033605cc0ae81c702da346a049c4f301260dd411c841700b2116403686ff0d0239f4399840b06520e9c13583ab0e6d105e11c809306ea105c16dc3f700b6245211cc09306ea009411c845908f212d40d382da8473024c1ba802518a6016c27784c1193200841fb82110472318a260c02518a6004427784c0898b040c067820489871a0408144c1827a24bc1fb8c98897f071c13e444380da153c37d832b123910ce1a4854e812713cc049429386da0a4c1b5412588660c0a049c125097e049417b809319f9049627981248707209c07540d589aa026638d86ef0569024e2b483f70986024c26080010006002c04c8a6b0886070a04cc11914d6022e0a481c308160e9c1f587130cc219c404580d501320e0a260c56907ee130c049835f0982110e1db8b6681270094660805704d6008411584430eb6003c00581cb15ea024c53144c38a4e15a41fb84c504b6130c263c00b14d5130e1fb835f09820edc511805709851316012805704d609140c48a630016130e00a84428983006c0288442897f316c1fb802509ca0044084840b097e227c25d830106560c9c64844bf842212f635088e48977227c73f84b983c210ce07083ec824b10cc20b40ff8232006c13580570c8618ec07f86b70d9219fc13382050406040c0d48124891b006c201444b932a03ac5b34433891a10ca092c2250896049225ac4ef19e512ce0d38266895b0044167448d8022069c02b826b0dc2088c115863d091912760d38474891b13bc6af44758022006c02980050c7639bc721840888a7006c26a44458b7e0af615e84b4882f13bc65c42a7868a105c1934285882e0a9a075c6f7076e03aa012c4f3004902be02c84591cbd01b602c8284804b00940578444804b02bc012806d01e313b46024025804a02bc0368452804b0094057806d089a13c407880230022113c38d835980b6191a012c02500da02bc2768d88815f02bc0368cd7004a02bc0368cd5035b314427784f119b633440a0c37508f102be27880ae821b01641d481df112d02be036814117fa06b40578375021a11e40368c02821b2f2c00883f7021906b603684ef181105060368025028235b46b78527081e0d640068009160a29fc639889b10fe0e9c1d4836f035a2dda1acc05b004618fc73e839718e505060a0802306b10506036802508ea361c00883f701c631da085c4ef18fd02be03680251b1501b608584ff015e01b40a0410b815e01b42798ce6815f02bc085806d09da) (ReplayFast.packedGroup 6 0x5f40008527035f0bcc0d8417d83de03bc156817d178600040f780ef055a06bc1ba817d00b20504057854f122a1bec1f8873907ea2fda0d7c17d05e206ba1f4c01309a90bc60008965006d06be5f7817d8a4e000417982f103620dd40d780b102fa29321b1c45704da22320d7c375000211640a080af0df61bfc3818e590e7239ac73e8649035e0fc42a783f5018a348a18ec63f0c86105a18bc411063a0cfa178c52700020bcc0d8800118ca347402b80b114e20fe4005831685cb05fc0ab42bb89c602ea156c45317be2f040f780af0a9e1bec1958e590e8a12620bec05b001625720b3c561097d03c600d832e81df07bc0be80f1179e03bc0b3805702b607542918c471686116c138801d039639ec01c86b7110e39fc32183630e7e0be4442416781de00040b384ea835b0fdc0d64167855a311c5a1845b04e239ec0b386b50ac21c7c19b8c42855b15940b3c503188903be03f83b7064a0ca420580ef0a4602f602b8c4708b609c460386cf0a0639dc46482ad094a186409480bd0f1103c60be83e903de000401080f10a0631f41788cbb0456002c0b38001076e0c94194890101de0fc41fb84e9098232e20b3cb5900a6072c32189b70d4a05cc0b340f183de0fa40be802101e202c402b8a87001623a438d827d17020aec15083a70342240474884bc84fb0edc1928329081603bc3af85231b5103c6010822b096a03c4001826b05ca09f437082c7176d12d61db83250652102c077852301e2000c00584b504d639dc3ad845b038e395c56444c1843e12fe2e5859081df209c1db80ef0ded12f61fb8da4896b003c00580b1142d05f60be8bcf02fa0fa40f78c2d06ea01640a080af0a9e113448a86fb0e720fc400083f50162291a24dc73f05b71c5416d871a82fb0fa40be8ca106ea016c22682f088ff115c136847e874302c452e42f1816229620bec3e903de00040be83a106ea0bc402c8141015e153c48a86fb0dfe1c0c1f887391cd6192406283f501622a221fac21f1d22055c0d085330bf2144409343a187420fdc17281ad1b210e8602b83a11b1a3644748827103420674721896101622a0a1d0c0570042126a0bec1ef07d2000425a837502fa01640a080af0a9e245400786ff07e20fd43408e6b1cfa1ccc2058329074e0e846d2821f0ac6278a25ac4b51b160b961fb8057000208ac13582e5040a1b8444f8e7f0d8206841f5872b02b2102c1038327131e0cac44744b580ae00846c5849b845609ac17286e10c86068400580b11d222ac21f4cbe518b63364010822b03de126c25a83e8852b0a5419443e99a2a116c13782051cee1b24205832908060edc00583e916cd12d6000849b0a4613ac2b285031a25126e0f7845317be0dd45e080590a9e113424cc3491471114e2298c5a88ff081473b86c908161c043d3832888a707bc67e845905e202bc37f8e7d07de102c201c14914d50a5e2b085cb0b7507be0008453080611b414b840303de114c23782551a3d11be00082eb92fe00dc16c82eb104e075a12ac0010162095400a800b08d7015c18b44618d920312201c4530a4e00045f08cd7198a315c02b83e514ce002c00a89610c86390c364840283df114c00081ef08c20a5c62b446188a60004230846b08db2fc44b4803688d7000417880b104a91186229852700022f8466282f114ce0f961a4818902da145c02183e51ce5114e6558d05186e02c40108d95157208ac00580f088a311741ad40b1831e3b94058820e83df07bc67c42b98312299a018c5cb02b21644018858c852f25ec01b8c6684ab24b401b8a7283df276c01b8d4282fb008414b40bb8c623b040be80bb02de055c0f782b904aa01ca226c00b002e2542216c50318d503c602b80f0884b114c5a6403792fe05fc0ab803702a9105e73586b701890fe600a802114e106c60bf81b0876731340108d6886bf16fc2dd82bd06510c5e4b0863f1c8639ac06242f18016005414b41c182320d7a0d8c15702aa18b40b7816d04aa07bc0e082b9103a06c2056c52301590b6e72186cb0189096e2fc82070b2508e62fc858c81e3190c1724001804a00040788239004a03c40008bff179209ac02b84f317ba00440d382cf09661b8420b8bec847313b460f41ad88b617ec138888881e300040d68bc5035a000407881ad0002300c27784511812050460082930a4e2cec0288239003a004c12d8bea847308e400884e50c8e0b6a150c01d0541096e12d8a3c847306b400084f317b106b600081ad047213b45e642398472004400081ad179613bc5e883f704220bc211cc001085a06b611c81ad062e08441d983dd87ee0a1a1d9c00107f20c5c0d6800108fd0c5e0008239035a0c5c0a08424862f000418b41ad847200041d9801107ba06b424c443584d61164431840b06520e9c39b8e530db10f76000846c8767000427983b28743116402c826b0e6e0404237820284730e840008435089a0fdc1ee82390d9609ac736842487bb10d422683f70742000427384e5185611ac5ef801104220f7404c444d8742000424c444388161d7a21ac3a100020fe21d0c4f3074108e6272871b0dde0fb411c83ea8743000421a801100ae09ac25982f7034e0b3c35b86e10c8605941d0443580022f92218ce5d1cf5105e35b840982ca190a201c05702a709ac0a943f3873a2d0a1d9c4ef17cd0e862778bf6873b))) (q (q (ReplayFast.packedGroup 6 0x13a46238239017a0a7420585cb06bd0cd604482cb02f305e45fa419981120662197c05b06b904ee09d8c3685ff067c123c161040908062b28eae827704ec0008201179e091c2758561053a0e0c14a83af076a0b74178cc4307ee1cfc1f9871a85bb0e0c00084eb0ac20224620897718962d2415383f7073a02e438d838f086d091e04482470597148461e4247848e0a766168c4304fb0a740d8424789d20224000824717ca07be00081ee84f30ddc446424797c6087c0184239803a09b4029843084030004044856509d6066628f8c3c81e709bc22d80f30b96222410382388277066409d808900022fcc5eb8bf117f602c45e181ef17ee0fdc39f89010e2a1c6c1d386fd0dea2fbc1db82f083df1e042b0821f1d22172c29d858c83630fdc3828476833304ec0008199036211b45f041b183de06c2083c2d909ae0b8413c810683df00041758be4836300040178039005600dc21a8bde833300044ad8037178105e621a8c2c82ef115c1d3880882770224000856509d6147c5f9808900022f8c4b58036825b015c4954097885a32ea044c0891b2a04ec096808902ee025c0088145070605e45c0412d825a06c40448d8a8277025c0088089025a04ec0d881771b16148c6908da900420e9209dc0890276300c09680970a4e000402b842312120f94542413b825a06c4044809700ae108c73f813b02ee12740cc41ab80ae116c138875f019a040a0ccc27d170105de0448c068277025c211808918022424293800107ca2a0a096cc7d011304b40448097002206b41678d50825b022465540ff876e0ca2075c22f02110396028801b023203ac31f40898112039407f822f012e04260d380570fed03fe07285030112025c00882cf17e902260728503011103be1c881b4811303bc044812d05fe0b2a044c00101de13ac2b1808905fe3282044c09701120ab463840ef81fe148c04b801101de06640908211197103be04b81a701fe148c07784e901ca165c0088bcf045e207c10380970022149c0008c6b03de0c94194890108760fc420f85930b22132c30882d305ba08ec288816e81ff3284077c375025a016c2b4891507e203ba072c09700220cbc0d6832f0362039407f809700220cd409d835717f226a46b283f70422042448084bb08160e9c1db86a10d921d4c0a48b73029a053c100857514f6198c0bb81ab048d0d5e19784ad012d04ee6a5813b1c410cd6197800101ca13ac07f80970022158c0d384b300ae09ac37086b7066a39fc3218bf91ad203443af4335834e015c166432f81ca03fc65d42cb98ca328c09dc3f70275066665f83f7027631c207fc00109d615842b280970022069c07f81ad05ee12cc02b826b0d6e1b8473f8643044618f46b3875f01a22fda07fc097034e000427585610aca00440cc82a101fe0b2c1c18b588333025c0d3800109d615842b28011025a0b2c19784bb0d421adc0a78e63042205cc65f8c6d02da09b40e38198865f0004275856107ee31b41c1811708ea2f4217fc09718d62f3c1c1849d16b10b2e6538ca304220482096c09706ea016c096891502d30fdc63640e581ca05a404b8011035a32ea044c457011105a607280970022069c0b481b10966015c13586b70c861b84111863d17f2352c06580d10a460f4c1d942ad80b604b20b4ccbb01cb025c00880e502d206b60d384b300ae09ac35b84090dc105a604b8011034e05a41568901054206b465042a180a60a82156c0970022069c00083f107ee13a45e7822b103e081c25f8cb884ff081c25f4169812e03fe0d3801106ea016c0b4895081cb03fc072413b812e004410881090262102c09d41fb80a2006c08c84c30c7d06c622c808881ff025c008800105960bdc0d384b300ae09ac10386b70dc2227c73f82230c7a03fc1f882b481ff13a425f8d5e81130dd404b801101120e9c1ab86fb0dfe396473e82ff130e0fba044c32506520cac205808911f1039604b801101fe24041d380e503f631941db81b1013107ee04b81a709d200440fd8109109a102c111832704fe05ba0fdc097034e0044293800103f6148c1db82ad093a2d6c274810f0b960c8c15ec4450b750ab62748bd1166e043c2e58053064616ec15e863c83f713a46518525021e172c1918ed50b7e1794111858d040e207a0f7c097179e328424e81ad876e2d6207fc4e9012e004400083f107ee03bc07f8c6d18ca148c2e58591040e0484638417d840e0cd208bc3f716b5043e2e581bd0a3207f443e40ff812e069c2938001179e328424e852316b20edc1928329065603fc224836706de0f7c28e817302de05b42d98e730a2903fe20583f707e213a4008800107de1c447378e63029e05cc103816f044616cc77c85911c7103be04b81a709d20044000837500b604b417e8c6d0d421cf40a7825b0a65025e04b81fb01de3322075c67301b1025e0fd8097055a00040f7817d17ca33645b3826b00ae04640758d15035a0f4c07f840b0016100a075c01b132a148c37280ed1a260e9c208833f065e1b0a04bc17d104e03ac29182ad03de07ec1db83290816336468a826b00ae1d7c4648715022e390c0878096855b07ec62d41f9891e07e20fdc0ef02fa149c0fd82ad08de0fe220bc00b07e90fe66908a7700162fd41fac015000211aa1f4c6b708c10bc659c83e914750ab62378c6a836310945e1417d855a) (ReplayFast.packedGroup 6 0x8046588c9d006a09b402d831518ce09140b98029195a02944bd80a0814b068c62b40298076327402d8001011232a41008cb104da00d418a8c67048a07bc62b802903122952014c02912c2242472186c9035d028618a8c67000200da01dc03b0142029400084eb0ac2159401a805704d600e4062800f001602d41c18295075e0ed406e828501c211242428469090e154c0d082670d6e0d840a440e186d600ac1c780b881bb06d45028a19143a04641fb8ec6816b03140058011001e00ec00080a109d615940528035005e0d7c00084eb0aca00e401580b4818b00ec1358001014213ac2b08565006a03740708383018a06441358057062a044c0a98d5e8227015c3418e7f0c8606ac00d8bbc818b000408983f701321924365848d018a2d9a089c26b00ae0c546af805700020aec0a982e316d1038601d80a101ba000427585650ac200e413580a5006a00bc015811501c206441358057062a0c046a440e184d6015c18a84590a9e012421a80e10686006c089411584d6015c18a82ef05ae153c19581b11abd037600084eb0aca158413580a5006a037408a8383052a06d409d811703230fdc73686cb0131045e1358057062a045c35b815304ce0694580413b800204ec1fb80990c921b2c24680c5089504ee1358057062a000408b86b70d92054c0628cca822f015c3418e7f0c8606ac00a8acc822b064401a40dd84d6015c18a854f01ba10d419581b114f10296052811500220c0a08ac3350069029600084eb0aca00d4044811700220452050c03500760004050800f0022002c05282010a4200bc01c802b02760d7e008843306a302c467e42d7886a0b5a09dc001040202d609d8aaf14d62b2450b8a77036e019411580b510f211fa09dc435027502960058011014a0c0e04480b11a19028601d80350142148418183358112015c1358335062a355a19ac00107c90c0e00086e5006a022408bc26b00ae38cc08b8ac0822b2b0420b8d0c814300d401d80a1022a0c0c70f8d4704de015c18ac02106fd0c0e0c8830180ae0f3a177c2d71a8e0b76010838085af000415d8cfc84ff097455a81530d0639fc0d5864284bb24240a9c6c90d6e054a0c8ce1f155e09bc22d805701dd04ee000803714c9045e22d80ee822b153c1a4811482270a145b78aff0606044a08ac05908b20a7401080dd086a29da077c01512c218fc77b867f1cd6131206ec45900b20b72050c4e90112147c02b80dd01de3854044854f009200841a480a081df022402b8001002a242432380490d9202641f883f704d6385c13f820281bb022402b8e1501120004024802105a2192436580c5086a331a052c0891581028621a8a748093116414e403b8092002c008800f0006000406e84eb0aca04ec050803b052a03bc1428aed014a316a077c1b5140d00ee00084eb0ac204ec08a856501dd00b60db802d007601e208ac3f718ba02c452d40a18276000427585610aca0e0c05083f701df03bc0e180b106a20e9c3268c5481df294c5258a07122a06dc177806481430c0c4c48aef14b602841428315070d012600080dd09d615842b28035066a0e0c14a83b505ae045c04c86a3009202c41a48149081616ac3a085130a320dbc0b9819106d621f423484870aa606840a58c5a8093022400084eb0ac20e0c2b28295075e0ed41538117009206d412e80b9071e07b41b58449022a121c1f685530e223964180832b064e16ac28c879b018609847544049876a0ebc5ab897d009202e40778aea822f014c08b41b5872606d216bc383000213ac2b0835f05ae0264323802100362d341d08a2085af158416b435f802a191c16b8098866b0e441ce800109d615842b2835f004215940008335074a0fdc04c817706a20f3463843a58ac2296c63683a1829206242db816e873b000427585650ac200541af839180b632821afc3910c8e0d7c65f417782ee24021c8c2f10c8e328c1afc3f701310d5e1bb891485e3115c14ec6470539037600080dd0022002c178813a86a30e8462f413b811231640588a5681bb000406e813b05e3080429082f0866b294c63283490292062428c816f0b96018a178ca59194232f40a481c308ae016c20583a70a590a7677b8703114d03861bb81a51119037601a80e10276148400a800104020a7406e42ed83420bb214ecca108ae016c16e40dd89d20004653805b0c8618fc4a887531cfa0dbc1bb8af101ba0a7465f83f7042215d41f585c308160d7a14ec5cb097e0a741af42dd802a0b720d7c187035d0b7677b896108160d4215ac3f70569037610380b501ba393214ec40b0da506be102819f048a088c0e381831d95038604480e118b600d400a813b0a4206bc635822b194208e602d826d129d06be09d85210ba600040178039005600da09dc0891965038665e851f196502f600081ae814b3afc0db80a505920e4c08a807a806b00d4005801117ca02c45224035986e2f3c00080bd09d6158409d80e1047200d41c182f0806b066461780590a9e0cac1a48a47002e1134002836f06ee1964737803515b908e60708bcf000202f427585610aca04ec62583f7120208e461983af076a0b7211cc21107b903865e78001017a13ac2b08565027603840cc8c4283c31c8c20a419987ee03d2070cbfb18960fdc10881310e361bbc23b83ed03c2038461940bd81120b2c0cc8bcf066a)) (q (ReplayFast.packedGroup 6 0x3cc138812302ee01e4000813100ae066408b800b035506be6788645154506ae0c8839f14c506665ee8191843e0b9208bc05708b601e400080ef022e33c20bbc3f70e7e1c5438d8e430d96081411180e0824701e400081231c0205dc001800b184206446608a6f043e26ba0c8c22b19e20b1c370412380f200041fb873f05b633c2079c07904e2116c091801102ee06440cc80f31849066603c8271002205dc22d81230332015c07781a3873e2a9a0ccc07904e200440bb819101e7158407941918332004422d80791846015c077824503122a920bbcd3b05ba3082099c5610b96162a096ce6b0e3e04b4101413199e6275c01b40f38022116c00080f307e2172c25f858b040e17e4098876f0bbd04b612d85de8247046c610411d845e1ef208dc22f10dd045e15d8aa2822b239c07d8d3e80d3015c03440fb8a06380a066c151019a04f2078c05708b609c43af88c90d9e1c5438d811b023a19fc72188e90c3204040ce800f0f060a3474e828e81db116c22c8dec818b116c6f640ab8156147c2908d908157368c2918d8881530fdc0bb40798052031407880fb00f20452021c16d0152010a03cc0291b1601e4008800b19b202c45434079805214841c18b81003626cc02b80010c8618e435b81171a42070417580ed0306062466c83af015611d40d281a100f22c2a08bc5031cf6369c13882011b5104560448d9c81f700a463e40f180b600a40628c7d0a9e03c41a48a8681e31164005801512c2074c37e871b0265038642f812c818b00a4603407587921782016c0550c8500a60708011018a00a416e80f08053038407880c50052015c008826b067e1b24321801b045e00b404486e1034a388c6a889e500ea03ea014c0c5005a00a46aa826b00ae054c122890903122af2078c02d19550386070850301e103ee02b826b067e03ec55c40f181c2031401680f1198a315c02b826b067e1b241228113057103ee08986c881e300a401680f1018a00b412a40f1800238ec63340e1818a00b40148d09195e038416e800b01622af2070c02d005200046aa82bb082e2af2062cc37005b038428180e1018a00b400882dd005232ea062c0c501c100b60708503005200b468940e5882208bc31f8ef70ce639ac06c80fb067d01e61c9807881c3048c0d180f103560044044826b032206bc117841101c21ef407281151aba35340da8b74822b022400081b10a460e0c08a811716e106c66a481171a8906be07881a3024606ac0148d60832300440c841ab81b600440448435035608bc20887bd01ca06bc70f8e33036a2eea0d7c001035e148c27583830ac62eda0d7c0890002386c08b8e148357015c21a80db002200a40d781b102a6015c04486831cfe190c00d81ab177e38d40dac521070506c602b8011060209fa0d7c089000206bc29184eb0ac638da0d7ce19022e3882078c1a3024600b40148089000203c46668cc704d608bc208833f0f7a1b246678e7f022e0fac1fb8cca81e300b40148089000210d402b826b1a2608bc208833f0f7a39dc36186c9089239fc08983eb07ee06bc078839f14d903c6000852309d60e0c1b6856304960e9c07841af99f6340408b8cfe834731ac091802d0052316c06d8011000206bc27581a3070632e42b18cbb197a09b419f8b591cd6006c029863e834700040d784eb0362158c0d141b181b632e20d7c089196614840448cb30a3e068e65d822f082205fe65087c1197905e602b815282d3158c758413b8e7e39fc0a9412382462f3c5fa802d01122f94008805704d6054c1228643031229140098b4305960e0a091c179179d045e28f8ee281b700441fb83cd013100b6014802d01b6140c0588cbb082e2b1a08acb6d1aba0376291838281b700b406d80dd00021044117802900ae09ac19f86e10d92068473f8e9107d60fdc71d8d5e81bb00a40008e3b18d5036e016802901b6000420b80b11c7629ea06dc0011c7631ba016c02d018b140c0148c44805b00b42378bf4805b0374016802901b6140c05880c481b700b406e80290a0608ac0708cba805b037406d802d18ca105c0588a70805b037406d8029022a045c04481230a9e1164135841714f604ec6b2827d08f2003c1b7802d160504ee10f8e9100ca068413c8b028247356c08bc22f01c104560448c6f18d2016c20880b1149a002c00a82f10c8e31c438d851f0e7605a41f540e188b209ac39b88a51ced037601480db01ba30c42818bee81bb036c01480dd0a9e00a406d80e1022a140c1a48a3a822b0d2452440e188b2016406d800b053a005c5fa40dd97a6140c5e140db800200a471d40c5994a105c55940b588ce00aa037c05b04da0c5201dc0db041d00d601b897f02fe13840aa806f024500a60008029018a14843c086e5007600d405a80dd00ae09ac14a8039075e0ed408a811715720a14070848508d2121c2a981a104ce1b8435a822b1cd633147368d52822f09ac02b800b002a341418a811f1aa5045601a826b00ae054c122811303122ae2089c00b10c902d601d80351956105c05a40dd807632aa062c0890076388a014c03b00520044682803b0052002c05ac0b11571029608c8102805300a401d826b00ae00d405283151aa102960528301157101d659680751759029602b8035002a02863218152805300ec01480110016315c0588a54805300ec00080891952) (ReplayFast.packedGroup 6 0x374422e8dbe83cb323c64384571909025676d84688123024422a809483a31afc3c441b1890610e425380b8835f013c1bb835a83470c3418584390c5d06461a089a10a25055e1c6830a82a3116c0fd40cd87ee0332099c21f0f4501e6277807881f7141407d412589de04ca041c5210105048e2818b28822b072c3ad41138692146207ec26b04061b14721826681f303e427780fc806f13cc01b40fd875613b407cc1c302920d240c484af0a3210f420f40ef8a46106a073ce4f115d039602c897481c7084414340cd8e361bbc09240bd831e3b9205dc051023208ac049404383860d240c4804280f315843e34035806a2f3c03c8035180d02ae73f817880f300d405580790a46147c05d80cd017a2fd2066c035015601e428f80bb17ca2fd42568c3c80f301e428080e3006a02ac0008eb5186203345f482db08ee1cec62440cd806a0004055826b00f200440d8841b0199038e03c850101c601e401a80ab01ca000475a85051c762fe2072c0011d6a2fa2071c0790a0202ac0008ee3006a02ac00080cd04d60fdc73686cb0245033675a8c488177141403cc03500f2308201ac0cd006a002c00880bb03a100d60668501006a02ec65d4035800202ac2b284eb04021b940668505017632cc63580351942016c10a8422819b01e464b80bb81ca033400580110156038c28f85230002141407383970e2a1bf40578ac113da355c05d8d0c81cf351c05e8cfc81cb01e46bf80e300f202ac2918de704d6116405580e30a3e01e46fc888b06ea02bc0a886ff019e1d9a066c0cd0782039405580e30a46362a072c0cd0046103c05580e30a4614140f28057042a05e46a340cd81ce02ac07185230a3e033407280791bce0dd409e8cd3017a068a073c0ef019b039405580e30a3e148c03c80e704d6379c22c888b06ea0332073ccef00ae0b7413583f501cd039607280ef0156038c29180e500f235e407281a700ae01e41ba80af027a1dd40d140ef8156038c28f80791af9039605580e30a3e148c03c805705ba09ac072845901de039c0d3811281cf2a841cf8d3881cb34d41678de481c70454071850101ca0fdc05580011d6a039c71d841b1a2d039e055811501c60fdc0008eb50321039607183f7022a02ac00080e51d6a106c2808daa81cb004408a802302a6038c0ab8115002203941fb80ab00023b8c0d740e58046103c11780e501ce03f407c8283067d039e011840f01ce0fba0d7c5051ac90646280850508363592071c0e3035e04540c8800101563ad471d850119b9064608a86bb1cfe05e4071c11501c6055c28085051a49038e08a80e3022a1aec38d86cb035e02ac000800b04d60cfc10282030456081c75a8190835f045400880e28347008468d4115822a01e46bf411583de055c0d18011001601e400081fd022a09ac18b83f7035e38020fec2271a7d068e0d183f700f202ac00082248347068c03c81ef02ae34ec00081fd044f276401b8cf4834702ac03c800103460fdc112cee31c01068e0d181fd84d60c5a0d1c07903de055c69d80ab0002068c7718e06834709ac02b8079023e00540d141ef80f203ec0abc0ab00023ad2055c157015632f20e0c6430845055e0ab800b002202ac03c80010382325a0e8c001038314146358c5b006e0aec4984139846a07440b840d3826a04e406941ab8a02369a0c8cccd135e29ea0abc0ab179e02ac0ab8c7c82ff0f8407841778c4a189c2ee41578382055c055850502fe05dc01ac00118d6316c01a81aa82ff055c055817702ae141413681c109d2103c055800118d606442e581ef044605fc10285210d9232cc73f812111661aea0f7c4e903a705c42de85bf0962090a0e0c1c1015631f20e0c1c1000213ac0ab8505015605dc635856103550706000815704da02ac0d88177044e32e20d8c251050106462828c6b032232e20d5c00118b632e415d803704d224c20c8c44f079a1c6a0bbc5011975055e03c80ab192d045e22b811386ea2232079c51901e307f42af40ab81e2311c07880010156045c00580f30226337c15d8a8a822703cc0558113081e00e4078800102f239fc1f78449005600dc68a40f3822603c40798117001602ac08980f1000214146678a7d05b6063c2278157043e359a08bc0ab022603c400080e307ee045c0bb8dad0322337a0bbc1130046000407880e307ee054c08b40ab8226008c02b80f10002004407188e90c860fdc38d86a10d6e0e5c08b81771b5a0bec05582270a0236ba0bbc02302a7015c05041178046015c31f8e6b01c60fc4079805704d60b7407282031ace35a41038166822703c403c8d850002044c008800b19ee2aa408b81771a81045e13580570456045a089c0f100f23614135805705ba3504122815302260624554417784d6015c1d184171551048e377871b097103ce2828d2681e303cc0918c0704e2015c22d840f00461d7c38a867f0ed204042ef84810a0203c2091c0f302ee06ac0918501038200040d841c180ae09bc09d83f713c22f9a09dc057027506c65f28c45006a10ba091c12301e506ae008817701e6015c0a98e7f0c86066618f875e82ef05dc079812317e905de28280f282631484217412380ae09bc22d840f00460fbc77c8ef70e2a0894114800f0cfe390c3b481011c8e01a42ef81db0df101d62d385a300ea081208bc6e1031e268a079c0791afe)))) (q (q (ReplayFast.packedGroup 6 0x97e02b804d15cd090e12f80210485097e12f8b39002e287a12fc01d0036097a130c497025612dc194425984c20962132c2651b3611746c3426588b2116c6c840258026009212fc0131475090e00d8015144904860d382db0241035e13580a4804b00143218e6f04bd0006121800101ae00945e34243800213cc27684ef01ae00945ed832d05ee30420fac4ed03e905be0048a3e829b21dc1674147802e191a06bc0011ae500ee4558ed2804b09cc01d822b0446009415784ef000234cc27681471a5d009601d822f0456088c2768001004a139c06b82651b6a2a4c6978dd704220054004816f02e20a9c0b9850708e205342de8155162e1a8412180ad1212016c6e040d7807608ac11184ef0002035c54b8d3300e2015c64640d78002009406b82f71905035e00080d7028f0bdc63040d782de05c40b981c7028e084434e869f1c8639ac101800104d604441678c8505262d4201dc27309de13b400082810522035c6468c89149e23bc1d581a70d861b043388e6f0075035e27680010212374a01dcc8d149e31843928149004205cc205803b01ad0a462768001004a36d40848c82850309cc004801509da00041408265023e3222140c00909de000408483bb191909ce279827284ef0dbc13b42738002339a126c05b0625030e24980c282ff14640bf851283972e3c0e58d30839b0ac40e6420b809a082a0fdc29103f5092602c82e0806700cc75e422780b21142088c05b0221084e027828082530acc09441dd802209320b3c4ef02cd06f62e5856109de162c14c816682ab16fc25885bc806705542a880330c9e143c19940f78022069c35086b71cc6053c0ce819b049207741088213054609ca078c30b05ca06f42e584cf01e2089a055c7131c8a1c6c00c8035081e02ac07b83a706420cac282831b18fa322c635807d006e32e41e68c5a863723a438d40f781ee006438d80ab009a191a07bc03506360c8c6458c7d06021c543b4802515da224c3d28e8b0892148c2038cb9196603dc65e43238e3602ac00c88e88637006438d80ab0c8e23a41c840ab801202ac62d80370a0a31aa055c0091cfe02ac282831a8157002401b80ab19b10c6e0128d2107d23322079c0f30a250c5e13582e882531294094431584560452150c011054108fe11f83151a7e103c6aa43158822104c69b430d80b6067208ac053022907860f0865685b32e2401a8ba2846b191c379870305b2094a119c235046601ca182cae7164e2c1c59182f715e90c0627b838b077e020c1804303913e39fc15a4301861e0c2c1ec81b085f7390c034408b86ee022a048c0a301210b3e0298110813b0ed41d781b1059e027418742f18012235a177c4910a721842175c4cf09b2107216bc5230f4a055c74583d905ad0b9e1d7891085cb0c340de83e1020d0b8e1d88368844b0c9c1128324834713c40d142e188b21c0473f831a85bf004401b84c685b7000c13682d484af0ca4488825685b30c841f3835c85170ca446c84a909061c7405941fb8ae207ec14542bd89e2078e0a489730796070c21c848b095e078c059410f8b9613bc2b082bd0646043a0f5c52303d50b5e2918107060a118c1b5405f869e017c4b941a391ea17cc19e81a280a3014408c840f11910b4e108800d034a207a022c6b9008a02fc36642cf86160c341eb81b08597148c77141d199da08446f9404b8096001c31f41cd8c3207440e641d785a60b7c0eb42bb869a3b0a15cc26d1b790a6e2e780b283b3076414d8076835309d467781a915e909d60d381a51645099e7358e7d0e3e080c1f685710bbd098e1df84f7010202d413342579d16050c449424d8016003c504423f97da2fe42068bf084170694006820a847700444af4185804a13aa0c0c181030a01ca114ca53155a299455882f71505078e1eb834b0615068e257830b07ae00ae01581a2836300ac1144143805606c201bc02b006d02b601580ac827f00ac0f1410780560ff205cc02b12090276015809c816b00ac11f40b3805602e2039c02b00e5022e34c83f7011501061c584f70081017e059825680830cf4183402b820e27ec280824d016a0ae409f81430c460aec4b689cd082200ac020823a8057273415c813f0286188c4a2805f04ea3bdc35b844900560204131808d139d0b1e1038ebc8577015c15d424d89a61374083841f049909d602f8642849b23d415c423b92da008c00a892880bf0ae413a82b900be08ec00680070082248211dc05f0572250400480411235017e4a5824d020e001c496892712da137426982e705b208ec20f8939082208bc02f4107857213c4083405f828604fc3f9805f0f310aee026893e85730ae44e14295881e0a5215cc03513c90a560118ef6851f0694232428d9ca63b4a141c407061d0a060d2819a84ff007c321427d8a3e111a13cc01308e109d60a1813f0c4602d2134c4f70aa5099e1c5865282eb00240ba8e5084b739b40048948820f041c37280b4820f134c08340b589a60b8426b82d904ea02d212ac01701cd09462078ef68497016c46241e79cfe1c040f3422987fe101405c422789e21462112c4af083d07c60b781f102e1085e0c081cf02d9031610b8c91018a378a10bc2171bee1174649421788b2115c64d41fd8cde1c9c22f41fb8eee3adc10b415589fe0552052c051014907960f281ef83de116422d8dc883df) (q (ReplayFast.packedGroup 6 0x40958017035a05b404e8aa502d22a82024c03500920024107824283ab14140ea823d034635ea11ec1d51ade07546bd823d0629075628281d5049f068c6bf41d583aa072c00e806f006a35ac168824f001210cc53f41d583aa068c5ff41d5806a2ff20e5c01d0586141400e81d503950b6e6c480891ad90b0e0d182848397072c6df41d58a0a00740ea801d006a370a15bc5051afd0ad60d18aa2850b14146f34125809a0492042c04d0109084e0278213010b190c350808484f73ad407d427784d6091e32183170d92091a0b6c11f04220642024c1ad04d611640b682771b6e10cc1688785009109de11d8503000238bc1008e3682db06b40b681691ba5082e1f8894282db158c0d6850302da10cc1688eb11582005c474416d841637e470181910c1605b2024c0591b72012454b420b80b2191c3818169015e37e20bdc21102f50576206840f182d012600b8048810b082c0ae80848427058c0af827b042509462828de2848714146db423d87860b6a11bc5031b4d083e2198a9483ab068c6f341cb806a378c0148d8683270af41a7807d1be5027632a809d12e5053e38081c4827f0dbc1e8413d88b20432095c3ad07e20c3c1b7813c813b0fc413b401d813a007468241158a0a37c200ec09d003a32aa073c5230169027628280e7022a027464b411581ce00d464540e7822a007428184f101cd045601a801d19cd039e3728d12819b00d4668401d8a0a0072056c5031bb5007615b801d015a0334008800901ce2a541c6833b07fe0c22073c28501ce02e45c78ddb022a35ca066c2b7003a02b4266825102b6148c06e812b03aa02d409f8243019a148c20d83131bb10336474852308360334183413f815a0d1426c852302920a14000843f087a13ac10780f3047a064c16483930bd2179c2f58553058604fa073c3b7099a0e1a00ec2b7003a039c04ec4f1013a17ca073c00d00222c6200ec2b701ba053c0738017003a28c2073c2b701ba015c0a785230836039c5db811f1701039e171811f1616039c543414f856e03741288523057a072c00e841b171e007415a83030d422b4c0d28237029d0ad600e8bb68397094415b80dd11d21bbc38d815b0a46106c15a81cb06160c4e08f8d728617082c58d42b58a46106c06e82b5060f2edc171c523083600043728e37022a36920f6c38d05c607b20bdc17b029d0ade07d80010dc902d61c687a506d613c405a830a854300446b742519be203745d682510dca38a408a8d9484a313c42768dcd04a2388a13ec2f71bdd09460d382a0843b004415b406f862601bc650832b18b609f410e8c7d06660c1c02d805f197a115c19c802304a2002452c433984da017c02d8a510012005412d823919320cd611181d38ac2172c0e9430797aa2f24183805f146d0cce02f8ca1197a324c1838a58864f09b4193427d98b60cac189806f1942159413e805f14b2016c0048cb3034e2f3c48481118d421adc0a5875d02210c1e136800900320c1a196c01505390cae177821d83460c4a03cc0730c1a087403c41cf839e22a2189c31319150ca6009805505390c9e0098009060d0096108800900490c960c4856f07560d240e184ef12dd0c4e01a8caa860f016c11c8e5305d10bbe65d8501192d044e0c48112856f0024527429b8026096a117c22f00362342149c19d0d660cda037c06f18d50a261cd855080df01bc12ac1a30305094e4b983130ca905d600b8174824b069412a4097885e021c20381bd05de0492037cc8b012e01ba11dc21107ee3a0a037cc5b194232f40088c7d00de2f3a0bec05b0e2e3bca04bcc8b1956025c62d40e987ee094a04bc097078632842e980e902fa32ca074ccb907ee32cc4c089850476227c074417d834e05f20c8c15f02ca0a220c1c505192d05f61ba801102fa0fc41498f050bf205b6103807881ef069c02d825481d3016c07b40c3843e3a4403e80e90185041e2e5856109e223d40b68191030e10640c182b7020e06f20b6c5f311ea12bc19e84fb02da21c428c896707b60a6c0838399060d0ade1198073056e05c2191c21f1d2201f401e80c3880e030c3a34321809a0694006898c863706947594319863209b41358cb68633368c1388c7a862b00d404480291b25078e0f281e301890c4e1b783f106b63a9477942fd91ea17cc20583a70b1d09a62908268853309bc1014047808e184414c8ebc85eb0bd413582711b090bd663a826d19350b96117819485af13ec16b414380820b9c0a1808084ab002412a42e180a6241a16dc5031b31065e0cb827104da31ca159c26d06290ac6158800d000e2982158caf300122832153c05300ae2d42073c00901cd09ee13d86ae82af0134727815683b3028c0ec417d82ce05f4092407588ae09b403a826d08ae1f042d286ce84a70c6432382528547158c306858c845b00d467c4123845a1414091422d9606140457c4115845a09ac08a429384760dd43ef40d98232103c06c429184220482146c6270c5215ca11ac23505ea094a12bc37700b6095c17e81730d6e05b40e3821284af016c1bb83470109039e0d280e683f310ec20e415784161d7404240b980020e34745815701720d9c1e5871d06720edc1da81f9016502e600080b906ca095a0f6c0011d16055c3d281ed08820ee4059400189e20002140c05b08ae079c35b86c9051a0932139c43516c1) (ReplayFast.packedGroup 6 0x344076802f007200f46bc8bff021600040048112807b09c402b8001027605e41f886830e0239fc761830f02061d7c1b78227183624240638a9d0f7e00f4122410b80be2a02084c00104063a0c36483f10e0208b2082c1050215037e0478049057a034406f8d8b180e0f04004805f150d037e16681791cfe1d7c2078c2c81a30124037408f811e381204ac0cf084e04d2047c049068601ba03bc27100ae01a406f81008093012404a803501a204240cb8d7300ba00d403b8c8308b6015c0bc813b0d0639fc080875f020a109c047839302162a344848c0a811f11ec6da8121052208341ac83fa80ef00d409b82c91d7e14841c98449077211a41f18489036606e403b808f02e2088c119815d1df104de6e982910a02376c6458dd9037a0fc409d410981a2012404a8301021236740008e8b07e2069c63e811b8e7e3bd403441098092034404a80011d160fc409d830105de32cc14880971971034601a8ddd1b52012418080011d1602540688dff19360bdc2038e0881a3025402f82ff00122b22024c095006a065402480d11ad631cc582813708b6003414a8bfc81a300d40c08b188093065404a80491616003408d8259180d012618081bf032a0254068818100922b9c5918305066a0422024caed15b6116c024817881a300e40688b2504da00e4210819110d2069c5994191881a103c56f40d184da003402681a50636064435b864304ba108443480d11841097612c825c832b02546d48b35001a01340d2863d0446065417a831704b3003412c411b80be0c9204ac035000202346708cd319ee2f7462982f500720c0402b845b19de046c67a80951d160fc420388890bf633ca04accef19ee2bd40df81a910d63acc1498095044633cc25584a70b810ca61948e0e868f384c0308d9a84430884596800d056a3652110cdf71662366c00681a5044230ea1a2c2490d910d0e6d482cd1c3d0c9615a8157064a2a021a0c179067f0064321433b84da064219cccdf086a3402040c08119ad0cce0468cec8303003415a403f830200fa0dec139039e061c0de8072807718ec721803a865706ac6bf432980c23652109c04d042503863af87bd0e2a088c72180e0864b00545ff42cd849205e213ac5011c39097e12f827505990bfe6d48cbd04d605e402b839f0c8600645644191809a0642145c05700e109762808c4484b3008c0ab41498a0238a2090cdbd024236d2079c4f104ba13642e6834d01e504ae079843d0449044e00a812a80c7044c0a480ef00c60aba01fc03f04b201ca0a1c03516b902060308cf88083050c040828b00810af60468cf084bb23c412e8566811b023467380351a09029613780a483a70d4c079408d811a33f42158d0503a62f94055839718b50a3e1f8836f0aa102362158cd9011a0c0468641d380be29aa046c05f03a63414535808d1a2a148c2808d1309e23ad2046c0191a2209b42fd808d15ee13c474583f11112116c62d41d381de017c68a826d09f629ac00c808d15ee3a2c1f885011a26345468281d317ca088c35d8e751da50236026808d000e397213bc6b7007709b40cf803b0c7d0236026808c84c30fc4745425d89f613641a685cf01e5091e2038550845b25e41ad4213834a0b520f1c1a3005202b401481e31a6107de10181f70bbd07d6194845900dd078e0308355035b10d403740e5802600b2030cd0506aa01bc0f1816d035a0394004826b00b207d419e806115f60a3c10941ad81ca002419e822d035a388a116cd4f05ee084e03e8d5281cb09ac02c8355013229cc00e8abf01ca1bfc3818e6b0c920bfa0fac017048d078e0d1835500de016404c80291522339412e8c0e80e304241118070816300341094085801a021204cc099016106460d2819c81f303e40a482af0b66044a058c0b100dd026615e832b0132362a08cc8b50405026604c811901620cac116411981320cac19c409981320464008831304d609dc0b2c16502c61d6a08cc32b1b85026604c80350665026604c832b1a5609ac0218b8901f23034130811903c606446e28eb505ee147c6e041e38656010c5c4826b0132098408c81910ac60c8a0c8c311005e078c192409986560d4419581f51b860cac199801106760fdc1088099032223a219dc1ad08f90ce60588ce283eb0ccc19581f5006a34aa199ce0f06570af4219832b1b29010e1a4818911c2010a195c43302d90c9601c883e86473ac4192408b801e022a18bc26d04d62f52189c05b00ae328215ac04d0569044e0fa8112861724240884309875e0f1a15ac1a50c7a088c75942b1856a0ac20b7c16f11610c1e674800915350c0e18180110016297a181ccd1001229fa171c2e31446004451442e38012002c5ae42c7858e00240068a04858f288c0038ace856b002c0078a0a856329fc0038b0485530aa454d800f14390aa6003800b163d09a61348a99001e286a134c00700162c7210cc2191dc9083e36486b704da067410181a1058d04460d381108063158401841cd89420732023c491008d0776191813283ab0e2c13441cb83ba0ac200ec145003904d609a82a8806313cc01840f189de03c2072c85b0de900ee0e38e6b0075024e22c805904d6039439b84730125012673f8230803b141400e806f03960754024820f047b068c6f8420f809237c40b6c0291b990126024816d0012027415a416d8346))) (q (q (ReplayFast.packedGroup 6 0x2e407c8a29167a01ae00a890904ed018e07c8309058e029c569802784da056c0d2831b06760c8410982230d6e1ad4104820d02e207c4738865f0e3e075c0dd829f054a0b0415f806b02ee20944398797019604a434a8555004e026c3b94041804a010c0d18029172500960218025013201040318061155601e6009800900a601e2031c043004a010402980630012004c03cc2f104ed018e01281ad01322aba020c347035a387a012c043005203e4029802504da03e40298079044605c40e3819f0d6e0bc40d18a94804b377456485f300c60094020810f1c7101e61368053040a1b8436481a705e22b041318a9480c70c2419e8041058a08942af8e7901e5010e021806300f2033466b407980c6010c0d18cd280c7010c6bf804300c605a403c8b7f00fe2ddc15680ef16f501fe0b48b7f03d62dec0ff8107170901e6031856302d2010c0d180ef00f2364c6b782ad1b0d01e6191830300f201fc01a8d7080ff0c8c1818111055a039453f407980a636245418d6d00260702031c0431702010c6ca80630086068c1aa8099060607d41aa8099150d018e0218d9500862e040218d8b0086028c03183031ae62a1c6d2801301a9010e021807f19e1010e04a807f00862e5c06780dc8087025403f804300de014c135839f0209010e021806f00a60f3a021c043022601ba021c053008601bc01a805304d605e403c80ea822709ac0298df305362a7a082c16915460a2c6fc40eb951a0a6c6dc4043808637a2070c27d1be5025603f809516be148c0008eb5173e03741808b99167e03ac5a9409580fe33c429180011dc6148c0008eb500a601fc04a80b501c236cc0e88df5002208bc60e40e1806a36da04ac52300023ad403f809501c204141578df31642088c16940e181c2014c01a8db91b7608441178c0a812b01fc02f8094820b074454f827916410386008800d1621034612d8dfa812b2a8c64b80130012047c700407f82560254089807f16c210d45a5407f8256044c014807f02d203440d180e1171903460d182d880ff04ac0d1807e812b04ac068808103460252068c12b0052068c082813502d2370c07080d0826b00a40828053013206b454780251b8904ae01480a3171e028c0148ce70002028c014806300a60b2c54a80251bb1044e0308ba280ff06b403f410b806a36e206ecb97006a2e1a06dc01100122a32051c2e70a4623c4278833d11ea1594020812a80ff2ea45c480db1745010e0128a9c807f010c01f80dd065200d402180a30786042c01f81e300fe35ca085c07f007e010c06e8dc28147028c021803f01ba042c70680611b25042e01f804301ba01fc0518089020b36fc0308d6e814700fc021807f01ba028c068c0351b8206b46b840a3808600fc06e807f01460344070c05b006a0264037843506062ff41858a7e81a300d404c82db151e0a2c03740a3807e01fc02180dd012b00d467181ad19a102460068009142101fe0d1803e80e300440c0406d801a00245074049801a0024509403f807e365401f83331be20524021800104020574068403f809235fc024803f0086000409b403f8092042c0368c7d00ae140460380231b4e04e46c58d9d026a069c0898009150e028c10b8091007e071c0ec819b06de041435b406d808600042918eb50355012601a807f009201c406789bd1b62016c037826b08b2024c0bc86830e0239fc080810300da0714399809507d9033e067806e80f31c0473f8078819f05e43808e7f1bce01e6000806d08b204fa038c04900f20004021820100e101e602480cf00f201bc189826b02f20b340708245031208a203cc049008601e40384049806a01240c883011b6d064602480351b6e012400080430a463ad406781ed03d60bbc182826b001a097a024c043019e012401a80010086148c75a8301030d012600085231d6a00d402481878a02376a024c0010a463ad40f58501009232ea067c035011a33846298bdd00ae09ac0c38ceb08b2024c111886302e2033c0e38640830f0004021852306023ad40f68cf515ea06a4172418180122a420aec0790085055e27b8137840206aa09acd9d161600341bc8157063e21fa089c6430221042e0468cd2820b1c0403640798272073c0c3807881c3002419f40c780220024547407180de0b3413a40498a0238dc17b8e308087012406380e1020a010c0da8099068e01c46b78d8705422a1412b805b1612300c484801512c21adc4a8867f06de31e4132807680e301840148dbe80870c546e58d6f190e015c03880431521041666b802919c9038602480e100ae32aa070c049018e0ccc6ca8cab1be2373461b817900220852063c1a30092038403780c71b2a08841898e2b02f21c04341826b1c1e30dc22e8227121204041b78105157103b61cd824681c3012418083331b2a037e6f88149012e03466558e2305ee389a063c3330093031c02480d1006a079406f809900de0c4c0708bfd1ada0c0c1968a7e81c305e421a8a8f1212303206fc03519c633441408ce881a3012406380ff081600d46ee8d7301c2322a063c1a30091023e3b483368093012401a807f011e031c6de89bd1ad60ae46d8845700b601bc0bc809302761a0c3808e7f02060404732832f0e66025624f82ab08f60f1404a40c7806a01bc0f780351ae600d40bc82cd1cfe0fbc2078c0c811f037c0478049057a) (ReplayFast.packedGroup 6 0x10e02481a3022a149c02181a30a0a00fc700824f034609b4610822b1da61b143b4833708b6325a022c18f069e0112028c5051c0901260d182bc808f05847694043880e01f40998087043e14440238126807f14140d18e04807713fc46f4027828a0182012c3550131007e0c68218800700fc001401389ee004a00dc20b02cd006622b825280270e64202830e800b06c415d80b28007004c04680050022000c00c8d72801b103c3af4003800a00640088dcd002600140018019001a0b34037400d8022370a001c005001a006c00c80110006065c1cf401b8026148c00d85650309006e0098005003200440c34005800a2eb401a8019171e001600280130622006c0f98019003e35cc6ca80530c8e362c11a824a8037001400d801300320c44029832b026200ec6ca401b803600640068013003e00946b78d9300a60702012c053006a35c40d3827f0d6e0e240cd401b8032004c029827f02f2322c2118cb28033017c006c00d003200245434019801a31f40068b810026003400c8d8b027a365200cc019001a004c1ea86b7004a009c098801b1b460c646c980511809009e0d58012804b03bc00c401b834e006a00cc00d170200340138019001a004c0ef871b004a09940868d8704623002012c04302ae362409e8d92803701a46d4401980ae0034009801b0092289c5c18b7d135a2ddc00c80248093003400d80278026365400f8057004e36946b983310049010e00f80570c861adc35081a7029900ee6d280e91ae5009e02b8a8901d229fa00dc00d170200346ca801300360c046ce401b803e015c31f86730c861adc35081a7059e052c0e3817302d6088c00d8c06804b23ac456400d80260094004800d004e0b1c171803b1456010c51980ed145e28b425982490d6d010e1358e6d0d920924516403b84d60b8c163800904c628bc17b84b314661ad416b8054801b0094004800d043a01bc5038263071a295c0738a5d0522021c52d4027804a004c013803b008601c416680c680870124076800900860ea403184fb04d6069c097836f0505010e0048aad080e069c07e8501040e059c559403b84d6002400880030092010c01d8071018e2a5c1a28e6c807709ac27b839b0aa20fc4035820100da2aec5558abf1cda1cd401d406d80da0ea4143864d04222b32036cab501ea2ac2035c06b0a022af2035c5011566038c5654043808608a4031c2cd156d012602482cd0121010e29382f7096608a455d86b70752053a013c04304d60024006801100da01dc03584fb00c6009c50a407780ee05a4549407785ae05a450a406d808609ac00884b30d6a03bc035805589f60154031c4071d15015627d8009001a012450e840708b6140409685611435010e021826b00120044031805500d701c4183805102dd0156004805480c70bdc56240438a4600240068011008609ac004801100aa072c54b8a93059239b422486c90d06035c0b7405584c62b02021c2f7152e02d450c4025800a2d640028013004a010c00c8a2d059a28aa021c313014100960218005002603bc0a98019004a28b40bc8e7f0331010e002801304d6010c02a8019146628b417b817b047628bc0d284490592281202ac04305e6047c020404380ae0d045148a3305ee098c517400580260014021806e800b004c031800500a6007c0778cbd04da14044c681a700a90016031801300a6007c31f80051cd639bc0f48cb880c7010c0094055997604c4659404387aa05e2020cb91006a2eba01dc3a90de9009600f80191469006e00f80d88027006c15e801b19b203e400d8025010201bc139801b004a01bc02b80410102068c21a8a6519c6004c16f803a804b009400d80b90052339a020c0250036010c68580410672317a020c0b9005233a2012c0f9003600945b181a30285009600d802514d6341457b8c5b000e09ac0a88be4804b006c0218d148037009400d8d7e807b076c0e6401b804a2e6c00d806d007900b6779828f06b5006e01e8025008601ac021802500c600b400d8c26805b37b4016817900dd00f60208043004a018c03b803d064e2a7a01ec04100860094031807700aa036c03b8457005e01bc01c803c80ab115c02a8aa30026039432386b70d921db44e9871b0e060934769826d1de60d6c0fb898c80ef37b403c8a9c80d7004402f8dbc80c70094021806b00be01b4031406b80ee01ac0128043012a036c031807f1d7e0b2425480a3006a2a7c009805304da026a051c4a905722a34029801301372634176846880ff018c06d809b006a37bc54f805304da01fa04dc0db057236d4546805300ff069c03f4095871a021a03fc013131901de03b8043004a01ac702809b00fe0254164844905ea320c11d8c92813738141808c99012b0a4464a4077804a010c135806b1c0a025403f8e6d0d921b143418e4301360e4c164844900ed026e03f8211024200d407040959c0a0c040008e8b07e204ec06f407f821637ca035c04100d601b615782230ade071c170406b8082009403682b500f2283a031cdbd006a37da020c02500863812013c38b048d00960128d95004a00d40d18d72804b0094020806300c22e8c01380b900522e2a013c061174603e4516800906122b44053802680c7009402080630132068c171807f062601ac0d68b4080ff06b45154063804a010407c806301720b8c01480b9054e)) (q (ReplayFast.packedGroup 6 0x1941038d1b01fa0fa410187010d8a0d747218769049a1784473801b0079009e2e980330e8e068469b83f102350096010826f1a3500860108d3d1a6e009435b8e9103420c32012c7011cfe02bc46e8d288043016422e8271066e1db43808e7f06b60dd469488dd1a6d000e01b8002801f03ec007401f800a0c046a3401b9a760ea46a34017811a3302009cd51006a34c2007cd3b0a023582004c2b71b2a08dc009800f161600246c580b9004d002600e8da91b2a016c0128457150e005c00481750192081c17e83f11ae6059c0548da48027001c66c400f809a02140af8163034a23fa005c2eb03f200aa003c005000e37340038d950a0a00a46f84007800e00d400f8005005a35cc6ee8c1304560acc7698b8f0d9203fc73f84431915001e007821f1d22007c00381b70016140c00980311b31004e002801f001e087c00585030a0a37347488007036e00c40148df48017003c0038503003e3a440db81a1043e0014018800b1b5e36846b98d8f06ea0084640400b803e3a440db821f006202f4282850303420014009801b005e09b4029811700162b0a017ce350112382a00dc05b0a063a440d0801f000a378413686e10456305a009c0351b8d001e00780070026365410f801f000a02f46e6804300a638aa009c007001e3a440d0821f000a02f428180130036009e01a8d728037115c02d826d00a60674134801b0d6d004e27e801f1b52141402d803500bd001e707800f1d22068410f801f000a02f401a8b131ada3724547804d04da005c003898c801f13cc013803f001e365c28280291be5003e01f8d95001e009c020803f008e013c0328503003e00bc01c8cab040e09b402d83e908ba004c341870100a60dc41b982f902061bd44638119094602fc04f87be809f141402780291925013e28283e908ba1c040298e65065e002c1ba83a7156e070c6f74047807e009c6c385050052378a020c01f1c5600fe01a8027801e01740a28005007e009c0208065040e35cc0238dcc8083009c01f800f000a3734282805b000a007c02e814508ae010410380471ae235d46b581e7032e1db419b4041800a05640d08d7308ae016c13686e1033a08ac35a80411829011e22b805b04da080c16a86c90d8a1c04721876900aa0cbc12685df078a07241c2400f89e6003a020c26d04cd0086138845d1119003e00f8041004214140238dad1b02365c6c68b0d08ae026402d800f035e2a240a38702808f14140108041008e2c246bd8099150a005c0278d86808f007c00283f71b16011c5878b0701320ac4505801702f9011e02d80508043010400f8021006a38b47088b2f001e014a010c0410a0a007c0108e0f008e2c8459880990086014a023c0410a0a0084707801f001e016c023805380b609b40b2826d00b608e40b082e8808f0ddc0078df70132254400b8abe8043007c010805b00a20fdc59a826d08ae3bcc133871b0d6a1b2c023824c80a30fdc00f808b06ae0312010cb2b00a2008400b8c1b01322902028c04d001e0fdc49786470c7e190c1bd837d0e361bbc3aa86731cd60fa4281874b07da22b41468495085201441158ed301a607f2028c96303c1013e0278377138d010600f800503ca0c4c28280411ad635b46b78bfd01320084158829c8083141400f8005032e01446ef8dcf1b8a3054646822b0566024c0204051800a01440298b1480a3007c00281e500c2014c5898ad700a22b92030c06104ce1ad473d8b8e80c32e4c60c80bb191d014e002804d00a636cc04c8a91190e005c0314053809a017c136805308ae099c37f86b500aa09340ce806702c618fa029c01f000a36c404c8a8f03ca014c650405f800a007c6de809915360aa464780170639009e0028ddd003f009c00f8d94804f00d400f80051ae5007e00f8027000a05b2021c00f0016284a013c01f0052007c021802680a308ac049404386aa00141898c8b000211640f383e8804f009c00f403f800a370a013c4f3000a009c37280350159009e00280291b85007e0138169004e141428180051c0604cc0c5818f043e007c27981670b96100415180730c360a5c17581d2807714146f88035005b0014121402789e6009c291827a804f009c07d851f09e63ad2013c005050a14141218e011be237e40a08182800b0014013801d0091009e0138505049d009e0d180fb000a009c27f86e4804f141411e82c300760952009c2270e6a0a62002c0270026068c0024027804e0c040094027805a012401381a304a1009e6ca8027022900b60d182850a0a004c024802d034602c4592402d83460a241cd8285034601441f880b71de601bc03d871503420bea009c013028a010c0304013834614146fc84f10092068c00985050a06056c0168407012e3a2c4b98123024a2a9a016c0490346141401f824f05223802009c1a30092004c282802d1bfe379402f8dee805b00b46bd8df70522064a016c34f00fa00b404e806e80bf016c00c40138346012428185050026017c6be8aa11bfe379404b826d002e016c0684013834e004c043809706de382c6c18deb06c637d2009c01301ee00b66bc8ded052237a2009caa515020a445544005802601a400280830a0a379c6f8805b1afe381422b820f0e0239fc0164069872a0d2c3294063800e0c72030c1a30a0a37e202fc5030a0a37f202ac4571cc9014e13380170095) (ReplayFast.packedGroup 5 0x6001463580270022004c00280030016000400386e51a8e00240068396800f001c0d18003001d00360558a768013002c00381a300060d3c004816901e2003a004c003000a357c00880270012001c4b983f100261aec38d86cb001600343c8801507863582006c007001a012200ac007069e25cc008802700120fc400986bb0e221cac32a8001042215d42e1817e801b0114003400b800e068c0028003001600540068cc1008a29ba006c015000a000c0068a770016001c00280030022011404e8c4e801b000c002800b000e068c00f800d008a005a006c015000600140118d5f003200240088027149a29d4006826f08b6023c38a40158006001400c8011004e0054055800d18d5005600e8027002a000c00280231abe006400381a3001200440008c63003609bc22d8d3904ce17ec010804b1112351c1308af88047001c00e821b005500760058049000d006600180051ac5002e00381a3000a000c0048011004e00640058d411a720a446af809718c608fc08e8d3e8017007400280030016351c01280270046002413683210052015c57040298032000c0138023000a002c6a38007034600a46af8097001d00960038005000600440128026805300241368321000e0014001829104b629d40608afc80170044004801d00ea002a00ec007000a000c00485011ad2007410880971abd00760018019000a35740d3800901fa31c200cc007000a000c1808d47002614046b1800b804e0044207805b000e0014001800908ae09b400c83bd0f8204240558223042229e40058a7a802700140018007034634ea003c0050006004a002c02d000a001c008803500521b2c01d8ce7003a39fc3418009002200d4013802f191637743af845b014a102c07f8b8e805f001c008803500de0b446e1402d800a1b24014c011006a322c004802704561a1a004c00900063482008cd95000600440168d37005200ca008cd950006004401880290a0a00ba008c0051b9a32ac6ca802700220b72019c1a31a5900c6003800519c900be67680071a6d00b628280031aa100ae0ee80c28017068c00085610b96055400585be804f009c2828c21034600ac6098035180600a460e402b8a0a009e0018bf4804b000474583f1081e0fac05580c114ed006e27c8c6300ae09c468d83e913ee1c040128207043e1e6c14c8d5f0d8a1da401385df0bf2006c69a81d51a5234dc1fb849a8037006c113402598c60094013c45b1a6d0096631827100ae13e40ac81a1033a1ad438f8d1b05aa1b8412083e90d06149c0a281010bbe07ec24d8d3680370dbc0128d3909f2016422e835504e2009c694837715f2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27858 : (runProg 6 (evenMask 217) (s27858,get4 s27858 0) p27858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6261 := (m.poolC false [10, 36] [15] 0 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 54] [63] 0 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 58] [15] 0 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h57 h67 h73 h74 h85 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u75 := (R u74 (R u73 (R u65 Z434 65) 73) 74)
  have u77 := (R u74 (R u73 (R u65 Z437 65) 73) 74)
  have u89 := (R u74 (R u73 (R u65 Z440 65) 73) 74)
  have u105 := (R u74 (R u73 (R u65 Z441 65) 73) 74)
  have u10 := (R u74 Z459 74)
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s27858 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5143,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6700 u55 55) u119 119),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2178 74),(R (R Z7345 u75 75) u89 89),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3179,(R (R Z7791 u55 55) u119 119),Z3179,Z3179⟩⟩,⟨⟨Z305,Z5507,Z305,Z305⟩,⟨(R u32 Z1520 32),(R Z6830 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2364 48),(R (R Z7442 u77 77) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3446⟩,⟨⟨(R Z643 u9 9),Z5863,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R (R Z1736 u33 33) u50 50),Z6968,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7545,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3668⟩,⟨⟨Z1021,(R (R (R Z6333 u55 55) u77 77) u119 119),Z1021,Z1021⟩,⟨Z1946,(R (R (R Z7124 u55 55) u89 89) u119 119),Z1946,Z1946⟩,⟨Z2985,(R Z7702 u89 89),Z2985,Z2985⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5197,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1355 u89 89),(R Z6733 u77 77),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2239 u75 75) u105 105),(R (R (R Z7366 u55 55) u75 75) u119 119),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨(R Z3262 u119 119),Z7815,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z379,Z5671,Z379,Z379⟩,⟨(R u32 Z1573 32),Z6851,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2409 48),(R (R (R Z7464 u55 55) u77 77) u119 119),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3495⟩,⟨⟨Z739,Z5974,Z739,Z739⟩,⟨(R Z1787 u33 33),(R Z7002 u105 105),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2713 113),(R (R (R Z7584 u55 55) u89 89) u119 119),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3715⟩,⟨⟨Z1095,Z6432,Z1095,Z1095⟩,⟨Z1972,Z7144,Z1972,Z1972⟩,⟨Z3009,(R Z7725 u89 89),Z3009,Z3009⟩,Z4863⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5264,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1414 32),(R Z6771 u75 75),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2279 112),(R Z7391 u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3324⟩,⟨⟨(R u74 Z504 74),Z5727,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1607 96),(R (R Z6874 u55 55) u119 119),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2462 48),Z7492,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3553⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6046,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u116 Z1850 116),(R Z7060 u75 75),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2774,Z7604,Z2774,Z2774⟩,Z3823⟩,⟨⟨(R Z1145 u85 85),Z6552,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R Z2027 u119 119),(R (R Z7293 u75 75) u77 77),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R Z3051 u115 115),Z7743,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z5028⟩⟩,⟨⟨⟨Z261,Z5368,Z261,Z261⟩,⟨(R u96 Z1456 96),Z6796,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2329,(R Z7413 u77 77),Z2329,Z2329⟩,Z3384⟩,⟨⟨Z590,Z5801,Z590,Z590⟩,⟨(R u96 Z1650 96),(R Z6933 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),Z7522,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3619⟩,⟨⟨(R u51 Z954 51),(R Z6256 u75 75),(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1900,Z7087,Z1900,Z1900⟩,⟨(R u113 Z2921 113),(R (R Z7628 u55 55) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3863⟩,⟨⟨(R u32 Z1210 32),Z6624,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2070 112),(R (R Z7313 u75 75) u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R (R Z3131 u53 53) u57 57),Z7768,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5077⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5147,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1309,Z6717,Z1309,Z1309⟩,⟨(R Z2183 u105 105),(R (R Z7350 u75 75) u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3184,Z7795,Z3184,Z3184⟩⟩,⟨⟨Z320,Z5540,Z320,Z320⟩,⟨(R u32 Z1531 32),(R Z6836 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2378 112),(R Z7448 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3452⟩,⟨⟨Z680,Z5870,Z680,Z680⟩,⟨(R (R Z1760 u66 66) u97 97),(R (R Z6985 u89 89) u105 105),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u116 Z2670 116),(R Z7550 u105 105),(R u116 Z2670 116),(R u116 Z2670 116)⟩,Z3677⟩,⟨⟨(R u116 Z1025 116),(R Z6338 u77 77),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z1955,Z7129,Z1955,Z1955⟩,⟨Z2991,(R Z7707 u89 89),Z2991,Z2991⟩,Z3886⟩⟩,⟨⟨⟨Z141,Z5230,Z141,Z141⟩,⟨Z1372,Z6738,Z1372,Z1372⟩,⟨(R u48 Z2247 48),(R (R Z7370 u75 75) u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7828 u55 55) u105 105) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z403,Z5697,Z403,Z403⟩,⟨(R u32 Z1577 32),Z6855,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2429 112),(R (R Z7469 u77 77) u105 105),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩,⟨⟨Z749,Z5994,Z749,Z749⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7007,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2748,Z7588,Z2748,Z2748⟩,Z3756⟩,⟨⟨(R u21 Z1105 21),Z6441,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1990,Z7149,Z1990,Z1990⟩,⟨Z3026,(R (R (R Z7729 u55 55) u89 89) u119 119),Z3026,Z3026⟩,Z4897⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5272,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u32 Z1424 32),(R Z6777 u75 75),(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2295,(R Z7395 u75 75),Z2295,Z2295⟩,Z3328⟩,⟨⟨Z522,Z5736,Z522,Z522⟩,⟨(R u32 Z1629 32),(R (R Z6880 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2471 48),(R (R Z7497 u55 55) u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3560⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z6084,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u116 Z1854 116),(R Z7067 u75 75),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2778,Z7609,Z2778,Z2778⟩,Z3829⟩,⟨⟨(R u21 Z1149 21),Z6566,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2038 48),(R (R Z7298 u75 75) u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3078 u52 52),Z7747,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5060⟩⟩,⟨⟨⟨Z267,Z5458,Z267,Z267⟩,⟨(R u21 Z1480 21),Z6801,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R (R Z2344 u77 77) u105 105),(R Z7418 u77 77),(R (R Z2344 u77 77) u105 105),(R (R Z2344 u77 77) u105 105)⟩,Z3394⟩,⟨⟨(R Z616 u75 75),Z5812,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1654 96),(R (R Z6939 u77 77) u105 105),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2515 113),Z7530,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3635⟩,⟨⟨Z967,(R (R Z6266 u75 75) u105 105),Z967,Z967⟩,⟨(R (R Z1920 u69 69) u97 97),Z7092,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2946,Z7632,Z2946,Z2946⟩,Z3869⟩,⟨⟨(R u32 Z1218 32),(R Z6644 u105 105),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7318 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3143,Z7773,Z3143,Z3143⟩,Z5100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5167,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1316,Z6723,Z1316,Z1316⟩,⟨Z2205,(R Z7357 u75 75),Z2205,Z2205⟩,⟨Z3208,(R Z7800 u105 105),Z3208,Z3208⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5580,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1535 32),(R Z6841 u105 105),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2388 112),(R Z7453 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3458⟩,⟨⟨(R u74 Z714 74),Z5934,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1765,Z6992,Z1765,Z1765⟩,⟨(R u116 Z2674 116),(R (R Z7561 u55 55) u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3697⟩,⟨⟨(R u116 Z1034 116),Z6372,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1959,Z7134,Z1959,Z1959⟩,⟨Z2996,(R Z7711 u89 89),Z2996,Z2996⟩,Z4767⟩⟩,⟨⟨⟨Z159,Z5247,Z159,Z159⟩,⟨Z1383,(R (R Z6744 u55 55) u119 119),Z1383,Z1383⟩,⟨(R u48 Z2255 48),(R Z7375 u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7844 u55 55) u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u74 (R u73 Z488 73) 74),Z5704,(R u74 (R u73 Z488 73) 74),(R u74 (R u73 Z488 73) 74)⟩,⟨(R u32 Z1581 32),Z6860,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2433 112),(R (R Z7473 u77 77) u105 105),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3519⟩,⟨⟨(R Z775 u75 75),(R (R Z6014 u55 55) u119 119),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1822,(R Z7021 u105 105),Z1822,Z1822⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7593 u55 55) u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3761⟩,⟨⟨Z1133,(R Z6516 u89 89),Z1133,Z1133⟩,⟨Z2007,(R (R Z7163 u55 55) u119 119),Z2007,Z2007⟩,⟨Z3032,Z7733,Z3032,Z3032⟩,Z4910⟩⟩,⟨⟨⟨(R u1 Z205 1),Z5298,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u32 Z1431 32),(R Z6784 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2308,(R (R Z7400 u77 77) u89 89),Z2308,Z2308⟩,Z3337⟩,⟨⟨Z532,Z5746,Z532,Z532⟩,⟨(R u32 Z1642 32),(R Z6894 u105 105),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2475 112),(R Z7512 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3572⟩,⟨⟨Z920,Z6100,Z920,Z920⟩,⟨(R u116 Z1864 116),(R Z7072 u77 77),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2784,(R (R (R Z7614 u55 55) u105 105) u119 119),Z2784,Z2784⟩,Z3842⟩,⟨⟨Z1191,Z6584,Z1191,Z1191⟩,⟨(R u48 Z2047 48),(R (R Z7304 u75 75) u77 77),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3101,(R Z7753 u105 105),Z3101,Z3101⟩,Z5064⟩⟩,⟨⟨⟨Z289,Z5462,Z289,Z289⟩,⟨(R u21 Z1486 21),Z6810,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2349 48),(R Z7422 u77 77),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3424⟩,⟨⟨Z626,Z5816,Z626,Z626⟩,⟨(R u96 Z1658 96),(R Z6945 u77 77),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R (R Z7535 u55 55) u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3644⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6282 u75 75),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1925,Z7104,Z1925,Z1925⟩,⟨Z2965,(R Z7692 u89 89),Z2965,Z2965⟩,Z3873⟩,⟨⟨(R u96 Z1232 96),Z6680,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2136,(R (R Z7325 u75 75) u105 105),Z2136,Z2136⟩,⟨Z3154,(R (R (R Z7778 u55 55) u105 105) u119 119),Z3154,Z3154⟩,Z5127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z5184,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u74 Z1347 74),Z6728,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2232,(R Z7361 u75 75),Z2232,Z2232⟩,⟨(R Z3236 u55 55),Z7810,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z353,Z5624,Z353,Z353⟩,⟨(R u96 Z1558 96),Z6846,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),(R Z7458 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3467⟩,⟨⟨Z735,Z5951,Z735,Z735⟩,⟨(R u51 Z1775 51),(R (R Z6997 u55 55) u119 119),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u116 (R Z2678 u115 115) 116),(R Z7578 u89 89),(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩,Z3704⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6390,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1967,Z7140,Z1967,Z1967⟩,⟨(R u51 Z3004 51),(R (R Z7716 u89 89) u105 105),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4843⟩⟩,⟨⟨⟨Z185,Z5259,Z185,Z185⟩,⟨(R Z1408 u89 89),(R Z6765 u75 75),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2269 112),(R (R Z7380 u75 75) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3319,(R (R Z7850 u55 55) u119 119),Z3319,Z3319⟩⟩,⟨⟨(R u74 (R u73 Z495 73) 74),Z5720,(R u74 (R u73 Z495 73) 74),(R u74 (R u73 Z495 73) 74)⟩,⟨(R u96 Z1603 96),(R (R (R Z6865 u55 55) u105 105) u119 119),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2456 48),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6022,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1845,(R Z7055 u75 75),Z1845,Z1845⟩,⟨Z2768,Z7600,Z2768,Z2768⟩,Z3810⟩,⟨⟨Z1141,(R Z6528 u89 89),Z1141,Z1141⟩,⟨Z2018,(R (R Z7168 u55 55) u119 119),Z2018,Z2018⟩,⟨Z3044,Z7738,Z3044,Z3044⟩,Z4984⟩⟩,⟨⟨⟨(R u1 Z212 1),Z5306,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R u96 Z1445 96),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2313,(R Z7406 u77 77),Z2313,Z2313⟩,Z3351⟩,⟨⟨(R Z538 u9 9),Z5750,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1646 96),(R (R Z6925 u75 75) u105 105),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),(R (R (R Z7518 u55 55) u89 89) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3615⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6168,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1894 u33 33) u53 53),(R (R (R Z7078 u55 55) u77 77) u119 119),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R Z2864 u55 55),Z7624,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z3859⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z6594,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u112 Z2061 112),(R (R Z7309 u75 75) u89 89),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3115,(R (R Z7763 u55 55) u119 119),Z3115,Z3115⟩,Z5069⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5491,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1515 u77 77) u89 89),Z6815,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2360 48),(R (R (R Z7437 u77 77) u89 89) u105 105),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3436⟩,⟨⟨Z633,Z5849,Z633,Z633⟩,⟨Z1730,Z6962,Z1730,Z1730⟩,⟨(R u113 Z2555 113),(R Z7539 u105 105),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3658⟩,⟨⟨(R Z1014 u52 52),(R (R Z6308 u77 77) u89 89),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1934,(R Z7119 u89 89),Z1934,Z1934⟩,⟨Z2978,(R Z7697 u89 89),Z2978,Z2978⟩,Z3877⟩,⟨⟨(R u96 Z1241 96),(R (R Z6692 u55 55) u119 119),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2159 u10 10),(R Z7330 u75 75),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3158,(R (R Z7787 u55 55) u119 119),Z3158,Z3158⟩,Z5138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5144,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6708,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2179,(R (R (R Z7346 u75 75) u89 89) u105 105),Z2179,Z2179⟩,⟨Z3180,(R (R Z7792 u55 55) u119 119),Z3180,Z3180⟩⟩,⟨⟨Z308,Z5508,Z308,Z308⟩,⟨(R u32 Z1521 32),(R Z6831 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2375 112),(R Z7444 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3447⟩,⟨⟨(R Z644 u9 9),Z5864,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1737 u33 33) u50 50),Z6969,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7547 u105 105),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3670⟩,⟨⟨(R u116 Z1022 116),(R (R (R Z6334 u55 55) u77 77) u119 119),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1948,(R Z7125 u89 89),Z1948,Z1948⟩,⟨Z2988,(R Z7703 u89 89),Z2988,Z2988⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5203,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1360,Z6734,Z1360,Z1360⟩,⟨(R Z2240 u75 75),(R Z7367 u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3264,(R (R (R Z7823 u55 55) u105 105) u119 119),Z3264,Z3264⟩⟩,⟨⟨Z380,Z5679,Z380,Z380⟩,⟨(R u32 Z1574 32),(R (R Z6852 u55 55) u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2410 48),(R Z7465 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3496⟩,⟨⟨Z740,Z5976,Z740,Z740⟩,⟨Z1796,Z7004,Z1796,Z1796⟩,⟨(R u113 Z2724 113),(R Z7585 u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3716⟩,⟨⟨(R u21 Z1099 21),(R (R Z6433 u55 55) u119 119),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1974,(R Z7145 u105 105),Z1974,Z1974⟩,⟨(R u51 Z3016 51),(R Z7726 u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩,Z4875⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5265,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1418 32),(R (R Z6772 u75 75) u105 105),(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2280 112),(R (R (R Z7392 u55 55) u75 75) u119 119),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3325⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5730,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨Z1624,Z6876,Z1624,Z1624⟩,⟨(R u48 Z2466 48),Z7493,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3555⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z6052,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1851,(R (R (R Z7064 u55 55) u75 75) u119 119),Z1851,Z1851⟩,⟨Z2775,(R Z7605 u105 105),Z2775,Z2775⟩,Z3826⟩,⟨⟨(R Z1146 u85 85),(R (R Z6554 u55 55) u119 119),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R Z2028 u119 119),(R (R Z7294 u75 75) u77 77),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3052,(R (R Z7744 u55 55) u119 119),Z3052,Z3052⟩,Z5053⟩⟩,⟨⟨⟨Z262,Z5414,Z262,Z262⟩,⟨Z1466,Z6797,Z1466,Z1466⟩,⟨Z2335,(R Z7414 u77 77),Z2335,Z2335⟩,Z3385⟩,⟨⟨(R Z591 u10 10),Z5807,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1651 96),(R (R Z6935 u77 77) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),Z7523,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3620⟩,⟨⟨(R u51 Z955 51),(R Z6261 u75 75),(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1905,(R Z7088 u105 105),Z1905,Z1905⟩,⟨(R u113 Z2924 113),(R (R Z7629 u55 55) u119 119),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3864⟩,⟨⟨(R u32 Z1212 32),(R Z6636 u105 105),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2071 112),(R Z7315 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3132,(R Z7769 u105 105),Z3132,Z3132⟩,Z5083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5152,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1311,(R Z6720 u89 89),Z1311,Z1311⟩,⟨Z2189,(R Z7353 u75 75),Z2189,Z2189⟩,⟨Z3189,Z7796,Z3189,Z3189⟩⟩,⟨⟨Z322,Z5558,Z322,Z322⟩,⟨(R u32 Z1532 32),(R Z6838 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2385 112),(R (R (R Z7449 u55 55) u77 77) u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3454⟩,⟨⟨(R Z694 u10 10),Z5871,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1761 u66 66) u97 97),(R (R (R Z6988 u55 55) u89 89) u119 119),(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u116 Z2671 116),(R Z7551 u105 105),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3679⟩,⟨⟨(R u116 Z1028 116),(R Z6340 u77 77),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1956,(R Z7130 u105 105),Z1956,Z1956⟩,⟨Z2993,(R (R (R Z7708 u55 55) u89 89) u119 119),Z2993,Z2993⟩,Z4751⟩⟩,⟨⟨⟨Z146,Z5236,Z146,Z146⟩,⟨Z1374,Z6740,Z1374,Z1374⟩,⟨(R u48 Z2248 48),(R Z7372 u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7829 u55 55) u105 105) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z404,Z5699,Z404,Z404⟩,⟨(R u32 Z1578 32),(R Z6856 u105 105),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2430 112),(R (R (R (R Z7470 u55 55) u77 77) u105 105) u119 119),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩,⟨⟨(R (R Z772 u75 75) u77 77),Z5996,(R (R Z772 u75 75) u77 77),(R (R Z772 u75 75) u77 77)⟩,⟨Z1818,(R (R Z7012 u55 55) u119 119),Z1818,Z1818⟩,⟨Z2749,Z7589,Z2749,Z2749⟩,Z3758⟩,⟨⟨Z1113,Z6444,Z1113,Z1113⟩,⟨Z1999,(R Z7153 u105 105),Z1999,Z1999⟩,⟨Z3028,(R Z7730 u89 89),Z3028,Z3028⟩,Z4900⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5280,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u32 Z1425 32),(R Z6779 u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2302,(R Z7396 u75 75),Z2302,Z2302⟩,Z3331⟩,⟨⟨Z529,Z5743,Z529,Z529⟩,⟨(R u32 Z1633 32),Z6881,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2472 112),Z7498,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3561⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R (R Z6086 u55 55) u119 119),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R u116 Z1856 116),(R Z7068 u77 77),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2780,Z7610,Z2780,Z2780⟩,Z3830⟩,⟨⟨(R u21 Z1160 21),Z6572,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),(R (R (R Z7300 u75 75) u77 77) u105 105),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u116 Z3080 116),(R Z7749 u105 105),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z5061⟩⟩,⟨⟨⟨Z268,Z5459,Z268,Z268⟩,⟨(R u21 Z1483 21),(R (R Z6802 u55 55) u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R Z2345 u77 77),(R (R (R Z7419 u55 55) u77 77) u119 119),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3395⟩,⟨⟨Z620,Z5813,Z620,Z620⟩,⟨(R u96 Z1655 96),(R Z6941 u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z7531,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,Z3637⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R Z6274 u75 75),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R Z1922 u69 69) u97 97),Z7097,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2958,(R Z7688 u89 89),Z2958,Z2958⟩,Z3870⟩,⟨⟨(R u32 Z1219 32),(R Z6650 u105 105),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7321 u75 75) u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3150,Z7774,Z3150,Z3150⟩,Z5104⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5173,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1325,(R Z6724 u105 105),Z1325,Z1325⟩,⟨Z2209,(R (R (R Z7358 u55 55) u75 75) u119 119),Z2209,Z2209⟩,⟨Z3210,(R Z7802 u105 105),Z3210,Z3210⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5597,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1546 96),Z6843,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2389 112),(R (R Z7454 u77 77) u105 105),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3460⟩,⟨⟨(R u74 Z715 74),(R (R Z5938 u55 55) u119 119),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u51 Z1771 51),Z6993,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u116 (R Z2675 u115 115) 116),(R (R Z7562 u55 55) u119 119),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩,Z3699⟩,⟨⟨(R u116 Z1035 116),Z6384,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1960,Z7136,Z1960,Z1960⟩,⟨Z2997,(R (R Z7713 u89 89) u105 105),Z2997,Z2997⟩,Z4773⟩⟩,⟨⟨⟨Z161,Z5253,Z161,Z161⟩,⟨Z1395,Z6745,Z1395,Z1395⟩,⟨(R u48 Z2259 48),(R Z7376 u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7845 u55 55) u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u74 (R u73 Z489 73) 74),Z5706,(R u74 (R u73 Z489 73) 74),(R u74 (R u73 Z489 73) 74)⟩,⟨(R u32 Z1582 32),Z6861,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2434 112),(R (R (R Z7479 u55 55) u77 77) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3521⟩,⟨⟨Z777,(R (R Z6016 u55 55) u119 119),Z777,Z777⟩,⟨(R Z1839 u52 52),(R (R Z7027 u55 55) u119 119),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7594,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3762⟩,⟨⟨Z1137,(R (R (R Z6518 u55 55) u89 89) u119 119),Z1137,Z1137⟩,⟨Z2010,Z7164,Z2010,Z2010⟩,⟨Z3035,(R Z7734 u105 105),Z3035,Z3035⟩,Z4916⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z5303,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u32 Z1432 32),(R Z6785 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2310,(R Z7402 u77 77),Z2310,Z2310⟩,Z3339⟩,⟨⟨(R Z533 u9 9),Z5747,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1643 96),(R (R Z6897 u55 55) u119 119),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2476 112),(R Z7513 u89 89),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3589⟩,⟨⟨Z927,Z6134,Z927,Z927⟩,⟨Z1866,(R Z7073 u77 77),Z1866,Z1866⟩,⟨Z2785,(R Z7615 u105 105),Z2785,Z2785⟩,Z3848⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z6585 u55 55) u119 119),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u48 Z2048 48),(R (R Z7305 u75 75) u77 77),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3105,(R (R Z7759 u55 55) u119 119),Z3105,Z3105⟩,Z5066⟩⟩,⟨⟨⟨Z293,Z5463,Z293,Z293⟩,⟨Z1489,(R Z6811 u105 105),Z1489,Z1489⟩,⟨(R u48 Z2350 48),(R (R Z7434 u77 77) u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3427⟩,⟨⟨Z627,Z5830,Z627,Z627⟩,⟨Z1712,Z6949,Z1712,Z1712⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7536,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3651⟩,⟨⟨Z989,(R Z6284 u75 75),Z989,Z989⟩,⟨Z1929,Z7105,Z1929,Z1929⟩,⟨(R (R Z2967 u50 50) u57 57),(R (R (R Z7693 u55 55) u89 89) u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3874⟩,⟨⟨(R u96 Z1235 96),Z6684,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2138,(R Z7327 u75 75),Z2138,Z2138⟩,⟨Z3155,(R Z7779 u105 105),Z3155,Z3155⟩,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z5185,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1348,Z6729,Z1348,Z1348⟩,⟨(R Z2236 u105 105),(R Z7362 u75 75),(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3250,(R (R Z7812 u55 55) u119 119),Z3250,Z3250⟩⟩,⟨⟨Z365,Z5649,Z365,Z365⟩,⟨(R u96 Z1559 96),Z6847,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),(R Z7460 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3488⟩,⟨⟨Z736,Z5954,Z736,Z736⟩,⟨(R u51 Z1782 51),Z6998,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u116 (R Z2679 u115 115) 116),(R Z7579 u89 89),(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3706⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),Z6412,(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨Z1969,(R (R Z7141 u55 55) u119 119),Z1969,Z1969⟩,⟨Z3005,(R (R Z7717 u89 89) u105 105),Z3005,Z3005⟩,Z4848⟩⟩,⟨⟨⟨Z186,Z5261,Z186,Z186⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6766 u75 75),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R u112 Z2273 112),(R (R Z7382 u75 75) u105 105),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3321⟩,⟨⟨(R u74 Z497 74),Z5721,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1604 96),(R Z6866 u105 105),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2457 48),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3531⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6026,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1846,(R (R Z7057 u75 75) u89 89),Z1846,Z1846⟩,⟨Z2769,(R (R Z7601 u55 55) u119 119),Z2769,Z2769⟩,Z3813⟩,⟨⟨(R Z1142 u85 85),(R Z6532 u89 89),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2021,(R (R Z7169 u55 55) u119 119),Z2021,Z2021⟩,⟨(R Z3046 u115 115),Z7739,(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4985⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z5309,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨(R u96 Z1446 96),(R Z6790 u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2314,(R (R (R Z7407 u55 55) u77 77) u119 119),Z2314,Z2314⟩,Z3352⟩,⟨⟨Z565,Z5752,Z565,Z565⟩,⟨(R u96 Z1647 96),(R (R (R Z6928 u55 55) u75 75) u119 119),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),(R Z7519 u89 89),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3616⟩,⟨⟨Z936,(R (R Z6234 u75 75) u77 77),Z936,Z936⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z7079 u77 77),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R (R Z2865 u52 52) u55 55),Z7625,(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩,Z3860⟩,⟨⟨(R u32 Z1203 32),(R Z6602 u105 105),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2064 112),(R Z7310 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3121,(R (R Z7764 u55 55) u119 119),Z3121,Z3121⟩,Z5070⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5492,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z1516 u77 77) u85 85),Z6816,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2361 48),(R (R Z7439 u77 77) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3437⟩,⟨⟨Z634,Z5855,Z634,Z634⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6964 u105 105),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2556 113),Z7541,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3661⟩,⟨⟨(R Z1015 u52 52),(R (R Z6322 u77 77) u105 105),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1937,(R Z7120 u89 89),Z1937,Z1937⟩,⟨Z2979,(R (R Z7698 u89 89) u105 105),Z2979,Z2979⟩,Z3878⟩,⟨⟨(R u96 Z1242 96),(R (R Z6694 u55 55) u119 119),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2162 u10 10),(R Z7331 u75 75),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3163,Z7788,Z3163,Z3163⟩,Z5139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5145,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z6713,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u74 Z2180 74),(R (R Z7348 u75 75) u89 89),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3181,(R (R Z7793 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z309,Z5533,Z309,Z309⟩,⟨(R u32 Z1522 32),(R (R Z6832 u89 89) u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2376 112),(R Z7445 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3449⟩,⟨⟨Z671,Z5865,Z671,Z671⟩,⟨Z1749,(R Z6982 u89 89),Z1749,Z1749⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R (R Z7548 u55 55) u105 105) u119 119),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3672⟩,⟨⟨Z1023,(R (R (R Z6335 u55 55) u77 77) u119 119),Z1023,Z1023⟩,⟨Z1950,(R Z7126 u89 89),Z1950,Z1950⟩,⟨Z2989,(R Z7704 u89 89),Z2989,Z2989⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5211,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1363,Z6735,Z1363,Z1363⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z7368 u75 75),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7824 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z392,Z5686,Z392,Z392⟩,⟨(R u32 Z1575 32),Z6853,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),(R Z7466 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3505⟩,⟨⟨Z741,Z5980,Z741,Z741⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7005 u55 55) u119 119),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7586 u89 89),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3733⟩,⟨⟨(R u21 Z1101 21),(R (R Z6435 u55 55) u119 119),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1976,Z7147,Z1976,Z1976⟩,⟨(R u51 Z3017 51),(R (R (R Z7727 u55 55) u89 89) u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4895⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5266,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u32 Z1419 32),(R (R (R Z6775 u55 55) u75 75) u119 119),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2281 112),(R (R (R Z7393 u55 55) u75 75) u119 119),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3326⟩,⟨⟨Z518,Z5731,Z518,Z518⟩,⟨(R u32 Z1627 32),(R (R Z6878 u55 55) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2467 48),(R Z7494 u105 105),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3557⟩,⟨⟨Z883,Z6066,Z883,Z883⟩,⟨(R u116 Z1852 116),(R Z7065 u75 75),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2776,Z7607,Z2776,Z2776⟩,Z3827⟩,⟨⟨Z1147,(R (R Z6556 u55 55) u119 119),Z1147,Z1147⟩,⟨(R u48 Z2032 48),(R (R (R Z7296 u75 75) u77 77) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3075,Z7745,Z3075,Z3075⟩,Z5057⟩⟩,⟨⟨⟨Z263,Z5453,Z263,Z263⟩,⟨(R u21 Z1474 21),Z6798,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R Z2342 u105 105),(R Z7415 u77 77),(R Z2342 u105 105),(R Z2342 u105 105)⟩,Z3392⟩,⟨⟨(R u74 Z605 74),Z5809,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1652 96),(R Z6936 u77 77),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2507 113),(R Z7524 u105 105),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3632⟩,⟨⟨(R u51 Z956 51),(R Z6262 u75 75),(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1911,Z7090,Z1911,Z1911⟩,⟨(R u113 Z2930 113),Z7630,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3866⟩,⟨⟨(R u32 Z1215 32),(R (R (R Z6638 u55 55) u105 105) u119 119),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2076 112),(R (R (R Z7316 u55 55) u75 75) u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3133,Z7771,Z3133,Z3133⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5160,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1312,Z6721,Z1312,Z1312⟩,⟨Z2203,(R Z7354 u75 75),Z2203,Z2203⟩,⟨Z3191,(R Z7798 u105 105),Z3191,Z3191⟩⟩,⟨⟨Z326,Z5578,Z326,Z326⟩,⟨(R u32 Z1533 32),Z6839,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2386 112),(R Z7450 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3455⟩,⟨⟨Z695,Z5872,Z695,Z695⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z6989 u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u116 Z2672 116),(R (R Z7557 u55 55) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3680⟩,⟨⟨(R u116 Z1030 116),(R Z6348 u77 77),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1957,Z7132,Z1957,Z1957⟩,⟨Z2994,(R Z7709 u89 89),Z2994,Z2994⟩,Z4757⟩⟩,⟨⟨⟨Z152,Z5240,Z152,Z152⟩,⟨Z1375,(R Z6741 u105 105),Z1375,Z1375⟩,⟨(R u48 Z2249 48),(R (R (R Z7373 u55 55) u75 75) u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7831 u105 105),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z405,Z5700,Z405,Z405⟩,⟨(R u32 Z1579 32),Z6858,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2431 112),(R (R Z7471 u77 77) u105 105),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3514⟩,⟨⟨(R (R Z773 u75 75) u77 77),(R Z6002 u105 105),(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1819,(R (R (R Z7018 u55 55) u105 105) u119 119),Z1819,Z1819⟩,⟨Z2750,(R Z7590 u105 105),Z2750,Z2750⟩,Z3759⟩,⟨⟨Z1114,(R Z6496 u89 89),Z1114,Z1114⟩,⟨(R Z2001 u55 55),(R (R (R Z7154 u55 55) u105 105) u119 119),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨Z3029,(R Z7731 u89 89),Z3029,Z3029⟩,Z4903⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z5284,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u32 Z1426 32),(R Z6780 u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2305,(R Z7397 u75 75),Z2305,Z2305⟩,Z3333⟩,⟨⟨Z530,Z5744,Z530,Z530⟩,⟨(R u32 Z1636 32),Z6882,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2473 112),Z7499,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3564⟩,⟨⟨(R (R Z907 u17 17) u50 50),(R (R Z6088 u55 55) u119 119),(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R u116 Z1858 116),(R Z7069 u77 77),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2781,Z7611,Z2781,Z2781⟩,Z3831⟩,⟨⟨(R Z1173 u55 55),(R Z6574 u105 105),(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2044 48),(R (R Z7302 u75 75) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u116 Z3086 116),(R (R (R Z7750 u55 55) u105 105) u119 119),(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z5062⟩⟩,⟨⟨⟨Z270,Z5460,Z270,Z270⟩,⟨(R u21 Z1484 21),Z6805,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R (R Z2346 u77 77) u105 105),(R Z7420 u77 77),(R (R Z2346 u77 77) u105 105),(R (R Z2346 u77 77) u105 105)⟩,Z3397⟩,⟨⟨Z621,Z5814,Z621,Z621⟩,⟨(R u96 Z1656 96),(R (R (R Z6942 u55 55) u77 77) u119 119),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),(R Z7532 u105 105),(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3639⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z6278 u55 55) u75 75) u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R Z1923 u69 69) u97 97),Z7102,(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2959,(R Z7689 u89 89),Z2959,Z2959⟩,Z3871⟩,⟨⟨(R u32 Z1221 32),(R (R Z6674 u55 55) u119 119),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7323 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3152,Z7775,Z3152,Z3152⟩,Z5110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5178,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1330 u10 10),Z6726,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2214,(R Z7359 u75 75),Z2214,Z2214⟩,⟨Z3234,(R (R Z7808 u55 55) u119 119),Z3234,Z3234⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5603,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1556 96),(R (R Z6844 u55 55) u119 119),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),(R Z7456 u77 77),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3463⟩,⟨⟨(R Z721 u77 77),Z5942,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1772,(R Z6994 u105 105),Z1772,Z1772⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R Z7563 u55 55) u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3701⟩,⟨⟨Z1036,(R (R Z6386 u55 55) u119 119),Z1036,Z1036⟩,⟨Z1962,Z7137,Z1962,Z1962⟩,⟨Z2998,(R (R (R (R Z7714 u55 55) u89 89) u105 105) u119 119),Z2998,Z2998⟩,Z4779⟩⟩,⟨⟨⟨Z164,Z5257,Z164,Z164⟩,⟨Z1404,Z6747,Z1404,Z1404⟩,⟨(R u48 Z2260 48),(R (R Z7378 u75 75) u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3317,Z7848,Z3317,Z3317⟩⟩,⟨⟨(R u74 (R u73 Z491 73) 74),Z5707,(R u74 (R u73 Z491 73) 74),(R u74 (R u73 Z491 73) 74)⟩,⟨(R u96 Z1599 96),Z6862,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2435 112),(R Z7480 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3522⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6018,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u52 52),(R (R Z7033 u55 55) u119 119),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2763,Z7597,Z2763,Z2763⟩,Z3763⟩,⟨⟨Z1138,(R (R (R Z6520 u55 55) u89 89) u119 119),Z1138,Z1138⟩,⟨Z2014,Z7165,Z2014,Z2014⟩,⟨Z3037,Z7736,Z3037,Z3037⟩,Z4926⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5304,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u96 Z1440 96),(R (R Z6786 u77 77) u105 105),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2311,(R Z7403 u77 77),Z2311,Z2311⟩,Z3341⟩,⟨⟨(R Z534 u9 9),Z5748,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1644 96),(R (R Z6917 u75 75) u77 77),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),(R Z7514 u89 89),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3613⟩,⟨⟨(R (R Z932 u66 66) u81 81),(R (R Z6154 u55 55) u119 119),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1871,(R (R Z7075 u77 77) u105 105),Z1871,Z1871⟩,⟨Z2786,(R Z7616 u105 105),Z2786,Z2786⟩,Z3849⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R (R Z6588 u55 55) u119 119),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u48 Z2050 48),(R (R Z7306 u75 75) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3108,Z7760,Z3108,Z3108⟩,Z5067⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5476,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z6813,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2351 48),(R (R Z7435 u77 77) u89 89),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3433⟩,⟨⟨Z628,Z5831,Z628,Z628⟩,⟨Z1723,Z6950,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z7537,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3653⟩,⟨⟨Z992,(R Z6288 u75 75),Z992,Z992⟩,⟨Z1930,Z7106,Z1930,Z1930⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7694 u89 89),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3875⟩,⟨⟨(R u96 Z1236 96),Z6686,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2141,(R (R (R Z7328 u55 55) u75 75) u119 119),Z2141,Z2141⟩,⟨Z3156,(R Z7780 u105 105),Z3156,Z3156⟩,Z5133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z5186,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u74 Z1352 74),Z6730,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R (R Z2237 u75 75) u105 105),(R (R Z7363 u75 75) u105 105),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3260,(R (R Z7813 u55 55) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z377,Z5658,Z377,Z377⟩,⟨(R u96 Z1560 96),Z6848,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2407 48),(R (R Z7461 u77 77) u105 105),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3491⟩,⟨⟨Z737,Z5956,Z737,Z737⟩,⟨(R u51 Z1784 51),Z6999,(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨(R u116 Z2680 116),(R Z7580 u89 89),(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3708⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),Z6416,(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1970,Z7142,Z1970,Z1970⟩,⟨(R u51 Z3007 51),(R (R (R Z7723 u55 55) u89 89) u119 119),(R u51 Z3007 51),(R u51 Z3007 51)⟩,Z4854⟩⟩,⟨⟨⟨Z187,Z5262,Z187,Z187⟩,⟨(R (R Z1410 u75 75) u89 89),(R (R Z6768 u75 75) u89 89),(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R u112 Z2274 112),(R (R (R Z7388 u55 55) u75 75) u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3322⟩,⟨⟨(R u74 Z498 74),Z5723,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1605 96),(R Z6867 u105 105),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2458 48),(R (R (R Z7485 u55 55) u77 77) u119 119),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3533⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6030,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u116 Z1847 116),(R Z7058 u75 75),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2770,Z7602,Z2770,Z2770⟩,Z3816⟩,⟨⟨(R Z1143 u85 85),Z6535,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z2024 u119 119),Z7171,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z3047 u115 115),Z7740,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z5001⟩⟩,⟨⟨⟨Z247,Z5312,Z247,Z247⟩,⟨(R u96 Z1450 96),(R Z6792 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2315,(R Z7408 u77 77),Z2315,Z2315⟩,Z3375⟩,⟨⟨(R Z586 u10 10),Z5785,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1648 96),(R Z6929 u75 75),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),(R Z7520 u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3617⟩,⟨⟨(R u51 Z943 51),(R Z6240 u75 75),(R u51 Z943 51),(R u51 Z943 51)⟩,⟨(R (R Z1897 u33 33) u53 53),Z7085,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R Z2866 u52 52),Z7626,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3861⟩,⟨⟨(R u32 Z1206 32),(R Z6604 u105 105),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2065 112),(R Z7311 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7765 u55 55) u119 119),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z5071⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5501,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z6817,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2362 48),(R (R (R (R Z7440 u55 55) u77 77) u89 89) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3439⟩,⟨⟨Z638,Z5859,Z638,Z638⟩,⟨(R Z1734 u33 33),Z6966,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u113 Z2557 113),(R (R Z7542 u55 55) u119 119),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3665⟩,⟨⟨Z1018,(R Z6330 u77 77),Z1018,Z1018⟩,⟨Z1942,(R (R Z7121 u89 89) u105 105),Z1942,Z1942⟩,⟨Z2983,(R Z7700 u89 89),Z2983,Z2983⟩,Z3879⟩,⟨⟨(R u96 Z1245 96),(R (R Z6696 u55 55) u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2176,(R (R Z7343 u75 75) u89 89),Z2176,Z2176⟩,⟨Z3175,Z7789,Z3175,Z3175⟩,Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z36 1),Z5146,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1307,(R Z6716 u77 77),Z1307,Z1307⟩,⟨(R u74 Z2182 74),(R (R (R (R Z7349 u55 55) u75 75) u89 89) u119 119),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3182,Z7794,Z3182,Z3182⟩⟩,⟨⟨Z310,Z5537,Z310,Z310⟩,⟨(R u32 Z1523 32),(R (R (R Z6835 u55 55) u89 89) u119 119),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2377 112),(R (R Z7446 u77 77) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3451⟩,⟨⟨Z679,Z5867,Z679,Z679⟩,⟨(R Z1759 u97 97),(R Z6983 u89 89),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u116 Z2669 116),(R Z7549 u105 105),(R u116 Z2669 116),(R u116 Z2669 116)⟩,Z3675⟩,⟨⟨(R u116 Z1024 116),(R (R (R Z6336 u55 55) u77 77) u119 119),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1954,Z7128,Z1954,Z1954⟩,⟨Z2990,(R (R Z7705 u89 89) u105 105),Z2990,Z2990⟩,Z3885⟩⟩,⟨⟨⟨Z113,Z5217,Z113,Z113⟩,⟨Z1371,(R Z6737 u89 89),Z1371,Z1371⟩,⟨(R u48 Z2243 48),(R Z7369 u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7827 u55 55) u105 105) u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z401,Z5692,Z401,Z401⟩,⟨(R u32 Z1576 32),Z6854,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),(R Z7467 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3509⟩,⟨⟨Z743,(R Z5986 u89 89),Z743,Z743⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z7006,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2734,(R Z7587 u89 89),Z2734,Z2734⟩,Z3735⟩,⟨⟨(R u21 Z1102 21),(R (R Z6436 u55 55) u119 119),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1977,(R (R Z7148 u55 55) u119 119),Z1977,Z1977⟩,⟨(R u51 Z3019 51),(R (R (R Z7728 u55 55) u89 89) u119 119),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4896⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5267,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1420 32),(R Z6776 u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z7394 u55 55) u75 75) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3327⟩,⟨⟨Z519,Z5733,Z519,Z519⟩,⟨(R u32 Z1628 32),(R (R Z6879 u55 55) u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2468 48),Z7496,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3559⟩,⟨⟨(R Z904 u17 17),Z6068,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1853,(R Z7066 u75 75),Z1853,Z1853⟩,⟨Z2777,(R (R Z7608 u55 55) u119 119),Z2777,Z2777⟩,Z3828⟩,⟨⟨Z1148,Z6564,Z1148,Z1148⟩,⟨(R u48 Z2035 48),(R (R Z7297 u75 75) u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3077 u52 52),Z7746,(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5058⟩⟩,⟨⟨⟨Z266,Z5455,Z266,Z266⟩,⟨Z1476,(R Z6799 u105 105),Z1476,Z1476⟩,⟨(R (R Z2343 u77 77) u105 105),(R (R Z7416 u77 77) u105 105),(R (R Z2343 u77 77) u105 105),(R (R Z2343 u77 77) u105 105)⟩,Z3393⟩,⟨⟨(R u74 Z606 74),Z5810,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u96 Z1653 96),(R Z6937 u77 77),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2508 113),(R (R Z7527 u55 55) u119 119),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3633⟩,⟨⟨(R Z957 u17 17),(R Z6264 u75 75),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R (R Z1919 u69 69) u97 97),(R (R Z7091 u55 55) u119 119),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R (R Z2942 u89 89) u105 105),Z7631,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,Z3868⟩,⟨⟨(R u32 Z1216 32),(R (R (R Z6640 u55 55) u105 105) u119 119),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2084,(R Z7317 u75 75),Z2084,Z2084⟩,⟨Z3137,(R (R Z7772 u55 55) u119 119),Z3137,Z3137⟩,Z5097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5164,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1314,Z6722,Z1314,Z1314⟩,⟨Z2204,(R (R Z7355 u75 75) u105 105),Z2204,Z2204⟩,⟨Z3207,(R (R (R Z7799 u55 55) u105 105) u119 119),Z3207,Z3207⟩⟩,⟨⟨Z336,Z5579,Z336,Z336⟩,⟨(R u32 Z1534 32),Z6840,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2387 112),(R Z7452 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3456⟩,⟨⟨(R Z697 u10 10),Z5879,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6991 u89 89),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u116 Z2673 116),Z7558,(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3684⟩,⟨⟨(R u116 Z1031 116),(R Z6360 u89 89),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1958,(R (R Z7133 u55 55) u119 119),Z1958,Z1958⟩,⟨Z2995,(R Z7710 u89 89),Z2995,Z2995⟩,Z4763⟩⟩,⟨⟨⟨Z158,Z5242,Z158,Z158⟩,⟨Z1376,Z6743,Z1376,Z1376⟩,⟨(R u48 Z2254 48),(R Z7374 u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7843 u55 55) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u74 (R u73 Z486 73) 74),Z5701,(R u74 (R u73 Z486 73) 74),(R u74 (R u73 Z486 73) 74)⟩,⟨(R u32 Z1580 32),(R (R Z6859 u55 55) u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2432 112),(R (R Z7472 u77 77) u105 105),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3517⟩,⟨⟨(R Z774 u77 77),Z6012,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1820,(R Z7019 u105 105),Z1820,Z1820⟩,⟨Z2754,Z7592,Z2754,Z2754⟩,Z3760⟩,⟨⟨Z1121,(R Z6504 u89 89),Z1121,Z1121⟩,⟨Z2004,(R Z7155 u105 105),Z2004,Z2004⟩,⟨Z3031,(R Z7732 u89 89),Z3031,Z3031⟩,Z4904⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5293,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u32 Z1430 32),(R Z6783 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2306,(R Z7398 u77 77),Z2306,Z2306⟩,Z3335⟩,⟨⟨Z531,Z5745,Z531,Z531⟩,⟨(R u32 Z1638 32),Z6887,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2474 112),Z7500,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3566⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6092,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R u116 Z1860 116),(R (R Z7071 u77 77) u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2782,(R Z7613 u105 105),Z2782,Z2782⟩,Z3832⟩,⟨⟨Z1180,Z6582,Z1180,Z1180⟩,⟨(R u48 Z2045 48),(R (R (R (R Z7303 u55 55) u75 75) u77 77) u119 119),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u116 Z3092 116),(R Z7751 u105 105),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z5063⟩⟩,⟨⟨⟨Z287,Z5461,Z287,Z287⟩,⟨Z1485,Z6809,Z1485,Z1485⟩,⟨(R (R Z2347 u77 77) u105 105),(R Z7421 u77 77),(R (R Z2347 u77 77) u105 105),(R (R Z2347 u77 77) u105 105)⟩,Z3399⟩,⟨⟨Z622,Z5815,Z622,Z622⟩,⟨(R u96 Z1657 96),(R Z6943 u77 77),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7534,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3641⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z6280 u55 55) u75 75) u119 119),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1924,(R (R Z7103 u55 55) u119 119),Z1924,Z1924⟩,⟨Z2962,(R (R Z7690 u89 89) u105 105),Z2962,Z2962⟩,Z3872⟩,⟨⟨(R u96 Z1229 96),(R (R Z6676 u55 55) u119 119),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z7324 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3153,(R Z7777 u105 105),Z3153,Z3153⟩,Z5122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z5183,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1333 u10 10),(R (R Z6727 u55 55) u119 119),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2223,(R Z7360 u75 75),Z2223,Z2223⟩,⟨(R Z3235 u55 55),Z7809,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5606,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1557 96),Z6845,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R (R (R Z7457 u55 55) u77 77) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3465⟩,⟨⟨Z724,Z5943,Z724,Z724⟩,⟨(R u51 Z1773 51),Z6996,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7564,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩,Z3703⟩,⟨⟨(R u21 Z1050 21),(R (R Z6388 u55 55) u119 119),(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1966,(R Z7138 u105 105),Z1966,Z1966⟩,⟨Z2999,(R (R Z7715 u89 89) u105 105),Z2999,Z2999⟩,Z4802⟩⟩,⟨⟨⟨Z165,Z5258,Z165,Z165⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z6764 u75 75) u77 77),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R u48 Z2261 48),(R (R (R (R Z7379 u55 55) u75 75) u105 105) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3318,(R (R Z7849 u55 55) u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u74 (R u73 Z492 73) 74),Z5712,(R u74 (R u73 Z492 73) 74),(R u74 (R u73 Z492 73) 74)⟩,⟨(R u96 Z1600 96),(R Z6864 u105 105),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2436 112),(R Z7482 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3524⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6020,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R Z1844 u52 52),(R (R Z7053 u75 75) u77 77),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2764,(R Z7598 u105 105),Z2764,Z2764⟩,Z3764⟩,⟨⟨Z1140,(R Z6524 u89 89),Z1140,Z1140⟩,⟨Z2016,(R (R Z7167 u55 55) u119 119),Z2016,Z2016⟩,⟨Z3041,(R (R Z7737 u55 55) u119 119),Z3041,Z3041⟩,Z4932⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z5305,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1444 96),(R Z6788 u77 77),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2312,(R (R Z7404 u77 77) u105 105),Z2312,Z2312⟩,Z3343⟩,⟨⟨(R Z536 u9 9),Z5749,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1645 96),(R Z6922 u75 75),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),(R (R Z7515 u89 89) u105 105),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3614⟩,⟨⟨(R (R Z933 u66 66) u81 81),(R (R Z6156 u55 55) u119 119),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z7077 u77 77),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2840,(R (R Z7623 u55 55) u119 119),Z2840,Z2840⟩,Z3854⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6590,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u112 Z2058 112),(R Z7307 u75 75),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3109,Z7761,Z3109,Z3109⟩,Z5068⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5480,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z6814 u55 55) u119 119),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2352 48),(R (R Z7436 u77 77) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩,⟨⟨Z632,Z5834,Z632,Z632⟩,⟨Z1725,(R (R Z6955 u55 55) u119 119),Z1725,Z1725⟩,⟨(R u113 Z2554 113),Z7538,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3656⟩,⟨⟨Z1001,(R Z6290 u75 75),Z1001,Z1001⟩,⟨Z1931,(R Z7118 u89 89),Z1931,Z1931⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7696 u89 89),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3876⟩,⟨⟨(R u96 Z1238 96),Z6688,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2144,(R Z7329 u75 75),Z2144,Z2144⟩,⟨Z3157,(R Z7781 u105 105),Z3157,Z3157⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z5189,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u74 Z1353 74),(R Z6732 u75 75),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z7365 u75 75),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨(R Z3261 u119 119),(R (R Z7814 u55 55) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z378,Z5662,Z378,Z378⟩,⟨Z1572,(R Z6849 u105 105),Z1572,Z1572⟩,⟨(R u48 Z2408 48),(R Z7463 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3493⟩,⟨⟨Z738,(R Z5966 u75 75),Z738,Z738⟩,⟨(R u51 Z1785 51),Z7000,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u113 Z2712 113),(R (R Z7581 u89 89) u105 105),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3710⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),Z6420,(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨Z1971,Z7143,Z1971,Z1971⟩,⟨(R u51 Z3008 51),(R Z7724 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4857⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5263,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1412 u75 75) u89 89),(R Z6769 u75 75),(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨(R u112 Z2275 112),(R Z7389 u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3323⟩,⟨⟨(R u74 Z501 74),Z5724,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1606 96),(R Z6868 u105 105),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2461 48),(R Z7487 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3543⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6042 u77 77),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1848,(R Z7059 u75 75),Z1848,Z1848⟩,⟨Z2771,Z7603,Z2771,Z2771⟩,Z3817⟩,⟨⟨(R Z1144 u85 85),(R Z6542 u105 105),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2025,Z7172,Z2025,Z2025⟩,⟨(R Z3049 u115 115),(R Z7741 u105 105),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z5007⟩⟩,⟨⟨⟨Z258,Z5362,Z258,Z258⟩,⟨(R u96 Z1452 96),(R Z6795 u89 89),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2319,(R Z7410 u77 77),Z2319,Z2319⟩,Z3378⟩,⟨⟨(R Z588 u10 10),Z5795,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1649 96),(R Z6930 u75 75),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),(R Z7521 u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3618⟩,⟨⟨(R u51 Z946 51),(R (R Z6252 u75 75) u89 89),(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1899,Z7086,Z1899,Z1899⟩,⟨(R Z2890 u119 119),(R (R Z7627 u55 55) u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3862⟩,⟨⟨(R u32 Z1209 32),(R (R Z6616 u55 55) u119 119),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2067 112),(R Z7312 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7767,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5072⟩⟩,⟨⟨⟨Z300,Z5505,Z300,Z300⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z6829 u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2363 48),(R (R Z7441 u77 77) u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3445⟩,⟨⟨(R Z639 u9 9),Z5862,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6967 u55 55) u119 119),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u113 Z2558 113),Z7543,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3666⟩,⟨⟨(R u116 Z1019 116),(R Z6332 u77 77),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1943,(R Z7123 u89 89),Z1943,Z1943⟩,⟨Z2984,(R (R (R Z7701 u55 55) u89 89) u119 119),Z2984,Z2984⟩,Z3880⟩,⟨⟨Z1255,(R (R Z6698 u55 55) u119 119),Z1255,Z1255⟩,⟨(R u74 Z2177 74),(R (R Z7344 u75 75) u89 89),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3176,Z7790,Z3176,Z3176⟩,Z5142⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27858 ok27858)
