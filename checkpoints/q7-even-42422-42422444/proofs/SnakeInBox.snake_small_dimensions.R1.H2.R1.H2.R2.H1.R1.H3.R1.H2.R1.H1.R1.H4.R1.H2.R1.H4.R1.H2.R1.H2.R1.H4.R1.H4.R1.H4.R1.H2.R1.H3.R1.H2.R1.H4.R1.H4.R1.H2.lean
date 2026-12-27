import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private def s37564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 8781596026274342125606) (lf 57349)) (node (lf 89464347826477860678582280) (lf 5829855753602429288464) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1468220762757857351) (lf 9298122885732774887482) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 7453115184498247565320) (lf 1777873) (lf 1777873))) (node (node (lf 1155211) (lf 3260783) (lf 1071965570348154950) (lf 1155211)) (node (lf 855780697969082534) (lf 7526974227183351070744) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 1679501) (lf 9372081028500401651824) (lf 1679501) (lf 1679501)) (node (lf 131407143362735) (lf 1107960283043528712) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 46732801187861) (lf 810737553325326360) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 8043564129339985739806) (lf 31339772796967) (lf 31339772796967)) (node (lf 1745107) (lf 1157555956050935828) (lf 1745107) (lf 1745107)) (node (lf 113643749955258445145505848) (lf 1071933684510949388) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 103914386137229) (lf 1144008874291871788) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094009373) (lf 9297978763947629002798) (lf 4094009373) (lf 4094009373)) (node (lf 138003676356819) (lf 1071950177184858145) (lf 138003676356819) (lf 138003676356819)) (node (lf 3293443) (lf 8781397866791225835556) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 7453376411968333201450) (lf 2483200005)) (node (lf 32438747504683) (lf 6346391609265000529936) (lf 32438747504683) (lf 32438747504683)) (node (lf 57729796874311) (lf 9150548940839411433544) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911015) (lf 9224038644374604775432) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 9224444009022999085138) (lf 81000834017446539126980612)) (node (lf 11879702701) (lf 9371702677753190219800) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728646) (lf 909815644542287880) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 2023667) (lf 6125057699778824273932) (lf 2023667) (lf 2023667))) (node (node (lf 12282175623) (lf 783715955829489692) (lf 12282175623) (lf 12282175623)) (node (lf 16577454263) (lf 9150368779262130241576) (lf 16577454263) (lf 16577454263)) (node (lf 119311441748167) (lf 945846087204503585) (lf 119311441748167) (lf 119311441748167)) (node (lf 139105067229371) (lf 7305658332095684329492) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 1319057) (lf 1080962877555081268) (lf 1319057) (lf 1319057)) (node (lf 8523341883) (lf 9371873826633658515502) (lf 8523341883) (lf 8523341883)) (node (lf 8389369885) (lf 141299190399026) (lf 8389369885) (lf 8389369885)) (node (lf 3244301) (lf 9076599815166644076580) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541129293829) (lf 3260747) (lf 9076870034442821681194) (lf 22541129293829)) (node (lf 33538124898341) (lf 7379472327789397770256) (lf 33538124898341) (lf 33538124898341)) (node (lf 50033081278475) (lf 9372081008709192351820) (lf 50033081278475) (lf 50033081278475)) (node (lf 2056427) (lf 747672311913824264) (lf 2056427) (lf 2056427))) (node (node (lf 918828892453732493) (lf 3539325) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1378133375436873746) (lf 7379409283991684235292) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 14027448525) (lf 747686058225090572) (lf 14027448525) (lf 14027448525)) (node (lf 138555110080724) (lf 8781397853597086302220) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 84628054252200188107194376) (lf 900809546275553310) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16711622839) (lf 8043681228427855724584) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 1157533967026012198) (lf 5973401685) (lf 5973401685)) (node (lf 16980598973) (lf 7453286327881157722132) (lf 16980598973) (lf 16980598973))) (node (node (lf 99517413531813) (lf 1144016570873266234) (lf 99517413531813) (lf 99517413531813)) (node (lf 516153) (lf 8043618185729653817398) (lf 516153) (lf 516153)) (node (lf 8523604047) (lf 1157540566511796298) (lf 8523604047) (lf 8523604047)) (node (lf 3326229) (lf 9224317882944665042980) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92919001391241) (lf 3408215) (lf 9076743938051301589042) (lf 92919001391241)) (node (lf 1433647) (lf 7896125277042280857616) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 9372081013107238862932) (lf 44535388921869) (lf 44535388921869)) (node (lf 131957100478636) (lf 8781451894593591590920) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 5435957257) (lf 837759150552727568) (lf 5435957257) (lf 5435957257)) (node (lf 101716973740197) (lf 9371846795140289593372) (lf 101716973740197) (lf 101716973740197)) (node (lf 1522266157846519826) (lf 1107974028415385612) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 140204310421687) (lf 9076599801972504543244) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14698143883) (lf 927833893154439208) (lf 14698143883) (lf 14698143883)) (node (lf 138001394393267) (lf 9298140890235679752232) (lf 138001394393267) (lf 138001394393267)) (node (lf 14564368537) (lf 801734202965245994) (lf 14564368537) (lf 14564368537)) (node (lf 9445881518900173848766) (lf 9224281845351552991252) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127004935774343) (lf 1135020366734786638) (lf 127004935774343) (lf 127004935774343)) (node (lf 2105533) (lf 9372026953419035902006) (lf 2105533) (lf 2105533)) (node (lf 778321) (lf 130849266532385) (lf 778321) (lf 778321)) (node (lf 3162407) (lf 7748434242956652068902) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 155655) (lf 3309875) (lf 1107976775717945382) (lf 155655)) (node (lf 92919941079177) (lf 6862873421732043227152) (lf 92919941079177) (lf 92919941079177)) (node (lf 1468220762757849094) (lf 9371927876426256826426) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1712289) (lf 9076428662987640897544) (lf 1712289) (lf 1712289))) (node (node (lf 1663115) (lf 3375473) (lf 9224444002425929318470) (lf 1663115)) (node (lf 1071961176731410598) (lf 9297861658262689251352) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 61028197556295) (lf 725156514947497992) (lf 61028197556295) (lf 61028197556295)) (node (lf 8855513644349823500462) (lf 9224479997138087886856) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 83418980840614172431630340) (lf 918823944382414872) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65425170161703) (lf 8043708244528061857822) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564368533) (lf 747687708901818404) (lf 14564368533) (lf 14564368533)) (node (lf 16711884985) (lf 6125057704176870785044) (lf 16711884985) (lf 16711884985))) (node (node (lf 1564831) (lf 900815593925050414) (lf 1564831) (lf 1564831)) (node (lf 12685107373) (lf 9371783754641110941742) (lf 12685107373) (lf 12685107373)) (node (lf 16846151899) (lf 1107978977626996778) (lf 16846151899) (lf 16846151899)) (node (lf 3416479) (lf 7305676355290286866468) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 9076689890457726533674) (lf 4764803079)) (node (lf 1342104577746755594) (lf 6862900443329807499280) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 99135754527527676485877768) (lf 9150566955237920948296) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1108016365720617126) (lf 7305649318299359805448) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 112709673787531) (lf 3187075) (lf 1126035154961088616) (lf 112709673787531)) (node (lf 11879686313) (lf 9371846792941266337816) (lf 11879686313) (lf 11879686313)) (node (lf 1071978770998051014) (lf 945830697196208136) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846348531) (lf 7453223273088327909388) (lf 16846348531) (lf 16846348531))) (node (node (lf 14429708423) (lf 918823944650850332) (lf 14429708423) (lf 14429708423)) (node (lf 3825655861) (lf 8855256902879259574312) (lf 3825655861) (lf 3825655861)) (node (lf 16577667287) (lf 90170758856740) (lf 16577667287) (lf 16577667287)) (node (lf 138005018534075) (lf 8781397857995132813332) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1466531) (lf 918834390481076278) (lf 1466531) (lf 1466531)) (node (lf 4228243487) (lf 8855419035764380090414) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 909835981346619425) (lf 14832804045) (lf 14832804045)) (node (lf 3244303) (lf 891802893152731172) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926016521) (lf 3490125) (lf 7748524321546269409330) (lf 40134926016521)) (node (lf 95119232770189) (lf 7379481334988652527632) (lf 95119232770189) (lf 95119232770189)) (node (lf 1486237360156401674) (lf 9298122896727891165262) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 16040943819) (lf 6567806576947399835656) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301985287) (lf 3441023) (lf 5301985287) (lf 5301985287)) (node (lf 837769598330101922) (lf 8855148809891132719132) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 14027432137) (lf 801729253753634828) (lf 14027432137) (lf 14027432137)) (node (lf 138555109834932) (lf 7305676342096147333132) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 12416393353) (lf 963859941058854942) (lf 12416393353) (lf 12416393353)) (node (lf 12416524441) (lf 9371864816135868874792) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 1157540564095877158) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634616894) (lf 9076599806370551054356) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 98967590576290) (lf 981894680869027912) (lf 98967590576290) (lf 98967590576290)) (node (lf 466993) (lf 9150485880549023481910) (lf 466993) (lf 466993)) (node (lf 14967070927) (lf 1157555959674814538) (lf 14967070927) (lf 14967070927)) (node (lf 3490073) (lf 9076870031144286797860) (lf 3490073) (lf 3490073)))) (node (node (node (lf 756688309946753158) (lf 3440987) (lf 1125997771565629490) (lf 756688309946753158)) (node (lf 3154468903) (lf 9150512881256066826256) (lf 3154468903) (lf 3154468903)) (node (lf 114912724082829) (lf 9150666042126304673878) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826572574799) (lf 891787499989942280) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 792721505079361672) (lf 954852740864573456) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 99517816152213) (lf 9372026939125384740892) (lf 99517816152213) (lf 99517816152213)) (node (lf 119861130461395) (lf 765693303332282388) (lf 119861130461395) (lf 119861130461395)) (node (lf 135805189939383) (lf 891789699013197836) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 119857371906186) (lf 1080956280485314600) (lf 119857371906186) (lf 119857371906186)) (node (lf 12819325099) (lf 9372026945722454507560) (lf 12819325099) (lf 12819325099)) (node (lf 9150562459341049888920) (lf 891806193365336106) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1056889) (lf 9224317874148572020756) (lf 1056889) (lf 1056889))) (node (node (lf 8486285992611741450374) (lf 1080981569252753494) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1450145) (lf 8043681238323460374586) (lf 1450145) (lf 1450145)) (node (lf 729169) (lf 135248588226664) (lf 729169) (lf 729169)) (node (lf 3309863) (lf 9224173768856100552742) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 9224480013630762303526) (lf 1335431)) (node (lf 101716168319113) (lf 6198808649475800924176) (lf 101716168319113) (lf 101716168319113)) (node (lf 118210990497927) (lf 9298276008120105762874) (lf 118210990497927) (lf 118210990497927)) (node (lf 1892515) (lf 6272559592575707807752) (lf 1892515) (lf 1892515))) (node (node (lf 42332338626565) (lf 3482023) (lf 9224317903835385970762) (lf 42332338626565)) (node (lf 3288719401) (lf 6420178589958019465240) (lf 3288719401) (lf 3288719401)) (node (lf 7449731143) (lf 747672307484598280) (lf 7449731143) (lf 7449731143)) (node (lf 1974385) (lf 6567707499954620760076) (lf 1974385) (lf 1974385))) (node (node (lf 117110136348821) (lf 981874339165716504) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669479) (lf 9372026940224896368670) (lf 135802102669479) (lf 135802102669479)) (node (lf 1745045) (lf 801730896981164065) (lf 1745045) (lf 1745045)) (node (lf 69827377979451) (lf 7453223277486374420500) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1318945) (lf 1116988376039227438) (lf 1318945) (lf 1318945)) (node (lf 12685058205) (lf 9371846805035894243374) (lf 12685058205) (lf 12685058205)) (node (lf 9224371956933029675210) (lf 1157562554597195818) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3547567) (lf 8781415881189735350308) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122439) (lf 3375433) (lf 8781559999676346351658) (lf 1122439)) (node (lf 102815948431499) (lf 7895918111459421437968) (lf 102815948431499) (lf 102815948431499)) (node (lf 13490512009) (lf 9372026963314640552008) (lf 13490512009) (lf 13490512009)) (node (lf 8121032777) (lf 8781388844198808289288) (lf 8121032777) (lf 8121032777))) (node (node (lf 95118293082253) (lf 3309947) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686377) (lf 9372026936926361485336) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 1157555955245629448) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 9076536751577721241612) (lf 16846315699) (lf 16846315699))) (node (node (lf 117658348617862) (lf 1116982328255512604) (lf 117658348617862) (lf 117658348617862)) (node (lf 3825639465) (lf 7600896320263237877800) (lf 3825639465) (lf 3825639465)) (node (lf 14430134471) (lf 1125990074983677985) (lf 14430134471) (lf 14430134471)) (node (lf 9372081034554964132026) (lf 7305676346494193844244) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 3020234789) (lf 981884785264377910) (lf 3020234789) (lf 3020234789)) (node (lf 12819325103) (lf 9150666020136072118318) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 1157540566243360838) (lf 16980353181) (lf 16980353181)) (node (lf 3440913) (lf 7748542328248197529636) (lf 3440913) (lf 3440913)))) (node (node (node (lf 79791760605864921497911300) (lf 3277139) (lf 9224263847445717893170) (lf 79791760605864921497911300)) (node (lf 97318390243469) (lf 7895990169053459496976) (lf 97318390243469) (lf 97318390243469)) (node (lf 129207314784459) (lf 9371927887421373104206) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772246187) (lf 765686710423339016) (lf 15772246187) (lf 15772246187))) (node (node (lf 9961593105863934033926) (lf 734170311808974864) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 1089973376620322978) (lf 6420241642551826022428) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 14027399313) (lf 1157536164304470028) (lf 14027399313) (lf 14027399313)) (node (lf 66528440148023) (lf 8781415867995595816972) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7969822190145161560200) (lf 1144003926154002462) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1531963) (lf 9298086847040151207976) (lf 1531963) (lf 1531963)) (node (lf 5973286937) (lf 1071947978161569825) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 891794097059708948) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10846928735012546469894) (lf 1144024267454660680) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1564861) (lf 8855364996966898057270) (lf 1564861) (lf 1564861)) (node (lf 17114587351) (lf 115457378811986) (lf 17114587351) (lf 17114587351)) (node (lf 3490077) (lf 7305676356389798494246) (lf 3490077) (lf 3490077)))) (node (node (node (lf 900812294652559497) (lf 3375457) (lf 909835983359918150) (lf 900812294652559497)) (node (lf 7449468967) (lf 9372026932528314974224) (lf 7449468967) (lf 7449468967)) (node (lf 14832738507) (lf 9150666044325327929434) (lf 14832738507) (lf 14832738507)) (node (lf 1648386740367253550) (lf 909801898499457032) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 7674638256168252833928) (lf 1116982327450206224) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416622757) (lf 7379454321087469649950) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 891801246838079508) (lf 1744981) (lf 1744981)) (node (lf 9150697582724241866934) (lf 7748542315054057996300) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1286173) (lf 783720904101576748) (lf 1286173) (lf 1286173)) (node (lf 16845856947) (lf 7527055302971760164908) (lf 16845856947) (lf 16845856947)) (node (lf 67626341195851) (lf 1157536166317735978) (lf 67626341195851) (lf 67626341195851)) (node (lf 2105593) (lf 9076870022348193775636) (lf 2105593) (lf 2105593))) (node (node (lf 26940786663461) (lf 1080983768276009050) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295867593) (lf 9371846811632964010042) (lf 14295867593) (lf 14295867593)) (node (lf 1827037) (lf 1157562559160598638) (lf 1827037) (lf 1827037)) (node (lf 3522857) (lf 8781541983078813581350) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1409359877) (lf 3375425) (lf 801734199140040746) (lf 1409359877)) (node (lf 828755251310133384) (lf 7895909104260166680592) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035941177416278150) (lf 9298086864632337252424) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 133056612319394) (lf 7748299118475156291592) (lf 133056612319394) (lf 133056612319394))) (node (node (lf 42334217674757) (lf 3252619) (lf 9076870052035007725642) (lf 42334217674757)) (node (lf 3288702993) (lf 7600770210677578252312) (lf 3288702993) (lf 3288702993)) (node (lf 122609439695047) (lf 765700456466169864) (lf 122609439695047) (lf 122609439695047)) (node (lf 13577380161131920359472) (lf 666609717644263436) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 116560313417877) (lf 1144003925751349272) (lf 116560313417877) (lf 116560313417877)) (node (lf 12282388647) (lf 7379481348182792060968) (lf 12282388647) (lf 12282388647)) (node (lf 65427317907539) (lf 891802894830452772) (lf 65427317907539) (lf 65427317907539)) (node (lf 1702428837122097210) (lf 9076536755975767752724) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 270353) (lf 927840490224205876) (lf 270353) (lf 270353)) (node (lf 16980091037) (lf 8043708253324154880046) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 1157536166854606898) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 7453286336677250744356) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1630343) (lf 3490121) (lf 9076743933653255077930) (lf 1630343)) (node (lf 8633859947400709554314) (lf 6420223621556246741008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14564270217) (lf 9371873843126332932172) (lf 14564270217) (lf 14564270217)) (node (lf 66528037642281) (lf 6567788562548890320904) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 774704907479523466) (lf 3416479) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 32439284441139) (lf 6346391615862070296604) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 666609719321985036) (lf 5436448785) (lf 5436448785)) (node (lf 16980582613) (lf 7305658327697637818380) (lf 16980582613) (lf 16980582613))) (node (node (lf 1253401) (lf 783715955963707422) (lf 1253401) (lf 1253401)) (node (lf 8120639513) (lf 9297996775047603634216) (lf 8120639513) (lf 8120639513)) (node (lf 16577716439) (lf 1157518573862993958) (lf 16577716439) (lf 16577716439)) (node (lf 14020102025499227422780) (lf 8781415872393642328084) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 3557138469) (lf 900822190994817082) (lf 3557138469) (lf 3557138469)) (node (lf 17114325175) (lf 9371846808334429126708) (lf 17114325175) (lf 17114325175)) (node (lf 6376087583) (lf 1157555959406379078) (lf 6376087583) (lf 6376087583)) (node (lf 3195157) (lf 9224281854147646013476) (lf 3195157) (lf 3195157)))) (node (node (node (lf 84122371432583) (lf 3424597) (lf 9076707909254282559538) (lf 84122371432583)) (node (lf 12684992677) (lf 7600959357463881646096) (lf 12684992677) (lf 12684992677)) (node (lf 1053955576194228362) (lf 9372062995410194464846) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 16174915757) (lf 7305712368694143107080) (lf 16174915757) (lf 16174915757))) (node (node (lf 1140957193) (lf 774708755769425936) (lf 1140957193) (lf 1140957193)) (node (lf 33538661834773) (lf 7895990175650529263644) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033618214931) (lf 1071933684510367756) (lf 50033618214931) (lf 50033618214931)) (node (lf 1684415537855774774) (lf 7453286323483111211020) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 12550643851) (lf 819747502097350696) (lf 12550643851) (lf 12550643851)) (node (lf 67623924949035) (lf 9150548923247225389096) (lf 67623924949035) (lf 67623924949035)) (node (lf 16711885015) (lf 1157560355305472038) (lf 16711885015) (lf 16711885015)) (node (lf 140204310388959) (lf 7748542319452104507412) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1324087980348203014) (lf 963883580894396494) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 2105535) (lf 9150566945342316298294) (lf 2105535) (lf 2105535)) (node (lf 17114587295) (lf 1108000964973576225) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 8781415882289246978086) (lf 3490079) (lf 3490079)))) (node (node (node (lf 5033271307) (lf 3514795) (lf 945864780378947654) (lf 5033271307)) (node (lf 105015105904807) (lf 6346382606463792283672) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027432077) (lf 9372063002007264231514) (lf 14027432077) (lf 14027432077)) (node (lf 132507192058031) (lf 945830695518486536) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 734173610880778264) (lf 1220629) (lf 1220629)) (node (lf 12685058197) (lf 7600833264370896437278) (lf 12685058197) (lf 12685058197)) (node (lf 1531274456747122708) (lf 945844442366623764) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 66528440295481) (lf 9224281840953506480140) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 10537312397) (lf 918828892922937388) (lf 10537312397) (lf 10537312397)) (node (lf 4094124077) (lf 7600878309163263246382) (lf 4094124077) (lf 4094124077)) (node (lf 138003542139091) (lf 93465468026913) (lf 138003542139091) (lf 138003542139091)) (node (lf 3219847) (lf 7305658340891777351716) (lf 3219847) (lf 3219847))) (node (node (lf 57727112241161) (lf 1144046257687216240) (lf 57727112241161) (lf 57727112241161)) (node (lf 1736908) (lf 9150512904345811009594) (lf 1736908) (lf 1736908)) (node (lf 1826977) (lf 6124949611188743929864) (lf 1826977) (lf 1826977)) (node (lf 3309867) (lf 8781559997477323096102) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3195187) (lf 9076743931454231822374) (lf 90117)) (node (lf 89464347826477860678565896) (lf 6198790635077291409424) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 12027664488512367419398) (lf 9371909862027747311674) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 2105561) (lf 7748263089678137262088) (lf 2105561) (lf 2105561))) (node (node (lf 11476770955) (lf 3285391) (lf 1107994367903989830) (lf 11476770955)) (node (lf 8781505959783715651750) (lf 7600761203478323494936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832738445) (lf 9372081032898448162936) (lf 14832738445) (lf 14832738445)) (node (lf 140203773255855) (lf 1125974681821446152) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 83417800140907063963435012) (lf 819744752580083736) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 65424767508519) (lf 9371729702649489375262) (lf 65424767508519) (lf 65424767508519)) (node (lf 14295916693) (lf 1107974028952256532) (lf 14295916693) (lf 14295916693)) (node (lf 13872528070709319761976) (lf 1107962482066784268) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 8117414157133615890572) (lf 810743601377476654) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8389107757) (lf 7600896323561772761134) (lf 8389107757) (lf 8389107757)) (node (lf 14967070931) (lf 1071950180607967274) (lf 14967070931) (lf 14967070931)) (node (lf 3318163) (lf 9076545771971115532324) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3547567) (lf 7748524317148222898218) (lf 1105927)) (node (lf 10994520702001000833034) (lf 6420178585559972954128) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 57729259986953) (lf 9298122893429356281928) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781959) (lf 6125057697579801018376) (lf 16577781959) (lf 16577781959))) (node (node (lf 81000834017453136398098436) (lf 3449251) (lf 9224480037820018114642) (lf 81000834017453136398098436)) (node (lf 11879702697) (lf 7600842268271616311320) (lf 11879702697) (lf 11879702697)) (node (lf 1071971074416656582) (lf 1157536164036034568) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 2056435) (lf 6272631652368769122316) (lf 2056435) (lf 2056435))) (node (node (lf 14429659271) (lf 810737553593761820) (lf 14429659271) (lf 14429659271)) (node (lf 16577388711) (lf 9297942731852075089960) (lf 16577388711) (lf 16577388711)) (node (lf 135804250415315) (lf 945846092506480676) (lf 135804250415315) (lf 135804250415315)) (node (lf 139105067032763) (lf 7453232284685629177876) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1351843) (lf 1135006073083625524) (lf 1351843) (lf 1351843)) (node (lf 4228309039) (lf 8855401021365870575662) (lf 4228309039) (lf 4228309039)) (node (lf 14832853205) (lf 1157555958064201778) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 9224173767756588924964) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133315338245) (lf 3293515) (lf 9224443987032766529578) (lf 40133315338245)) (node (lf 24741897609229) (lf 7600833256674315042832) (lf 24741897609229) (lf 24741897609229)) (node (lf 1486237360290627659) (lf 8043744299713359953998) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1925323) (lf 8781397851398063046664) (lf 1925323) (lf 1925323))) (node (node (lf 3154370577) (lf 3359103) (lf 3154370577) (lf 3154370577)) (node (lf 102816619602099) (lf 7600770212876601507868) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448521) (lf 1157516373094875148) (lf 14027448521) (lf 14027448521)) (node (lf 138555110080692) (lf 9076545758776975998988) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 10268876937) (lf 918823944785068062) (lf 10268876937) (lf 10268876937)) (node (lf 12416622761) (lf 9150485872852442087464) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 909818394999078950) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 7748434233061047418900) (lf 2089087) (lf 2089087))) (node (node (lf 810742502202319010) (lf 918844286085726280) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 516129) (lf 9297996782744185028662) (lf 516129) (lf 516129)) (node (lf 6375989279) (lf 111061479784522) (lf 6375989279) (lf 6375989279)) (node (lf 3408153) (lf 1071946878650482724) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110511187435657) (lf 3424599) (lf 9224317890641246437426) (lf 110511187435657)) (node (lf 26941189349415) (lf 9371864802941729341456) (lf 26941189349415) (lf 26941189349415)) (node (lf 1495245659191222284) (lf 9150566962934502342742) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 138554170245292) (lf 9076599799773481287688) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 44533509398537) (lf 900809545336029200) (lf 44533509398537) (lf 44533509398537)) (node (lf 101716973740181) (lf 9371864809538799108124) (lf 101716973740181) (lf 101716973740181)) (node (lf 120410953392339) (lf 1157560353560641548) (lf 120410953392339) (lf 120410953392339)) (node (lf 135805995245751) (lf 9224173754562449391628) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 14698373279) (lf 954855490918711336) (lf 14698373279) (lf 14698373279)) (node (lf 12685107371) (lf 9371927866530652176424) (lf 12685107371) (lf 12685107371)) (node (lf 16711885001) (lf 1157522972178006058) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 945837292588253204) (lf 2105473) (lf 2105473))) (node (node (lf 100617059360903) (lf 1144027565989544014) (lf 100617059360903) (lf 100617059360903)) (node (lf 1515697) (lf 9372062982216054931510) (lf 1515697) (lf 1515697)) (node (lf 1056863) (lf 130852689133672) (lf 1056863) (lf 1056863)) (node (lf 3211559) (lf 801732000116785190) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3326259) (lf 1125991174495862822) (lf 155659)) (node (lf 97318121824393) (lf 7600743184681767469072) (lf 97318121824393) (lf 97318121824393)) (node (lf 118211393167559) (lf 9150666026733141884986) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 9224002615577585745928) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 13624500363) (lf 3408241) (lf 945866979402203210) (lf 13624500363)) (node (lf 1071961176664260774) (lf 9371648634557661675544) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5302214727) (lf 1157502079175065608) (lf 5302214727) (lf 5302214727)) (node (lf 9372026984762365821102) (lf 6051198665889813790732) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339658901) (lf 927831143637172248) (lf 99516339658901) (lf 99516339658901)) (node (lf 11437512784544570728498) (lf 8855364983772758523934) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 14564368533) (lf 765702099425329185) (lf 14564368533) (lf 14564368533)) (node (lf 1153058410315055288) (lf 6272631656766815633428) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1826975) (lf 927837191689322542) (lf 1826975) (lf 1826975)) (node (lf 12685107357) (lf 7600959373956556062766) (lf 12685107357) (lf 12685107357)) (node (lf 14698569931) (lf 1157560355573907498) (lf 14698569931) (lf 14698569931)) (node (lf 3449251) (lf 7453250307880231714852) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 3260743) (lf 9224263843047671382058) (lf 319495)) (node (lf 1342104577880973322) (lf 7379409277394614468624) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12101532535098593320968) (lf 9298140907827865796680) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 8121098345) (lf 7453223270889304653832) (lf 8121098345) (lf 8121098345))) (node (node (lf 95118293049483) (lf 3219847) (lf 9224480053213180903534) (lf 95118293049483)) (node (lf 11879686289) (lf 9371864807339775852568) (lf 11879686289) (lf 11879686289)) (node (lf 1712209) (lf 74773770280968) (lf 1712209) (lf 1712209)) (node (lf 16577880275) (lf 7748371178268217606156) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905055) (lf 927831143905607708) (lf 14429905055) (lf 14429905055)) (node (lf 3825655849) (lf 9150404808059149271080) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631495) (lf 141298250874916) (lf 122609976631495) (lf 122609976631495)) (node (lf 138004481663163) (lf 9076545763175022510100) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 1351717) (lf 927841589735833654) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 9150566940944269787182) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 909835987185123398) (lf 16980353237) (lf 16980353237)) (node (lf 3260687) (lf 8781541981979301953572) (lf 3260687) (lf 3260687)))) (node (node (node (lf 40134926082057) (lf 3162451) (lf 891810589734125618) (lf 40134926082057)) (node (lf 11611234469) (lf 7527055287578597376016) (lf 11611234469) (lf 11611234469)) (node (lf 1486237360290619402) (lf 9371909873022863589454) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16040943787) (lf 7305676339897124077576) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985311) (lf 3473791) (lf 5301985311) (lf 5301985311)) (node (lf 8929061901273753084066) (lf 9297870667660967264284) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16174948557) (lf 1157522970164740108) (lf 16174948557) (lf 16174948557)) (node (lf 2023543) (lf 7453250294686092181516) (lf 2023543) (lf 2023543))) (node (node (lf 14563877001) (lf 981874339568369694) (lf 14563877001) (lf 14563877001)) (node (lf 16711622825) (lf 7896134297435675148328) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 91266444738593) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186097745982) (lf 9224173758960495902740) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1368103) (lf 1080973872671359048) (lf 1368103) (lf 1368103)) (node (lf 466977) (lf 9371846809433940754486) (lf 466977) (lf 466977)) (node (lf 17114587355) (lf 1157560357721391178) (lf 17114587355) (lf 17114587355)) (node (lf 3375389) (lf 9224443983734231646244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 900803498022609030) (lf 3473755) (lf 9076870038840868192306) (lf 900803498022609030)) (node (lf 61026049810471) (lf 9298086833846011674640) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738507) (lf 9372026971011221946454) (lf 14832738507) (lf 14832738507)) (node (lf 69826572574767) (lf 8781541966586139164680) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 936836693155217544) (lf 963859940119330832) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 12148170917) (lf 9372062967922403770396) (lf 12148170917) (lf 12148170917)) (node (lf 133055269994707) (lf 765700457271476244) (lf 133055269994707) (lf 133055269994707)) (node (lf 9372063017957968363734) (lf 8781541968785162420236) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 119859250970780) (lf 1116985077504344104) (lf 119859250970780) (lf 119859250970780)) (node (lf 16845889723) (lf 9298275998224501112872) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 1157533967294447658) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 1071938082557460500) (lf 1056881) (lf 1056881))) (node (node (lf 8486322021408760414342) (lf 1117010366271782998) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 2105521) (lf 8855337977568157040698) (lf 2105521) (lf 2105521)) (node (lf 729121) (lf 141303753916520) (lf 729121) (lf 729121)) (node (lf 3326247) (lf 7453376409769309945894) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 7305712387385840779306) (lf 1335435)) (node (lf 6789194545579406164104) (lf 6420169578360718196752) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127007486173319) (lf 9372062984415078187066) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990891) (lf 6567707497755597504520) (lf 1990891) (lf 1990891))) (node (node (lf 24740957921293) (lf 3506545) (lf 1071967769371410506) (lf 24740957921293)) (node (lf 3288719377) (lf 6641539518842936737816) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300615) (lf 747686057956655112) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380161132323209264) (lf 7305577262904345001996) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 98966516727957) (lf 1080953530968047640) (lf 98966516727957) (lf 98966516727957)) (node (lf 16577405111) (lf 9372062969021915398174) (lf 16577405111) (lf 16577405111)) (node (lf 1761367) (lf 801730904430362660) (lf 1761367) (lf 1761367)) (node (lf 68727731871803) (lf 7748371182666264117268) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270367) (lf 1144009973803499566) (lf 270367) (lf 270367)) (node (lf 16980091061) (lf 7600977388355065577518) (lf 16980091061) (lf 16980091061)) (node (lf 6241869909) (lf 891810593559330866) (lf 6241869909) (lf 6241869909)) (node (lf 3383707) (lf 9076563786369625047076) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11208302727) (lf 3408201) (lf 9076707904856236048426) (lf 11208302727)) (node (lf 129205167038635) (lf 8043492064049366286352) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912455614601) (lf 9298276015816687157320) (lf 114912455614601) (lf 114912455614601)) (node (lf 8121032745) (lf 9076536749378697986056) (lf 8121032745) (lf 8121032745))) (node (node (lf 112710479126669) (lf 3342715) (lf 112710479126669) (lf 112710479126669)) (node (lf 16174686353) (lf 9372062965723380514840) (lf 16174686353) (lf 16174686353)) (node (lf 5436465169) (lf 1107974028146950152) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 9224110704167666089996) (lf 16309182643) (lf 16309182643))) (node (node (lf 117659959279768) (lf 1144003926019784732) (lf 117659959279768) (lf 117659959279768)) (node (lf 8120639541) (lf 8043618178033072422952) (lf 8120639541) (lf 8120639541)) (node (lf 16577650899) (lf 1157562554194542628) (lf 16577650899) (lf 16577650899)) (node (lf 9298289549712696230074) (lf 7453250299084138692628) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 29139809902597) (lf 1080963977066709046) (lf 29139809902597) (lf 29139809902597)) (node (lf 17114325179) (lf 9372026949020989390894) (lf 17114325179) (lf 17114325179)) (node (lf 1826911) (lf 108862456528966) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 909817291662245924) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605869319544422404) (lf 3293523) (lf 7748542335944778924082) (lf 79791760605869319544422404)) (node (lf 11879686309) (lf 8043564121643404345360) (lf 11879686309) (lf 11879686309)) (node (lf 120410282221707) (lf 9150666037728258162766) (lf 120410282221707) (lf 120410282221707)) (node (lf 15772262573) (lf 8781415865796572561416) (lf 15772262573) (lf 15772262573))) (node (node (lf 9961593105864873607174) (lf 734172510832263184) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1482805) (lf 7379472334386467536924) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 945844441829752844) (lf 16174948497) (lf 16174948497)) (node (lf 69826975031351) (lf 9076563773175485513740) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10671595659) (lf 774711505823563816) (lf 10671595659) (lf 10671595659)) (node (lf 67624059232307) (lf 9371873823335123632168) (lf 67624059232307) (lf 67624059232307)) (node (lf 8120901657) (lf 1071947981584711718) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 8781541973183208931348) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1324087980348211239) (lf 1080976071694614604) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1564857) (lf 9150512902146787754038) (lf 1564857) (lf 1564857)) (node (lf 14967038111) (lf 141301337882706) (lf 14967038111) (lf 14967038111)) (node (lf 3359007) (lf 7453250308979743342630) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1138699) (lf 3408225) (lf 8781560015069509140550) (lf 1138699)) (node (lf 97318524510375) (lf 9372062961325334003728) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 9298239996915272777818) (lf 121509793849485) (lf 121509793849485)) (node (lf 1648379043718479918) (lf 8781559980984648679432) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 3422724115) (lf 1134996725959720976) (lf 3422724115) (lf 3422724115)) (node (lf 12416622741) (lf 8043537107742221467678) (lf 12416622741) (lf 12416622741)) (node (lf 48933972369429) (lf 1157533965818052628) (lf 48933972369429) (lf 48933972369429)) (node (lf 9372063017957162926262) (lf 909804097522712588) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10478164998020239958036) (lf 819749701120606252) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 16845856939) (lf 7895990184446622285868) (lf 16845856939) (lf 16845856939)) (node (lf 67626072694859) (lf 945849385739436065) (lf 67626072694859) (lf 67626072694859)) (node (lf 2105585) (lf 9224480003735157653524) (lf 2105585) (lf 2105585))) (node (node (lf 31338833174565) (lf 1117012565295038554) (lf 31338833174565) (lf 31338833174565)) (node (lf 14228750536) (lf 9371864826031473524794) (lf 14228750536) (lf 14228750536)) (node (lf 1827033) (lf 1157562559697469558) (lf 1827033) (lf 1827033)) (node (lf 3195179) (lf 9224263840848648126502) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 2483101701) (lf 3408193) (lf 8781451913285289263146) (lf 2483101701)) (node (lf 828759099802173576) (lf 8043483056850111528976) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575462789254) (lf 9371873840927309676616) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 860197) (lf 666607518621007880) (lf 860197) (lf 860197))) (node (node (lf 42334217805837) (lf 3277175) (lf 1071972167417921618) (lf 42334217805837)) (node (lf 3288670225) (lf 8855148807692109463576) (lf 3288670225) (lf 3288670225)) (node (lf 131405532717255) (lf 801729253485199368) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194321) (lf 8781316788803793485836) (lf 16175194321) (lf 16175194321))) (node (node (lf 10671562887) (lf 734173611149213724) (lf 10671562887) (lf 10671562887)) (node (lf 135801968418983) (lf 7600842277067709333544) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426781003847) (lf 1157533966891794468) (lf 65426781003847) (lf 65426781003847)) (node (lf 1702429936633724986) (lf 9224110708565712601108) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 1319071) (lf 954862087988478004) (lf 1319071) (lf 1319071)) (node (lf 1564735) (lf 8855364992568851546158) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 945853789087875122) (lf 8389369941) (lf 8389369941)) (node (lf 3293449) (lf 7748434241857140441124) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3162443) (lf 1071950177185366058) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 8043537100045640073232) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 972891882211819656) (lf 9371900864724097204300) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129453998121) (lf 7305658325498614562824) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 918820095555379338) (lf 3441021) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 32439284424723) (lf 6420178592157042720796) (lf 32439284424723) (lf 32439284424723)) (node (lf 7583965257) (lf 1157506477490077708) (lf 7583965257) (lf 7583965257)) (node (lf 16980582581) (lf 7453232280287582666764) (lf 16980582581) (lf 16980582581))) (node (node (lf 31337759285257) (lf 810737553727979550) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639157) (lf 9371783751342576058408) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 801732003941990438) (lf 16577650887) (lf 16577650887)) (node (lf 1711438235534327868) (lf 9076563777573532024852) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 3020201989) (lf 927843788759089210) (lf 3020201989) (lf 3020201989)) (node (lf 12819226783) (lf 9372026952319524274228) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 1157560357452955718) (lf 6376054863) (lf 6376054863)) (node (lf 3227925) (lf 945846088681275428) (lf 3227925) (lf 3227925)))) (node (node (node (lf 92918464454791) (lf 3473749) (lf 9224281861844227407922) (lf 92918464454791)) (node (lf 11611185293) (lf 7896107262643771342864) (lf 11611185293) (lf 11611185293)) (node (lf 1053962173263995018) (lf 9372081009808703979598) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16980222125) (lf 7453286321284087955464) (lf 16980222125) (lf 16980222125))) (node (node (lf 3288473613) (lf 783715955024183312) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 9371729701549977747484) (lf 29140480991253) (lf 29140480991253)) (node (lf 1522266157846528083) (lf 1071945231396356108) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 140204444672231) (lf 7748434228663000907788) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 14698127499) (lf 837761900606865448) (lf 14698127499) (lf 14698127499)) (node (lf 11585104751533025091634) (lf 9371909852132142661672) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384921) (lf 1125991177113255974) (lf 14564384921) (lf 14564384921)) (node (lf 9445881521099734106334) (lf 909808495569223700) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 100617059377319) (lf 981897979403911246) (lf 100617059377319) (lf 100617059377319)) (node (lf 1548473) (lf 9298140897932261146678) (lf 1548473) (lf 1548473)) (node (lf 9371950412022486253726) (lf 1108000965712068690) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3522847) (lf 9224137740059081523238) (lf 3522847) (lf 3522847)))) (node (node (node (lf 352267) (lf 3539297) (lf 8781596043866528170054) (lf 352267)) (node (lf 131403384971431) (lf 6420169582758764707864) (lf 131403384971431) (lf 131403384971431)) (node (lf 14027432077) (lf 9372081016405773746266) (lf 14027432077) (lf 14027432077)) (node (lf 140203907735759) (lf 8781596009781667708936) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 29139004497941) (lf 756694357796782104) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148056213) (lf 6715398556030482104350) (lf 12148056213) (lf 12148056213)) (node (lf 14564368595) (lf 1157540562887917588) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710259417176) (lf 945832894541742092) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 12684861589) (lf 963864889196724268) (lf 12684861589) (lf 12684861589)) (node (lf 8389107771) (lf 7896026214343152943150) (lf 8389107771) (lf 8389107771)) (node (lf 14832853203) (lf 93469293740074) (lf 14832853203) (lf 14832853203)) (node (lf 3227907) (lf 7453232293481722200100) (lf 3227907) (lf 3227907))) (node (node (lf 26940786647049) (lf 1144050655733727352) (lf 26940786647049) (lf 26940786647049)) (node (lf 1630279) (lf 9298086856935755857978) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 6272523563778688778248) (lf 1810641) (lf 1810641)) (node (lf 3326251) (lf 9076707902657212792870) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3227955) (lf 9224317884044176670758) (lf 155653)) (node (lf 97318121824421) (lf 6346364587667236257808) (lf 97318121824421) (lf 97318121824421)) (node (lf 1468216364308684806) (lf 8855419042361449857082) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 1777825) (lf 630578721601978376) (lf 1777825) (lf 1777825))) (node (node (lf 13624254603) (lf 3309935) (lf 1126008766681907270) (lf 13624254603)) (node (lf 1071953480082866342) (lf 7895909108658213191704) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1695823) (lf 93469293944874) (lf 1695823) (lf 1695823)) (node (lf 9372026984762366017742) (lf 9076870015751124008968) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83418980732527781374738436) (lf 837759151089598488) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638307680295) (lf 7600959365160463040542) (lf 34638307680295) (lf 34638307680295)) (node (lf 14295916693) (lf 1157562553120800788) (lf 14295916693) (lf 14295916693)) (node (lf 16712130777) (lf 1125976880844701708) (lf 16712130777) (lf 16712130777))) (node (node (lf 1302559) (lf 819750800632234030) (lf 1302559) (lf 1302559)) (node (lf 8389107741) (lf 8043618181331607306286) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356811) (lf 1157555957527330858) (lf 138003676356811) (lf 138003676356811)) (node (lf 3326211) (lf 9224119724561060380708) (lf 3326211) (lf 3326211)))) (node (node (node (lf 73735) (lf 3162439) (lf 891806191687614506) (lf 73735)) (node (lf 1342104577880981547) (lf 6641539514444890226704) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 12101532535098593321030) (lf 9371909869724328706120) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 16577781927) (lf 6272631650169745866760) (lf 16577781927) (lf 16577781927))) (node (node (lf 86321394720907) (lf 3473785) (lf 1108016358136594536) (lf 86321394720907)) (node (lf 11879702673) (lf 9371765728147973521432) (lf 11879702673) (lf 11879702673)) (node (lf 1071978771065200842) (lf 945830694041690120) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1990867) (lf 6567779557548658819084) (lf 1990867) (lf 1990867))) (node (node (lf 14429905049) (lf 819744752848519196) (lf 14429905049) (lf 14429905049)) (node (lf 9076653869361651925158) (lf 9371729708147047514152) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804250415303) (lf 945846090358997028) (lf 135804250415303) (lf 135804250415303)) (node (lf 140204578791611) (lf 7748380189865518874644) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1368227) (lf 1144013272338382900) (lf 1368227) (lf 1368227)) (node (lf 4228309023) (lf 9150548926545760272430) (lf 4228309023) (lf 4228309023)) (node (lf 14832853197) (lf 1157560356110778418) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 7453376408669798318116) (lf 3162383) (lf 3162383)))) (node (node (node (lf 22541666230281) (lf 3342667) (lf 9224480015829785559082) (lf 22541666230281)) (node (lf 11068316686594672459788) (lf 7895981161854204739600) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 12175256455500821782538) (lf 8855401038958056620110) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1925291) (lf 9076545756577952743432) (lf 1925291) (lf 1925291))) (node (node (lf 5301854225) (lf 3383707) (lf 5301854225) (lf 5301854225)) (node (lf 133602945179827) (lf 7895918118056491204636) (lf 133602945179827) (lf 133602945179827)) (node (lf 16174948559) (lf 765688905285771276) (lf 16174948559) (lf 16174948559)) (node (lf 136355683926196) (lf 9224119711366920847372) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 12416393365) (lf 927831144039825438) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 9298059825442386935848) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 1157536166049300518) (lf 8120901719) (lf 8120901719)) (node (lf 69827243729007) (lf 801722104512135188) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 94569275629730) (lf 927851485340483656) (lf 94569275629730) (lf 94569275629730)) (node (lf 499769) (lf 9371783759039157452854) (lf 499769) (lf 499769)) (node (lf 8523603999) (lf 141300801011786) (lf 8523603999) (lf 8523603999)) (node (lf 3424537) (lf 1107975676206317604) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261177481) (lf 3359067) (lf 1071954575231877170) (lf 110512261177481)) (node (lf 3288719399) (lf 7896134284241535614992) (lf 3288719399) (lf 3288719399)) (node (lf 14027432139) (lf 9298140915524447191126) (lf 14027432139) (lf 14027432139)) (node (lf 138554572898476) (lf 7453376393276635529224) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 82209907429036952849055752) (lf 918823943845543952) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 103915996995749) (lf 9371873816738053865500) (lf 103915996995749) (lf 103915996995749)) (node (lf 133605092925651) (lf 747686058761961492) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204310323383) (lf 7453376395475658784780) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14698373259) (lf 963862690173468712) (lf 14698373259) (lf 14698373259)) (node (lf 16845873339) (lf 9150666016837537234984) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 891806189405683745) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 8781596016378737475604) (lf 1056895) (lf 1056895))) (node (node (lf 127005875364007) (lf 1117009266760155220) (lf 127005875364007) (lf 127005875364007)) (node (lf 1515681) (lf 9372080996614564446262) (lf 1515681) (lf 1515681)) (node (lf 778273) (lf 141303216980072) (lf 778273) (lf 778273)) (node (lf 3227943) (lf 8781451911086266007590) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1161938600137375748) (lf 3391797) (lf 9076870032243798425638) (lf 1161938600137375748)) (node (lf 101716168335497) (lf 7895891089861657165840) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007486189767) (lf 9298239979323086733370) (lf 127007486189767) (lf 127007486189767)) (node (lf 1925351) (lf 6051198663690790535176) (lf 1925351) (lf 1925351))) (node (node (lf 1155085) (lf 3441009) (lf 8781596046065551425610) (lf 1155085)) (node (lf 1450033) (lf 6198817661073102192664) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 738665108095639560) (lf 6375989323) (lf 6375989323)) (node (lf 9372026984762097385646) (lf 6124985642184786214924) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525703317) (lf 954852741401444376) (lf 117108525703317) (lf 117108525703317)) (node (lf 135802102669491) (lf 9150512888952648220702) (lf 135802102669491) (lf 135802102669491)) (node (lf 1810645) (lf 765702107411333156) (lf 1810645) (lf 1810645)) (node (lf 2056315) (lf 6567779561946705330196) (lf 2056315) (lf 2056315))) (node (node (lf 14966841503) (lf 963865988708352046) (lf 14966841503) (lf 14966841503)) (node (lf 16980091067) (lf 8855337970971087274030) (lf 16980091067) (lf 16980091067)) (node (lf 16846119123) (lf 1125993373518610465) (lf 16846119123) (lf 16846119123)) (node (lf 3482023) (lf 7748398213060121411620) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 3293511) (lf 7748542331546732412970) (lf 581639)) (node (lf 102816082665643) (lf 7526983229984559317008) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027399367) (lf 9371927884122838220872) (lf 14027399367) (lf 14027399367)) (node (lf 7584161865) (lf 7748371176069194350600) (lf 7584161865) (lf 7584161865))) (node (node (lf 112710479093899) (lf 3244411) (lf 112710479093899) (lf 112710479093899)) (node (lf 16174686381) (lf 9371900836136794882072) (lf 16174686381) (lf 16174686381)) (node (lf 5436465229) (lf 141296371826696) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 738667311682322444) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905031) (lf 963859940924637212) (lf 14429905031) (lf 14429905031)) (node (lf 3825655833) (lf 9371765736944066543656) (lf 3825655833) (lf 3825655833)) (node (lf 14967038163) (lf 1157555957124677668) (lf 14967038163) (lf 14967038163)) (node (lf 9372081034555501134042) (lf 9224119715764967358484) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 29140078370853) (lf 954863187500105782) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 9298140893534214635566) (lf 8523341855) (lf 8523341855)) (node (lf 14832803997) (lf 1157536168196784198) (lf 14832803997) (lf 14832803997)) (node (lf 3293455) (lf 9076689887159191650340) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79790579942186610048679940) (lf 3195219) (lf 8781541989675883348018) (lf 79790579942186610048679940)) (node (lf 12684992683) (lf 7600842263873569800208) (lf 12684992683) (lf 12684992683)) (node (lf 120410416455883) (lf 8855419053356566134862) (lf 120410416455883) (lf 120410416455883)) (node (lf 16846250187) (lf 7453250292487068925960) (lf 16846250187) (lf 16846250187))) (node (node (lf 9961448981879765155846) (lf 3506559) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 1089971177462849698) (lf 9371657643955939688476) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 14027432081) (lf 891801246301208588) (lf 14027432081) (lf 14027432081)) (node (lf 69827109511255) (lf 7748398199865981878284) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 14564139161) (lf 1080953531370700830) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 8855364989270316662824) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 91270270484518) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711701987074490430) (lf 7453376399873705295892) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 30239724216359) (lf 1117002669690388552) (lf 30239724216359) (lf 30239724216359)) (node (lf 401441) (lf 9371864823832450269238) (lf 401441) (lf 401441)) (node (lf 14967070879) (lf 1157562556744679498) (lf 14967070879) (lf 14967070879)) (node (lf 3391773) (lf 9224480012531250675748) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812294115631238) (lf 3539291) (lf 9224480020227832070194) (lf 900812294115631238)) (node (lf 7449468971) (lf 9371873810140984098832) (lf 7449468971) (lf 7449468971)) (node (lf 1679563) (lf 9372062999808240975958) (lf 1679563) (lf 1679563)) (node (lf 62129856700463) (lf 9224263824355973709832) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 936845490254913676) (lf 981874338628845584) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12148170901) (lf 9372080982320913285148) (lf 12148170901) (lf 12148170901)) (node (lf 133055538430163) (lf 1157518572655034388) (lf 133055538430163) (lf 133055538430163)) (node (lf 9372063017957968363702) (lf 9076689873965052117004) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 119859250954378) (lf 1134999476013858856) (lf 119859250954378) (lf 119859250954378)) (node (lf 12550824107) (lf 9372062974519473537064) (lf 12550824107) (lf 12550824107)) (node (lf 67626206978131) (lf 909820588183601185) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105599) (lf 1107966880113295380) (lf 2105599) (lf 2105599))) (node (node (lf 8486322024707295297670) (lf 1135024764781297750) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 2105505) (lf 9150485882748046737466) (lf 2105505) (lf 2105505)) (node (lf 663585) (lf 141304022384744) (lf 663585) (lf 663585)) (node (lf 3408169) (lf 7748524314949199642662) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 10872766598) (lf 3391803) (lf 7453286339975785627690) (lf 10872766598)) (node (lf 828759099802173604) (lf 7379400270195359711248) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035945575865450695) (lf 7896134315027861192776) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 1925283) (lf 7305577260705321746440) (lf 1925283) (lf 1925283))) (node (node (lf 42333143965709) (lf 3539313) (lf 1107996566927245386) (lf 42333143965709)) (node (lf 7583703087) (lf 6862900447727854010392) (lf 7583703087) (lf 7583703087)) (node (lf 131405666967755) (lf 1157516372826439688) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577380161132323012656) (lf 7453151215494289850380) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 116558702772373) (lf 1116982327987077144) (lf 116558702772373) (lf 116558702772373)) (node (lf 105015642841255) (lf 9372080983420424912926) (lf 105015642841255) (lf 105015642841255)) (node (lf 65426915254343) (lf 891802890870751265) (lf 65426915254343) (lf 65426915254343)) (node (lf 69827243499579) (lf 738671709728833556) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 270365) (lf 819754099167117364) (lf 270365) (lf 270365)) (node (lf 12684992669) (lf 9371864819434403758126) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 1157533967831318578) (lf 6241869901) (lf 6241869901)) (node (lf 3178761) (lf 9224137738959569895460) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3424585) (lf 945849387216158762) (lf 13355786375)) (node (lf 129205167055019) (lf 9297870661063897497616) (lf 129205167055019) (lf 129205167055019)) (node (lf 119310502125705) (lf 9372062992111659581512) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047028777) (lf 9224110701968642834440) (lf 7047028777) (lf 7047028777))) (node (node (lf 112711552868493) (lf 3375485) (lf 112711552868493) (lf 112711552868493)) (node (lf 8855234388183685070992) (lf 9372080980121890029592) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5436448841) (lf 1157560353292206088) (lf 5436448841) (lf 5436448841)) (node (lf 16980533461) (lf 6272640659568023879692) (lf 16980533461) (lf 16980533461))) (node (node (lf 117659959230598) (lf 756694358199435294) (lf 117659959230598) (lf 117659959230598)) (node (lf 3825541145) (lf 8855274917277769089064) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 765703198936973345) (lf 135804653068487) (lf 135804653068487)) (node (lf 9372076526007534436538) (lf 7748398204264028389396) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 3557105701) (lf 1116992774085738550) (lf 3557105701) (lf 3557105701)) (node (lf 12819292335) (lf 9372062977818008420398) (lf 12819292335) (lf 12819292335)) (node (lf 6376087639) (lf 141300532576326) (lf 6376087639) (lf 6376087639)) (node (lf 3490065) (lf 8781559996377811468324) (lf 3490065) (lf 3490065)))) (node (node (node (lf 79791760605869320014209030) (lf 3342675) (lf 909824988243640370) (lf 79791760605869320014209030)) (node (lf 11879686285) (lf 9371729694952907980816) (lf 11879686285) (lf 11879686285)) (node (lf 120410416439435) (lf 9298239990318203011150) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980517069) (lf 9076563770976462258184) (lf 16980517069) (lf 16980517069))) (node (node (lf 9961593105864873558022) (lf 734173610343907344) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 31339638579221) (lf 7527055294175667142684) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 1157540562351046668) (lf 1728595) (lf 1728595)) (node (lf 1684415537923153974) (lf 9224137725765430362124) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 12550660253) (lf 783718705078321192) (lf 12550660253) (lf 12550660253)) (node (lf 67624059232299) (lf 9371900844932887904296) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564384981) (lf 1157555957258895398) (lf 14564384981) (lf 14564384981)) (node (lf 140204578824415) (lf 9076689878363098628116) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 1324083581899038726) (lf 1117004868713644108) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 1564849) (lf 9371900852629469298742) (lf 1564849) (lf 1564849)) (node (lf 17114587343) (lf 1071972170840522834) (lf 17114587343) (lf 17114587343)) (node (lf 3408159) (lf 7748398214159633039398) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106507) (lf 3440993) (lf 9076707920249398837318) (lf 106507)) (node (lf 131403519221931) (lf 9372080975723843518480) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980237) (lf 9372026973210245202010) (lf 13758980237) (lf 13758980237)) (node (lf 1648386740299874350) (lf 9076707886164538376200) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 5570207763) (lf 1144003925214478352) (lf 5570207763) (lf 5570207763)) (node (lf 103915996881045) (lf 6420241643651337650206) (lf 103915996881045) (lf 103915996881045)) (node (lf 51132995624981) (lf 909815645347594260) (lf 51132995624981) (lf 51132995624981)) (node (lf 9372058511608756486326) (lf 8781559983183671934988) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020239958028) (lf 837764099630121004) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 9224227824150620029098) (lf 9372026947921477763116) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696389844770185298) (lf 945849391041364010) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3162371) (lf 6272640672762163413028) (lf 3162371) (lf 3162371))) (node (node (lf 22542605918217) (lf 1144034163059310682) (lf 22542605918217) (lf 22542605918217)) (node (lf 1671368) (lf 8043708259921224646714) (lf 1671368) (lf 1671368)) (node (lf 1827025) (lf 5460866824533992112136) (lf 1827025) (lf 1827025)) (node (lf 3244331) (lf 7748542329347709157414) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1409392645) (lf 3473729) (lf 9076599818465178959914) (lf 1409392645)) (node (lf 828759099802157192) (lf 9371648630159615164432) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1035945575865442438) (lf 8043744296414825070664) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16577847527) (lf 8781316786604770230280) (lf 16577847527) (lf 16577847527))) (node (node (lf 80999653353768227677749252) (lf 3309943) (lf 1108000964973756498) (lf 80999653353768227677749252)) (node (lf 7583703081) (lf 9150296712871999160344) (lf 7583703081) (lf 7583703081)) (node (lf 131406606491847) (lf 891801246032773128) (lf 131406606491847) (lf 131406606491847)) (node (lf 16175194289) (lf 9076464693983683182604) (lf 16175194289) (lf 16175194289))) (node (node (lf 12282224793) (lf 756694358065217564) (lf 12282224793) (lf 12282224793)) (node (lf 16577388723) (lf 8043564134837543878696) (lf 16577388723) (lf 16577388723)) (node (lf 12618104422856315822162) (lf 909817295487451172) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 140204713140443) (lf 6272640663966070390804) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1319069) (lf 963869287243235380) (lf 1319069) (lf 1319069)) (node (lf 4228341815) (lf 9150512897748741242926) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 1157540564901183538) (lf 8389369933) (lf 8389369933)) (node (lf 3326217) (lf 801730900605157412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122313) (lf 3195211) (lf 1107978974741200938) (lf 1122313)) (node (lf 8633913991695749628042) (lf 9371702673355143708688) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1663051) (lf 9372026965513663807564) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 7453232278088559411208) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891648401546) (lf 3473789) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1378131176279400466) (lf 6715326497336932417564) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 5436416017) (lf 738678858970333196) (lf 5436416017) (lf 5436416017)) (node (lf 16711852213) (lf 7748380185467472363532) (lf 16711852213) (lf 16711852213))) (node (node (lf 10330573028833030774804) (lf 819744752982736926) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 12416639145) (lf 7600959370658021179432) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 1157522971909570598) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2072827) (lf 9224137730163476873236) (lf 2072827) (lf 2072827))) (node (node (lf 3557072901) (lf 963872585778118714) (lf 3557072901) (lf 3557072901)) (node (lf 17114325167) (lf 9372062981116543303732) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 1157562556476244038) (lf 8523604055) (lf 8523604055)) (node (lf 3277077) (lf 8781596025174830497828) (lf 3277077) (lf 3277077)))) (node (node (node (lf 110510650499207) (lf 3490133) (lf 945853785262669874) (lf 110510650499207)) (node (lf 12684992653) (lf 9371846788543219826704) (lf 12684992653) (lf 12684992653)) (node (lf 1053962173398212746) (lf 9372026969911710318676) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 138554573144268) (lf 7748434226463977652232) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 5435957261) (lf 810737552788455440) (lf 5435957261) (lf 5435957261)) (node (lf 93089501971846011145191444) (lf 9371765730346996776988) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1522263958689046546) (lf 1071933685786066956) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 140204444672215) (lf 801717706465624076) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14698373277) (lf 900812295390167080) (lf 14698373277) (lf 14698373277)) (node (lf 11585104751533025091626) (lf 8855419032465845207080) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564368585) (lf 1157562554328760358) (lf 14564368585) (lf 14564368585)) (node (lf 9445881521099733975230) (lf 8781559987581718446100) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 96218610196615) (lf 1080977171206242382) (lf 96218610196615) (lf 96218610196615)) (node (lf 1548465) (lf 9371927874227233570870) (lf 1548465) (lf 1548465)) (node (lf 778333) (lf 1157560358258262098) (lf 778333) (lf 778333)) (node (lf 3178789) (lf 7305712385186817523750) (lf 3178789) (lf 3178789)))) (node (node (node (lf 614411) (lf 3211631) (lf 9076743949046417866822) (lf 614411)) (node (lf 131404458746027) (lf 6862891440528599253016) (lf 131404458746027) (lf 131404458746027)) (node (lf 1810637) (lf 9298276037806919712880) (lf 1810637) (lf 1810637)) (node (lf 140203773485263) (lf 9076743914961557405704) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46731190542357) (lf 774708756306296856) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 7379481342685233922078) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14564368595) (lf 141297177133076) (lf 14564368595) (lf 14564368595)) (node (lf 13872528070710259417144) (lf 8781596011980690964492) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12684861581) (lf 1080958479508570156) (lf 12684861581) (lf 12684861581)) (node (lf 4094074925) (lf 8855256906177794457646) (lf 4094074925) (lf 4094074925)) (node (lf 14832853195) (lf 93467146256426) (lf 14832853195) (lf 14832853195)) (node (lf 3252619) (lf 7748380198661611896868) (lf 3252619) (lf 3252619))) (node (node (lf 57727112224777) (lf 1144052854756982908) (lf 57727112224777) (lf 57727112224777)) (node (lf 47834058006599) (lf 9371873833230728282170) (lf 47834058006599) (lf 47834058006599)) (node (lf 2105565) (lf 6567671468958578475016) (lf 2105565) (lf 2105565)) (node (lf 3391789) (lf 9224281855247157641254) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90119) (lf 3277107) (lf 1071947978162110502) (lf 90119)) (node (lf 101716168335525) (lf 6420151563962208682000) (lf 101716168335525) (lf 101716168335525)) (node (lf 1468220762355195910) (lf 9150566947541339553850) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 2105553) (lf 8781280757807751200776) (lf 2105553) (lf 2105553))) (node (node (lf 1400971) (lf 3342703) (lf 9076870049835984470086) (lf 1400971)) (node (lf 1071961176731410602) (lf 8043483061248158040088) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 5436465227) (lf 141303753916449) (lf 5436465227) (lf 5436465227)) (node (lf 9372026984762366017710) (lf 9224443968341068857352) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 83418980840616371656237074) (lf 900809545872900120) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 65424633258023) (lf 7600977379558972555294) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777877) (lf 747687700647411745) (lf 1777877) (lf 1777877)) (node (lf 16712130745) (lf 9076870017950147264524) (lf 16712130745) (lf 16712130745))) (node (node (lf 1288081174635479071) (lf 837765199141748782) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 12685107381) (lf 9297996778346138517550) (lf 12685107381) (lf 12685107381)) (node (lf 14967070923) (lf 1107978974740693025) (lf 14967070923) (lf 14967070923)) (node (lf 3350935) (lf 6567806592340562624548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 8781541985277836836906) (lf 2617319431)) (node (lf 1342097980676988938) (lf 6715326490739862650896) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 12101460473106039095304) (lf 8855419050058031251528) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15503777959) (lf 6567779555349635563528) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743115) (lf 3506553) (lf 1126030756914511976) (lf 95117487743115)) (node (lf 16174686383) (lf 9371783742546483036184) (lf 16174686383) (lf 16174686383)) (node (lf 1071978771065200838) (lf 945844441561317384) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1990835) (lf 7305649320498383061004) (lf 1990835) (lf 1990835))) (node (node (lf 12282224775) (lf 900809546141335580) (lf 12282224775) (lf 12282224775)) (node (lf 1515577) (lf 7379517376979811090472) (lf 1515577) (lf 1515577)) (node (lf 14564384967) (lf 1157540563961659428) (lf 14564384967) (lf 14564384967)) (node (lf 140204578660539) (lf 747678908983590932) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1400995) (lf 900819991971561526) (lf 1400995) (lf 1400995)) (node (lf 8523341879) (lf 9371909855430677545006) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 1157562555134066738) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 7748524313849688014884) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40133852274697) (lf 3457357) (lf 7453376416366379712562) (lf 40133852274697)) (node (lf 11879686315) (lf 6715398548333900709904) (lf 11879686315) (lf 11879686315)) (node (lf 1486230763086635018) (lf 9150548944137946316878) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 16846282987) (lf 9224119709167897591816) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301985297) (lf 3408255) (lf 5301985297) (lf 5301985297)) (node (lf 133603213631667) (lf 8043492070646436053020) (lf 133603213631667) (lf 133603213631667)) (node (lf 14027448465) (lf 765700456734605324) (lf 14027448465) (lf 14027448465)) (node (lf 138554707181748) (lf 6567806579146423091212) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 14563877013) (lf 954852741804097566) (lf 14563877013) (lf 14563877013)) (node (lf 16711622837) (lf 9371846801737359360040) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 945847192018108454) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634747998) (lf 8781451901190661357588) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 98967322140834) (lf 963880282359513160) (lf 98967322140834) (lf 98967322140834)) (node (lf 499745) (lf 8855337975369133785142) (lf 499745) (lf 499745)) (node (lf 14967070935) (lf 1071967772794011722) (lf 14967070935) (lf 14967070935)) (node (lf 3473689) (lf 1125990074984235044) (lf 3473689) (lf 3473689)))) (node (node (node (lf 110512261243017) (lf 3391835) (lf 1107983372787712050) (lf 110512261243017)) (node (lf 34637770743847) (lf 8043708236831480463376) (lf 34637770743847) (lf 34637770743847)) (node (lf 14027432139) (lf 9371927891819419615318) (lf 14027432139) (lf 14027432139)) (node (lf 1957999) (lf 7748524298456525225992) (lf 1957999) (lf 1957999))) (node (node (lf 97316510998665) (lf 927831143100301328) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685058227) (lf 9371909845535072895004) (lf 12685058227) (lf 12685058227)) (node (lf 1089990970954121427) (lf 1157516373631746068) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 140204310192311) (lf 7748524300655548481548) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 102265185861770) (lf 981877088682983464) (lf 102265185861770) (lf 102265185861770)) (node (lf 138001528610995) (lf 9298239969427482083368) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711884953) (lf 891806195512819754) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 9076743921558627172372) (lf 1056893) (lf 1056893))) (node (node (lf 6715398561535624495238) (lf 1144030864524427348) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 2105529) (lf 7896107285733515526202) (lf 2105529) (lf 2105529)) (node (lf 761889) (lf 135247849914401) (lf 761889) (lf 761889)) (node (lf 3260711) (lf 9076599816266155704358) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 9224443984833743274022) (lf 1138823)) (node (lf 97318121808009) (lf 5829873768000938803216) (lf 97318121808009) (lf 97318121808009)) (node (lf 113812943986823) (lf 9372026955618059157562) (lf 113812943986823) (lf 113812943986823)) (node (lf 1990887) (lf 6124985639985762959368) (lf 1990887) (lf 1990887))) (node (node (lf 24740152582149) (lf 3457393) (lf 9076743951245441122378) (lf 24740152582149)) (node (lf 3288719405) (lf 6346391613663047041048) (lf 3288719405) (lf 3288719405)) (node (lf 7449731147) (lf 738678858701897736) (lf 7449731147) (lf 7449731147)) (node (lf 9372022478413690945710) (lf 6272559594774731063308) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 117110136316053) (lf 963859940656201752) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416639143) (lf 9298086841542593069086) (lf 12416639143) (lf 12416639143)) (node (lf 14832803989) (lf 1157518573728776228) (lf 14832803989) (lf 14832803989)) (node (lf 69827377979483) (lf 7305649324896429572116) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14966841503) (lf 1080959579020197934) (lf 14966841503) (lf 14966841503)) (node (lf 12685058221) (lf 9150485876150976970798) (lf 12685058221) (lf 12685058221)) (node (lf 16846119115) (lf 1125993376136511530) (lf 16846119115) (lf 16846119115)) (node (lf 3514795) (lf 765702103586127908) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 909820590197129258) (lf 4765048839)) (node (lf 96218878664843) (lf 7822131135164449013776) (lf 96218878664843) (lf 96218878664843)) (node (lf 14564270279) (lf 9298239987019668127816) (lf 14564270279) (lf 14564270279)) (node (lf 7584161833) (lf 738665112659066888) (lf 7584161833) (lf 7584161833))) (node (node (lf 112711552835723) (lf 3277179) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879653521) (lf 9371909843336049639448) (lf 11879653521) (lf 11879653521)) (node (lf 5436465225) (lf 1071945231127920648) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 8781388846397831544844) (lf 16846315731) (lf 16846315731))) (node (node (lf 100066162573446) (lf 1080953531236483100) (lf 100066162573446) (lf 100066162573446)) (node (lf 8120639543) (lf 7379535391378320605224) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 1157560355171254308) (lf 135804116164807) (lf 135804116164807)) (node (lf 9372081034555501134010) (lf 6567806583544469602324) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 24741763391493) (lf 963870386754863158) (lf 24741763391493) (lf 24741763391493)) (node (lf 12819325111) (lf 9371927869829187059758) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 945864784204152902) (lf 14832738461) (lf 14832738461)) (node (lf 3408145) (lf 9224263839749136498724) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760533807327459983364) (lf 3227987) (lf 9076689894855773044786) (lf 79791760533807327459983364)) (node (lf 11611234445) (lf 7822203192758487072784) (lf 11611234445) (lf 11611234445)) (node (lf 113813212455051) (lf 9298140911126400680014) (lf 113813212455051) (lf 113813212455051)) (node (lf 16846250155) (lf 7748398197666958622728) (lf 16846250155) (lf 16846250155))) (node (node (lf 9961593097067841011718) (lf 3539327) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 1089973376486105250) (lf 9371702679952213475356) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 16174948553) (lf 909815644810723340) (lf 16174948553) (lf 16174948553)) (node (lf 69827109511223) (lf 765688909446594572) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280490633) (lf 1134996726899245086) (lf 119307280490633) (lf 119307280490633)) (node (lf 9150418326558640242840) (lf 9150512894450206359592) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901705) (lf 141298385092646) (lf 8120901705) (lf 8120901705)) (node (lf 140204578889967) (lf 7748524305053594992660) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 30239321546759) (lf 1135017068199903304) (lf 30239321546759) (lf 30239321546759)) (node (lf 96718788214909369626001440) (lf 7896134305132256542774) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038159) (lf 115455700910113) (lf 14967038159) (lf 14967038159)) (node (lf 3440925) (lf 6567806593440074252326) (lf 3440925) (lf 3440925)))) (node (node (node (lf 900812294652502150) (lf 3318163) (lf 7748542346939895201862) (lf 900812294652502150)) (node (lf 4228243495) (lf 9371927853336512643088) (lf 4228243495) (lf 4228243495)) (node (lf 13758980237) (lf 9372081014206750490710) (lf 13758980237) (lf 13758980237)) (node (lf 69826438094895) (lf 7748542312855034740744) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 936845490254913672) (lf 1080953530431176720) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 101716973625493) (lf 6420223629252828135454) (lf 101716973625493) (lf 101716973625493)) (node (lf 133055538446547) (lf 801729254290505748) (lf 133055538446547) (lf 133055538446547)) (node (lf 9372063017957968232630) (lf 9224263826554996965388) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 119859250970762) (lf 1144006675268616232) (lf 119859250970762) (lf 119859250970762)) (node (lf 138001260109995) (lf 9372080988917983051816) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626206978123) (lf 909820594022334506) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105597) (lf 1125981278891212820) (lf 2105597) (lf 2105597))) (node (node (lf 1384489) (lf 1144031964036055126) (lf 1384489) (lf 1384489)) (node (lf 9445588753034933305504) (lf 9298059835337991585850) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 106390194915959185433296928) (lf 1157560360137310318) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3424553) (lf 891803992664358950) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 872488965) (lf 3350935) (lf 7748434245155675324458) (lf 872488965)) (node (lf 792726454291169416) (lf 7600761199080276983824) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 963883583378350214) (lf 8855365006862502707272) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 1990819) (lf 7453151213295266594824) (lf 1990819) (lf 1990819))) (node (node (lf 42334217707533) (lf 3211639) (lf 1126010965705162826) (lf 42334217707533)) (node (lf 3288703017) (lf 7379409281792660979736) (lf 3288703017) (lf 3288703017)) (node (lf 131405666967751) (lf 765686706262515720) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991730552880) (lf 7748299120674179547148) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 116560313385109) (lf 1134996726496591896) (lf 116560313385109) (lf 116560313385109)) (node (lf 12819292339) (lf 6715398561528040243240) (lf 12819292339) (lf 12819292339)) (node (lf 52232641470535) (lf 891802896977936420) (lf 52232641470535) (lf 52232641470535)) (node (lf 1702429936701104218) (lf 8781388850795878055956) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 270361) (lf 837768497676632116) (lf 270361) (lf 270361)) (node (lf 16980091053) (lf 7896134300734210031662) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 909824992068845618) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 7305712384087305895972) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1368199) (lf 3457353) (lf 8781596028473365381162) (lf 1368199)) (node (lf 6862972516324592599178) (lf 6346436645261274316816) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027399305) (lf 9372081006510169096264) (lf 14027399305) (lf 14027399305)) (node (lf 66528037642313) (lf 6272640657369000624136) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112711552966797) (lf 3391869) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 6198817663272125448220) (lf 1466419) (lf 1466419)) (node (lf 7583965261) (lf 725160913262510092) (lf 7583965261) (lf 7583965261)) (node (lf 16309199029) (lf 6567788564747913576460) (lf 16309199029) (lf 16309199029))) (node (node (lf 117659959279750) (lf 774708756708950046) (lf 117659959279750) (lf 117659959279750)) (node (lf 8120639529) (lf 9150422822457658785832) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 765703206922960934) (lf 14967038151) (lf 14967038151)) (node (lf 2072701) (lf 765693307493105684) (lf 2072701) (lf 2072701))) (node (node (lf 2751766533) (lf 1144014371850010678) (lf 2751766533) (lf 2751766533)) (node (lf 12819292319) (lf 9371765743541136310324) (lf 12819292319) (lf 12819292319)) (node (lf 6376087631) (lf 1071965573770756166) (lf 6376087631) (lf 6376087631)) (node (lf 3178773) (lf 9076707901557701165092) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605869320014209028) (lf 3391829) (lf 8781560004074392862770) (lf 79791760605869320014209028)) (node (lf 103915460010125) (lf 9371765723749927010320) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398221003) (lf 9372026966613175435342) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 16980517037) (lf 9224137723566407106568) (lf 16980517037) (lf 16980517037))) (node (node (lf 1187857) (lf 756694357259911184) (lf 1187857) (lf 1187857)) (node (lf 33538661834789) (lf 7600842270470639566876) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 141296640262156) (lf 50033618231379) (lf 50033618231379)) (node (lf 1684412239320891446) (lf 7305712370893166362636) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 14698143901) (lf 810740302842593320) (lf 14698143901) (lf 14698143901)) (node (lf 34638576115755) (lf 8855401018067335692328) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564384969) (lf 1107976778603741222) (lf 14564384969) (lf 14564384969)) (node (lf 140204578824383) (lf 9224263830953043476500) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1324087979945549830) (lf 1144026466477916236) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1564833) (lf 9298122883533751631926) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 1157555960211685458) (lf 14966972575) (lf 14966972575)) (node (lf 3440927) (lf 765703203097755686) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2885787659) (lf 3473761) (lf 9224281872839343685702) (lf 2885787659)) (node (lf 131403519221927) (lf 5829873772398985314328) (lf 131403519221927) (lf 131403519221927)) (node (lf 1712333) (lf 9298276025712291807322) (lf 1712333) (lf 1712333)) (node (lf 140203907735783) (lf 9224281838754483224584) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5570453523) (lf 734172511369134104) (lf 5570453523) (lf 5570453523)) (node (lf 12685058213) (lf 7527046288075924013086) (lf 12685058213) (lf 12685058213)) (node (lf 12544200349672429731860) (lf 1157536164841340948) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2039929) (lf 9076707888363561631756) (lf 2039929) (lf 2039929))) (node (node (lf 85837127663781805736230924) (lf 900814494413422636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4094124085) (lf 7379517380278345973806) (lf 4094124085) (lf 4094124085)) (node (lf 12765696389844770185290) (lf 1157540564364312618) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3195139) (lf 6567788577942053109796) (lf 3195139) (lf 3195139))) (node (node (lf 57727112241189) (lf 1117024659922944112) (lf 57727112241189) (lf 57727112241189)) (node (lf 1736904) (lf 8855364999165921312826) (lf 1736904) (lf 1736904)) (node (lf 2105567) (lf 6051162634893771505672) (lf 2105567) (lf 2105567)) (node (lf 3260715) (lf 909818391173873702) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 2483134469) (lf 3506497) (lf 9224173771055123808298) (lf 2483134469)) (node (lf 1400875) (lf 6198817656675055681552) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 8855401035659521736776) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 9076464691784659927048) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000833945388945089052676) (lf 3408249) (lf 1126015363751673938) (lf 81000833945388945089052676)) (node (lf 7583703057) (lf 9297870665461944008728) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092566125297862) (lf 1157533965012746248) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1153054011731607728) (lf 9224038646573628030988) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 14429708441) (lf 774708756574732316) (lf 14429708441) (lf 14429708441)) (node (lf 12819292327) (lf 8855220874082240544808) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822150) (lf 1157536165915082788) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204713140411) (lf 6567788569145960087572) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 1319065) (lf 981883685752750132) (lf 1319065) (lf 1319065)) (node (lf 4228341791) (lf 9298086850338686091310) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 97867340251186) (lf 6241755165) (lf 6241755165)) (node (lf 3178765) (lf 8781451909986754379812) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541129293831) (lf 3244363) (lf 1125993373519118378) (lf 22541129293831)) (node (lf 1417261) (lf 6420241635954756255760) (lf 1417261) (lf 1417261)) (node (lf 50033081294923) (lf 9372062994310682837068) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958123) (lf 7748380183268449107976) (lf 1958123) (lf 1958123))) (node (node (lf 918828892453707914) (lf 3506557) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1378133375302656018) (lf 6862900449926877265948) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 7583965201) (lf 1157515273583230988) (lf 7583965201) (lf 7583965201)) (node (lf 16980287669) (lf 747674510937079820) (lf 16980287669) (lf 16980287669))) (node (node (lf 10330573028833030774792) (lf 837759151492251678) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12416639129) (lf 7896107275837910876200) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 891803996489564198) (lf 1777753) (lf 1777753)) (node (lf 16980598973) (lf 7305712375291212873748) (lf 16980598973) (lf 16980598973))) (node (node (lf 10773132750418941878276) (lf 1080966176089964602) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 17114325151) (lf 9372080995515052818484) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 945866983227408458) (lf 6376054815) (lf 6376054815)) (node (lf 3293461) (lf 9076743930354720194596) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110512261111943) (lf 3359063) (lf 8781596032871411892274) (lf 110512261111943)) (node (lf 6936768500368374268044) (lf 7600977371862391160848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679437) (lf 9372062998708729348180) (lf 1679437) (lf 1679437)) (node (lf 138554573144236) (lf 801715507442368520) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 3288473609) (lf 819744752043212816) (lf 3288473609) (lf 3288473609)) (node (lf 11363464596172608667668) (lf 9371783744745506291740) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 1522266157712302098) (lf 1157555955514064908) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 140204444672183) (lf 8781451896792614846476) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 12550660235) (lf 918826693899681832) (lf 12550660235) (lf 12550660235)) (node (lf 12685107379) (lf 9150566937645734903848) (lf 12685107379) (lf 12685107379)) (node (lf 16711885013) (lf 801734195516096545) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099197104318) (lf 9076707892761608142868) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875314855) (lf 1117005968225271886) (lf 127005875314855) (lf 127005875314855)) (node (lf 1548449) (lf 9150666024534118629430) (lf 1548449) (lf 1548449)) (node (lf 778329) (lf 1157562557281550418) (lf 778329) (lf 778329)) (node (lf 3309861) (lf 7453286337776762372134) (lf 3309861) (lf 3309861)))) (node (node (node (lf 5033517067) (lf 3244399) (lf 9224317901636362715206) (lf 5033517067)) (node (lf 131404458746023) (lf 7379400274593406222360) (lf 131404458746023) (lf 131404458746023)) (node (lf 14832738445) (lf 9372063014101892137072) (lf 14832738445) (lf 14832738445)) (node (lf 140203773452463) (lf 1071931485487693832) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801155093) (lf 783715955561054232) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 7895990176750040891422) (lf 1499191) (lf 1499191)) (node (lf 14832804051) (lf 1071945231933227028) (lf 14832804051) (lf 14832804051)) (node (lf 13872528070710259286072) (lf 9076743917160580661260) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 14832345229) (lf 1116987276527599660) (lf 14832345229) (lf 14832345229)) (node (lf 8389107765) (lf 9150404811357684154414) (lf 8389107765) (lf 8389107765)) (node (lf 16846135515) (lf 141298653528106) (lf 16846135515) (lf 16846135515)) (node (lf 3260675) (lf 747687705076613156) (lf 3260675) (lf 3260675))) (node (node (lf 89462576903014139050622984) (lf 5756068777307456864272) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 47834057990151) (lf 8043744288718243676218) (lf 47834057990151) (lf 47834057990151)) (node (lf 1810593) (lf 7305541231908302716936) (lf 1810593) (lf 1810593)) (node (lf 3506477) (lf 945847188192903206) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p37564 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa1c0f64bdd8c82190c3b886130ede1b042808dc51bda1db42fe85f70b22374c2b98bdc979b37b46e285731ba52f165e287730ede487a5e2d2292446190432286130eda1dc45f1877317c21dbc5f287630bfa0fb41f0818315ba16841c2873b116e1e2444590e10d822f141f88665179a070425b8b2d053a18e434c52298c261dc43b786c2978b1db41ec83e106ea2f143b88be30ee62f845e58637244f36846bf83591bd948963b8876f05f61b0a911c6130ee21dbc28886c0a44303bc05d521f84b61a3624086648d171a34306868aa43b180c1f683e70062054290dc087002947fe35791fea43306a4358837105a1485e03e8446a1c31a9c870521586b2484e07b90fe8efb1df4908c7730ede18fc32e520f86ea05ba906c4e110a3003442888830efd482e0b28014a413187434252078ee61dbc3b686470d0a183c397520586e2059a901c61f0839480611f91ea915301443f0c7e10f2b22a43ca51ff8ede1db42c6872ca27f1fac89f8406a3fb0fac1ec803b05011df68fa877d1b913406298841c8feb00e420e477d8ee61dbc32e86411be2184c6c2807f0cca08fc11387f50efa213c3b8876f0d8213c428885011a02375c8fdc0f523f315cc26f51f78ee21dbc36182d305f643846808da301e60d6415f51f58ee61dbc322865ca3e71db42ea860aa3e31da42a285b50bdd47be8d881768de717dc3b686f2a3db056400a51eb810202f28f4c4c107e9479e2f791ada35a13e28f2c5ef23ca1d228b2c5ef22ca47964068870a3af06742d391d6a3c706741c583af07dd47862888116a3bf04341fb50b187c60f4c85851dd818e031454851db8d4618628ecc827080d475e2e4860aa3ab09a48ab51d1898647428e9c55d07f147462e491cf237a46ec2ae860aa39f168c2d283f8a39b113425051cb9532030c55141d184d207428e4c81b079d46f626191bd0c15471e2b283f6a38b003c04484a1094a187c20d51c38aca2c162b083f695fb2c1406380c515f92c1658280c3171547060d28014a37f1a8437651bd885e12828ddc44d07f1103e20780148de7128425386490d0d1bbe377860f0de546e604080b8a36f1aa437551b586b20b0243dc79110f546ce3c588a0a36317bc3e688b910e51ff645c87fc85bb0e7416e51af88de12828d6c873235722e442b51a98986103c21d48498be612823ffc59d048a118c3ff88791091203646288c285bb0ddc19482b9079e203416e51a7843600ec21d480d901a22e440d51a58ac61c2a8d1c6410cc50c561b383150d620b4265fc6410cc132f665f8cbd07dd4686154838f0382097a8cfc1c1043946760bb82df0f9e228c407519b8d5218628ccc64f0c31465e3138618a32b0e3c15483eea327190430c4ce799ca339c1f751919ac635841f7518f9a6e34e41f7518d83460bbc10381c6a317220c3fb518988be11228c3c2e9022546166758ced07dd1e9e3d388ab107944ae89587e2a30744a4427518190de22c28bfc0d522fb45c4414517b8c3e18628bcc6510c31458e1c29162a2ef192c8b6517581aa45ce3f2917191321ea28b7c65108b945b630e86188ef3209c3bc883d088d45ae0d4864f22d5204e4628812a2d70dbc11e51698c8e18628b3c7a90efa1f940ea51658eca1d328b1c7670b420f3c0bb881b11721f328b0c76b0d2e457e1e7888f112220728aec50309d9456e42788ad913222b28acc6ad0c31217e462885ea1bb43748725157a296455687487f2a2a70bec0e44c5b8c3a1bc259bc7730ede1db462d866b18a92cd630383ed07d602d40764b2f8ee61dc459b8b2f0c6e2cd28a8d137080920b6437882ca29f112c8a6d0dd0455452e03d82690455452621d83f698d31dcc3b88c688f0f1e1c3fd51478ff21e0e00687818f061e028a2d0d10809450e3c387eaa2831fac204913f8f0e20ba89ec827081144ee45587a6a1eb43d40ec513983aa44de416886f0fd144d620f83f4a267209c3bc883d08952f7e3b987710c7618f45ef513189c244be896840898d318ec31e8c68a25b209c895c8ab109944a644c883ea24f0c1c16051258d621862880c7730ede4402891c46f07f1448642784dea2131dcc3b791088f6f22a43db4bd18cde19ac5e8511b8c1e1dc43b7911b09be447e27886c0a23b18ac5f0511b8c1e1dc43b788530f06202415f911985a61b0a88bc3070a3643fa88ac43b222700c400a51118062086a887c2bf21fa137a886c86f10a5442e4418850a213092c32f510780721062882c02f03ad440e1358226a20311b432e50ff89c20b0487ec85310de202287dc02b04e2076287ccdef091236ea87bc5330dd543d63f1877910060b02879c1a7002a08c40e447dd91521f723cfc8a90f3d43c63b8876f0a0a1b02877c883100d43b6006883f21d722643bd50e9a1760752873c6d31769439603f8448a1c71b4462c50e18ee21dbc17586c2a1bf436c22550dd8ff2436e4378842a1b31dcc3b8876d16da2d943358b20a1af122486ac44b21a71024868d0c9107914be3b8876d0a5e1baa867c23f044d433630385f7007214c4252841ca1971fe411550c99156209a863c8990fe94316628866b1899430e30990c18a6213ba85fc1d9217b1fcc85dc8ab0fc542e62448408a16f1dcc3b6827b0d0d42d601781d8a1670fac1ec90b1834a069c14050af89760a7431d8696a15b0fac1f381db0429) (ReplayFast.packedGroup 6 0x1db43b98c810b42065463f87630bee140467d87cf07e230c4553806114e212f42f784270a320fec29e8c6a8f9f1db43b985e907ea02540318a7085bf0b7c5f1478b8a221b2216fc76d0ee21dcc63f83330ede320416983850b4206540b880e30c0e0fb41f583e7028603c453880950bd232ec553821d03560b7c407878b0f9e05ca65dc3f102312f8e3b687710ee631fc199876f19020e142d080e307d60f9c65d8be3028606ac645821d03fa2da285bc333032a154c07d813c972b1dc43b6862506361ab437647c5814e00520f0c5110229046e3b8876d237d038e91380e30c0e0fb41f5803101dd038e01880e30ee6181c1f583e70236086c0ee81e10de6038c3b6877314e2315c3e280c717651f163b9876d07d60f640ee82810512192c342411b87d60f9c5ca40e38eda1dcc538800f01c62ac40cb808d13f22da4022829b006242dc3e2878b0f6203942598c57081e046a3e2c0450eda1dc43b98c7f0672154c0cb87c5027d21760cb814101ca1f1445187b08f1f1e3c42e411b8eda1dcc30383eb07da03bc53885f7096612e462b91af0bd1038e046876f0eda1dcc640877118fe1d8c30383ed07d6489c90e811b0062048409191b101f22c440bb86ef18d603bc5748193065e0e942a285bf0da229c42d0838522c647bc0718cb4a44f1dcc3b689f917c1488e1368d54a363487c90e51ada36205d28d3c8a7233f21e43e44c398c76469a589c1a300292b9e6da8dc509123792557c7730ee21dbc36086130cbd2a9e3b9876d154e18dc9134aa78ee61db49118c3091770fac1f3919e911318e461c486d8ee61dbc32f478d8f1a1eca1e2c79110d908c692384f10ee21db430383ed07d612041fb8231078a065c0cc8ab314e6018c07843c58ee21db411884f107ee0f142a68ab30c0e180c42cc1430875215e444859b918a1f4a1e2c7710eda08c43b98c7f248e11b42cd87630c0e17dc42c83c510ae17ba1e2d24708da08c427887710eda27ec30385f7117631e45538b130b860f12553c16102ae005408d811491771dc43b686070bee16dc1e248598b3603e48d647938bde21c43c987d3030d215e25883c589423162118c4f107ee491c240859b01f21dcc3b8876f0eda1d8c30386030bee0fac1f383e107b2152c27c885710b21e243c587c3113e22ec39d83c5078e0e141bd86ff0d9610ec01e81410d9248bc36082fb0c26185c352865f0a7a097c55786d102ee0c940198143154e08c400a4aaf8eda2b9c90f8aaea48f13c41fc48979156225a922c153025d490e10481c6a48303dc3b8876f0eda1a8437586ed0d86144c17f82d309ba43f415e52398ee21db491c523f8ee21db431186eca47b069c00a523b8ee21db41f383d9064a1a8431192398a761baa91bc02f03ae03dc91ac7e721de0af2919c143026948c63b8876f0c2e1b0a917c7710ede1a9c17686c2a45b15cc90a52278c7a2da20e3c1a3038d488e31c8b46a43f1dc43b7810d02161b228d3c0491959467601b821aa16f1dcc3b8876d18fe2ac45b48c310c7a012c6564c3f86ea059a61ec51107f130ee1f383e10a220bf261cc04519592fce30383ed07d603bc0604be3832a46725eec64b216d017e303860307d60f9c02f91a6972b00ec10d4b49864a2b8e18381768bd31dc43b68c3f0ee630f43b783eb07c20f6433285e914c619748fa864104be46848708b4906ea18e49138bf295571dbc3b98bdd0cc9298e3b987710ede1b0c309865c8bd302343b787730cca17a401e824f0eda30f43b186070bee0fac1ec865d2422190c5558ae30162298c0cc829f097e03943da8287094a1e3c5ca8c39112619b434a4be1810200523e6c7cd11721f0a2f4c76f0ee6199412d87710eda0fac1f3821d1692197430986c3010217a2555c76d0ede31043b181950b420e1439d88bf0f1e1f440ba45e98ede1dcc33287710eda30fc6208c3d0ec60cdc14e8639155602c457185a1070a48ac39d85e9117a1a64447c78d111d2aae3b8876d187e1dcc61e8639053a0cdc3b1860307da0f9c53180bb097e1a64446878b11421c0c2a5855318762aac088815097bb0fac1f091f504bd2f2e381842b178b229441bc891106d2ede20f83f6965b016c00a47f18f221fc256ed21d00292a9601c801494af022400a43c9815e00520bbcbc50eda1dc45f187730ede1974911922d01f22f743b6877117c61dcc5f0876f17ca1d8c30383ed07d62edc56e81950b420e14915873b07920cdc19c88b7117e2cb455287890f1e222c3e8869902ee12ec25f808d1796295c03380f0976f48b407c87730ede2f1432e865f17ba1db43b88be317c21d8c9178703113e228445387890f161e3c45b888d0f922edc5528197028200f490f8a5717ab0a7c25f8698976f1dbc3b68be50ec604340858bd5176e166c1bf873aa45f0ce41998aa502162eda916c7730ede2f1432e865f0eda17f41f683e1245a2b7405b8182a45b2f743b6877117c61dcc5f0876f17ca1d8c30183ed07ce16841c2873b245622dc1e4833706721e245968aa51116054434c806709762f2a915c3850b421c0c39d889f245322e445b52238a96153c5ea83f11795487e30383ed07d602d4078511d8ede1dc435285010d812f763b6877117c61dcc88e4bc58eda1dc45f1877317c226dc1f583e707b21834322863f178a2f7431c8637165a2f2c10e821500be)) (q (ReplayFast.packedGroup 6 0x1db464180df01f618ac67e478b8f161444557478b8ee21dbc3c5880f0a221b2417d80390ede1db41f6860707d600c407687d114e9203e288878b0ee21dbc1f583e10d920bec12f80870fff1dbc3b689fd00291e2e3b6876f187a02d453a80af13fa1e2c00a803900621f423c5c7710ede0bec3c547d181be1dbc3b686070c060fac1f3821d08762dbc61c8c3681c71dc43b780e30fa21444360861700291f4607180150f9b06a43e647cf8a6204c23e6c3e707c2068c17e92308f8710c41fa47af917e21e43e847918d42186235bc1a70466186225bc7910fb50ca63b9876f0c8a197a16ed15f0d310a4e218806c82e7037c3b8876d182618e459d40e38026037c3b987710ede1db430385fd0bee0fb41f583e107b2022404380ed01c6060c0b985e9096e298c55586652342197490890e10c1a184c32084a5050e0dd40f4923b02ee1bb41498199053e0b7404a8cc319960c1c67142dd81be1dc43b7876d15d62bb456f8acf15ca2b6c197837b073a18e433691608527037c3b8876d14e628f452a8639046307346a7417387c217f41f68089010e038c0c1860707d603b400980df0ee61dc43b7876d0bee0f6488e823107e21adc32f825f052606ac87086c30c1e1a8c20d859106ea05ac08f812b00d605dc3d782dd0c6e320c5de8a7315d62acc2d0838501f60ca42a8804702e50b7606f876d0ec629745708aa917e22ee40cc829f01f60b723d7c5f70bfa164430383eb07da03b43b68cd71b8a32b46e98ded01b215cc53746b78c0e17dc306863f0973129420c42938d6e0fac1f0865304be468430c90e10526188c313923b02ee12e4553854b9a9e37ac1838da08973037c3b8876d186a29cc61c8b6c846317f488e83e107da038c0c187710ede1db430185f707ce0f643648aaf07ee1b048d084310d461a9c0a8859106ea08c425c8c8318be29cc5b68ab30b420e142a680fd008a0cd40b944b987da0f9c301815101be1dbc3b687630a96154c19c84b914ea1ebc51e454b81be1dbc3b68763155a2a8455a854b066e1ebe31c922a8973037c3b7876d11122d8c5aa8b6f16761c4c07e8d048463037c3b8876d15d62b3c50e88891515038e3b8876f07d60f8428886c9155e0bec12f40df8ee61db430385fd07da0fac1f080e301be2ba40c184b9243e08c401a80ed086201aa118c3e101c617f41f6876d0ee6037c57481830ede3204288823118b91e2632087308973038c3b6877301be2ba41f085fd07da060c3b787710f161db43b980df15d20f8407185fd07da060c4fc83eb02220bec25c8039002a021c12f8aae89731dcc3b683e101c617f41f680df15d2060c08886070c0645220b9c19502821f340b9444f88a20fd2213c25f0cbd0b7e18e86ee852707040368071021e487206fc7730eda037c3c488b70ede32041c285a10ec61cea070c19502e5037e3b7876d0ee632041c2819501c61dc463f860707da0fac3e180df177603845588553067204fc09e803d01fa03c462e8a71008a011c5b48c31052606ac0e08b7501260a641f885e909721ffa149c3eb07ce0872091c6a521e1038644f80e30eda1dc43b98c7f0ec6181c1f683eb024631ac2a280e114e203c4419806116d20cdc66b87cf0e0103863b687710ee631fc0918c6b0a8a21cc3b78c810b420654071876305260cdc1978b6902ee0b7c08e8143162216fc2f780e101ba322a149c89f0eda1dcc06f8bbb0ee231fc0918c6b0a8a21cc3b78c810b42065407187630526050c37f86d102ee047458885bf0bde1f3c0708c8a8527206c0ca876f0eda1dcc64083850ec60a4c1e7887305be48741f683e70c06054406b876d0ee627e403680150eda1dc43b98c7f0a8a1dbc64085a1032a1d8c30385f7084e2c442df85ef097212cc2f48c57089e10c425044278ee61db408e8177073a057c60742df87da0f9c3018151243a1db43b8877318fe1514439876f190216840ca89f90ec6019c61884bd0bde47c42df8c751622058400a429381c61dcc3b689f905360a641498b6916ea2ecc8d0822f15ba050c45d41238eda1dcc40d876f19020e140ca877118fe1d8c08f812502462c440bb832f074a0f3c3b6877301be2eec071860707da0fac21380e30ee61db44fc829b05320a4c5b48b7517664684117801481bf206c3e1876f0eda1dcc6408385032a038c3b88c7f0ec6181c1f683eb066642dc55882df0a8a31ac08f8125162205dc1d283cf01da29c406d876d0ee61dc463f82df0a9e30c42a28c6b0f8642dc558833310361dbc6408385032a038c3b1811f024a2c440bb83a5079e0a6c06f8b6900ce322a16fc76d0ee61dc463f87c3216e2ac419982d3113e1ebc0ca89f90ec6180c1f683e70e060b7c07c810102a2487462e803d002a203c4198a7119762f8c0724cbb8ee61db425c84bd0bd20fc46184be381c61dcc3b683eb07c20f6414c829316ea2ecc117825f24860a02419c06100c62a9a407c3ed0eda1dcc3b88c7f0f8642dc55883330ede32043b1889f0dfe206c1c2819501c6181c1f587cf18d6047c0928b1102ee0e941e780db084d1f3e439876f0eda1dcc64085a1032a038c3b88c7f0ec6181c1f683eb0da205dc08e8b110b7e17bc06e842781da29c216fc76d0ee21dcc63f83330ec6227c37f87030f8642dc55882d317c60b7c3b787710d920fb41f3860302a200f436588731066) (q (ReplayFast.packedGroup 6 0x18ec61a4bbf8e36456c2704b8f8c7218ec5c74bbd8c1a1dcc3b78db51a9e00bc204882711561fcc580822496471dbc3b68b2516461c3c58e4b1f97622c7c31e8b8c971321bc42984e0970f162c2774ae38e8a2b8a5adc7710eda037c636863916b52e163b7876d1b421bec1ac8b89170e1c3c5c2858b1ba603dc88d48b38c22183c16847fb8ff61c6c40b88b2977710245dcc00d104e22ac3bb4bb38c1a1dcc3b7876d17122e1c3878b85089a19725c5c8ab23b12c9e3b98771164e2f7c5e3863917912dee3f487e310de22ac42987f309c2002c1154b2b8a36484a594c62d16852c9e3b9877116522cac31b8b2696eb187c5b7c83f0c22181c301911496db18845b4c83f0c220fac1f3911304352d266c583eb07b20f9c1f0918f169246425b3c71117ad2d5603f876f0eda2e845cf8b4d8e221c3c8a74ae78c0e17dc24f8ae71b420d645c14b3d969a2d3c31b8b3c96771dc43b68aa716d92c563a28674913f1dc43b6889e96231dcc3b88b9d173618dc5c54b03989619ac622489f913e2c0c36786cd16f52c0e3b68771113e05dc3688ba6960308fc32f487d915621f2576c3e707b20c942a5817695d745040ec4ae98c6e2d62572c3071b392b8688e8ddc95bf31943888c6695bb186c8708d1e95b731f45b3863d185d2b3e3b7817717821c3c5e140fb8e2a1c4c07d4ab38ee21dbc318863516d52ab65508c510e22313a554c62f18e12a863b7876d17ea2ff43878bfa94ab44746ef48899156107c4138404907f2aa430687730ede197c0438aa1107e22240448dc904da373455683eb07da181c04080ed07b20a1c039876d047e089c3f988ab104e2acc5678dcb0e8a2e8452a8ab5018a057c5814acf810e2a8441f88891b9209b455683eb07b20a1c3b987710c4a188c6e28d451b5a00ac2488405173618dc5ce4ab58eda03ec5d7871317112ace04485fd0bee2ac688e85909113021c0448a72907f18343b9876f0cbe2aa40408087087a29cc55080730c1e18343b9876f07d60f8411f825f0cba117c4449217107e210c44c886f100a1fe4113826d23ee37c2444c081010e0fac1f0825f047e2aa421e8a731542123c2458ab11be236e4134802b0c4637bc44490e11b452ac6247848b1aaa189c6dc4aad8c0e17dc53984a495570bfc0ec4a5fa1ba08a2525c66f0cda037a516ca4b14be032c5164a53955628cc0658a52955703140638b009543183c30687730ee21dbc1f583e10102197432f846d08be097c6b88aa11b0a123c90b883f1132213c5548d91223a1b049128d7709e247ec6764aa98c1e18343b7876d0e5e05943964aa18ee61dbc306865d08da29ca53ac4810cb929ce30686070bee297430f84a094e32e2c60d866b182d29be57e8a588f53035400690eb0f5129763b9876d07d60f6434586850c420a0235ac6b50c3128f63b5829d0c761a6250ec2ab01d922de339844721b62212453c5cb0ec122862e8853c913f2dfc8738ba48dab19c431c86d491130c1c1ac81d9106742f4112483189a60acc077481b89824732407c4c90b4a182a34bc76b0d2d1ffe26880ec8fb706740c147d3826e04cc018834502a11f4635684ee8f930e1439c47b58aae173c261860a8f6718fc34743c5830e15d41e287da8f63196c1fc478b8d4a457237ec6a90e5d1bee6f2826b1a9d14be89f81d68783188c1e045198c8a44221e0c6ab0a5d0cce23780850175050644988790f6903ee0a083e10f1617f41f680fb030602043ff414180621db43b7878b243a2ad43b88c8301be0fb430383eb078230dc02f8b6f11121bf207dc78b0ede1db43b88c8301be0fb430383eb01f6487455a814107820ccc61b80f100be29d44448b6e82831dbc3b6877119061e2c07d921d156a0ce457680df0ec600f40a087d1186d0cce3b6876f0f1603ec90e8ab5001e2bb41f6860707d60f0461b833324410f063b6876f0f16487455a877119060ce406f876307da181c1f587b10fa103ee3b6876f15da06543c587711906037c3b1911d01f630dc25d86370a9e374c3d9803d0fa210ac1e0832f067220c441c8be5156a231443c87d3114e049408e86fb18de2c5428c81868f67037c3b7876d0ee2320c31b83ed0c0e180c1f583e702a232b455a87b1808e1bf60778a7481f71db43b780fb177e2bb43c58771190627f406f83ed0c0e180c1f3814102a210ec55a80e306662fcc45d8b6f11121f1453a4333a23a1e2c3b8876f0eda17f42fb83f108de318436080fd0d4633ec6828cf70b2215cc63d41418ede1db43b88c8302820cdc19c8b6f00ce2ad20a0c431007a44743c5876f0eda1dc464180df0ec61bf455a8553101e18e45b7806514ea0a7c25f81410dfe1ec462083f118c203f467d833319e51ec60ca809501ca1ecc44887c7027d050606f84bf053e1dbc3b687711906154c0ca88a1114e228c43c87b10f9203940a0809501fa31041f88c60901f1dbc3b6877119061bf455a8553007a06543b18703114e21e43e4813e8dfb10c401e911d032a1dbc3b687711906037c3b1806300ce29d45b7829f097e18e46e98db5066637ac37e86a111421b0445183f10f62310404a80e486671dbc3b686030bee1b2c28d853d18dd03ee3b7876d15da1e2c3b88c8301be1d8c1f6860307ce0b4c19986c901f62ad40a8803d0fa230dc1f88a628fa312ec31b854f179503ee3b8876f0f16) (ReplayFast.packedGroup 6 0x14f44598c1516d22dbc61b42df8c1e18343b7876d07c20f641ba858f0e5908c6333818307b20f9c192883f0c22183c306876f0eda1d8c16f84210a9608c411e872f0d0223345b78b6917822c9c56d86d30b7a0e9c6438dbb1b4a1d3418088c3118a206457783fd15e20d4c38883cf053a2d12578c77117da2cba577cadb0ee21dbc5a88711166218e45fc48cd9b7a315c6f9423186e608c22a5cc1f1ab108c616f84210462199c0c183d907ce0c9430687730ede1d8c5b78b6917822c9c36985bd074e321c6f9874d119a21e43ec818718721dc458f8c31171e058c57742df8c0617dc29e818307b20f9c192823111661a0457892070ede2dbc5b48bc1186e0b7c6f6854b16cd2bc61b9835103062dbc5b482de91671dcc3b6889f0d1636ec6ac8deb090a00b4580456d81ee43d2118c66703060f641f38325107e184430687730eda09843458239047a0dcc5908b6f11662f042108b2704621b4c6ac44219b6a37ac28d8dd2846316f41d587630bee2c9c0e686d3190e36ec6ee874d1be6230c46688c510f221c43ec8187084208c440d8163226a2bc2118c771046110863b8876f0e1e15b45a28b6b084247c2590c35103062dbc16f88b387d60f9c10a821b038200c487942df87b20f9c19286030bee14f43b78bc1186e37b42a58b2b0e1e2f5a0c1c1830c3a2c8452d82df0a261ba44598b6906a22ca45a08b439a8212446aa4b418c1a17dc30384a7107e214c22e856b0c2200ac5a08d6b1b6a36c45bd81d503f2444c64f4b41805620fc30884911b0a375c6f28b7b03aa2cfe0fc911319612ca652d83d907d60a242fb8607094e1dcc3b88b9b173a2c6c31c8bbd1afd0b7e0c187710eda0b7a590c3d907d6060c30e828917f9214e1f68b591b71060e0c188530c5235646c5826907d60f6414087711bd62dd45b48b19963e2e3c590863716312c063b9877117462e9420486392271214e41f86110c1a0fac1ec8c0f03062d0c6f987711bd62dd45b4836d165108c65fa8b5f0c6e2d020c1c6030bee14f430687730ede0fac1ec8183050208c452d889f05fe214c59d8b6d183e01ec87d87e311561fcc580822690a7227c17f85f70c0e129c41f860f0c1a1dcc3b8876f0eda2e5c5d18ba70cd235546dc8dd70056076424587e91b9221bc22e88530ad62cfa52dca5b04d209c46c24a5ba44634e2118c1830c0617dc29e86110c1a29cc52e848516ea08c417f8b69168e2db460f8269005607643f188ab0fe6296c0e2826900f6433a52dc60d0ee61dbc52d865e983f350428d8d4896db35dc28d8d6a968f30dc6da8d4f182a2baa118cb7507d60f64140889f16da30545938b47046130566bf82691a9d2f9e2048b4fa1921fca52dc60d0ee61dbc1f583e104be11d432e43ed891e12446d6418394b6183441f86110c1e0fb42fe83e117fa2d3c5f3823b059e092417480150306049c0b34be78c2208b416181c8969f1844307836d05a12d0e307860d0ede1db4574c36f0e5d296e41f86110c1a296c1b6823a94b70fac1f383d917fa0a2410a86810cce098430185f70a7a20fc30687710ede17f4116920711660bfc5ba8c5d0ad6164422c8b3514b62ba45a18d411b6a36f468d8aa703ee1b34597871116d52d0e1f583e7042a1dc41fe851b1bbe374c6a48d2715b607dc31b8b4e95d30fac1f382150c1e1dc43b78ae91b6a353c6e9802d03b21fa44378853167f447c26d4a5b87d60f9c10a877114b62d0c28d8d411b6a2cfc68d4b4387d60f9c10a87711ba635246938b3f954e07dc5a14a5b8ee61dc43b7876d182a309460f8c2318422cfc5f38a5b096218e419b829d07420dec0cc916098bb20fc308816f024e005262bc51b1bbd2cee6dc851b1bad2ba63b88b3b18d22ba25acc48b1b912d1e3b88aa70d9e1b4c5ac42318ee21db462b8aa704622d1a62bc6cf0da630825ecc7451aaa368c6eb8dc9060e2f62628d0e10c3634ba627d0e117b7186c6964b638ee21db406f8c790c722d8a567cacf01f61dbc0bb8acf0e222f6a5ecc1770ee21dbc2b98bdb17b21c443669212980b1dcc3b780df18e61c446024c438886306622f83f496a32d4431d8c1898631dc46184c41881219cc43f8828987308b432f4b2996522b6a61bc77116522cea618cb23171e2c7a538c7730eda29c260ec76f0eda3124625870f1885300e3b7876d184a30743878c22980300bc8a890b495bf1dbc3b68adf01f6300c3878c0097c72f8c204487f913221fa5fec83f0c1a18445fe4bff8ee61db46f78dcb1bba12242b98bfe983743b42254b298c5618bc5944c178c7a314a5ffd0c517312b7e3b7876d15be2ffa5a1c6cd1685303e1448bfd86da08f25fdc8ab22792fd63b98771184e31c431e8b5c97e718ac6034b1f8ee61dc458f4781801a1e043f44bed8c722fb2575c02f15d52fae1ec83e7064a1dbc6f88d551bde368c6eb83070a3605dc5eb871117cb1c3c9094ae387b20f9c1928db91b7a36ec6a08ae31b292f8e4148bdf8e8a226443f8674979f1dcc5e74b038ee61db45818b96979f43d45e881769797098487a4bc9848608a25e3cbcf0d9e311a5accc6916b12cee3b98b3a97870c6409b4b2b9b4236d46f5854b1656374a5e0caa715d92b6e55387730ee22b6c3888b2f181618f45f54adb8ee61dc43b78ada96af20b42044b3b96ae31a460f4aa78ee21db406f8aa71676)))) (q (q (ReplayFast.packedGroup 6 0xf3c411882095bf0b041158807a316201a550c4df14e7117c92344a98a3615cc254800700122336225889fa3061382254c51b0ae612a400591308953146c2b990d4894703dc88b428b895217d42514285850a0f54145482789122a82297c02f0a5d1d3607b84dc86a7372c28d8dc0846319141188db50c362c82118c1830ee21db41a982310d5643da118c3530462060c3b8876f0eda1cc43a6864f0d521bf439686ed0dd60d442b582ff0a260c8c69e92131a911d361a981830e9a0c8c08d474d8bee181c58084a706a61cc41188d551aba34f46a480f7005a1244043874d0a2644c42b5857322de35123a6c1830ee21db435086ea8e63060c572435386a6227c39843538e62194404583531602209c22e88cd0b1e1d346f848cd86a608c46ae87310ca2069c0c191da904f17dc5808607094d1d3624888cc8e630d4c58081a70306181c2fb849f0e62214c3a68ded1b9a00b456f474d8c9e29ca398cae704620d4c5a88607160217dc24f81a70ede1db4301853d10a62334327808706e61cc411e856b16321d346f58dcb00fa00b44134b1983c60052413c8270895233630185f70a7a1dcc3b88df31bda23343a68c471606311431c81db16952b9e1a98b01034e060c6f8864f14e62c046f7864f15ce368c3b7876d1676375c07b802d10a644c42b58b1896a3181c58085f7093e069c0c1860307ce0f646aa8d591a8a3574244864f15ce0c943a6853d14e71abc30c474d94e61dc43b6874c968f00dc5e14b45805a43521a9d11d06a5210e38d918110852d0e0d386b306da0c641684b41834e1914127823a913f19440458b010c0e17dc44f4af197e6301256fc827242e117c8fa48278ee61dc441e88ab104e1014318862d18a510860d38af086a719141a98adf006e1084595c08b24792c36016849122612b7e30185f70a7a08c41f583e71a9e35642a5874516b6442410a442186a6180c2fb853d0e1a2c040d387710eda181c2fe83eb07ce127c2c88adf0842021c58687450a36037c6e0848918b2442431c8b5322260872586cddd1b9612242b9802d00fa44cc5864adf8c0e2c042fb849f10a630721a9cb2b0c0617dc29e8231160235546d18def06a62cfc56f477f8efe0032597c037026d2b7e6eb80f70e1a1dc43b685fd0bee16446e48adf0ae60d446318c670d9e43fa595cb2b167a2cba59fc08b034e15b259ec1a7006e486a597c6030bee14f411883eb07ce353c6ac854b0e8a2d6c870821496572c04594cc4f1bc92c7e31d8b2e8dc704bc3718130955b09c457546fd8ede1db437e42318c8a2ba41184aa1954203ec5564ae983062c7a572c6ad0ee21db45744ae381be1dcc3b78ae2955b1dbc3b68aac846319141184ae397ee1c4462a489f894e22ca118c2310306069c35286188de7368c1838dee8463191411881cb1602069c1f583d9010e0a2411e423183962c041f583d906da0a240e58b0106e6180c2fb853d15c62fac043835104621bcc8b7856b02c62cac24881cb15c6180c2fb853d17d61bcc1ec83e7064a0fac09b803104e2086c41f46f383061dcc30386f28463072c30185f70a7a2b8c5f5802f07b20f9c1928607093e08c46ef8da71be60c1c07b8bce846317f42fb859103962fac1ec83e7064a2ffc5ec889f02ee292c5728230964f03640684b21a212346a58fc1a70f212c661b98730961b1014211911319692b9628d8ae49603060c325876d0ee61a1430385f722021282578c1830c312bbe8ba81d88f5b21bc3d64ae9863a1bb2573c76f0eda1ac457447eb8fd6112c40b884494d32c340618a6894e71dc43b68a7321c605da539c6cd0da62f4a3bdc77b001929762378458830744740c148c383f2075a459c58b08b9226e441889a915f220c457483f8ee61dc458d8b9d0c722e6a0c1c183107e184455247e3806a00523b1c03300291d365e38c4a8307060c41f86110adb00dc00a4353967637ba16fc0c7019628c2118c7710ede1db46258c4718922c0c6f78da31bae37c43678be48307183c30687710ede1db430385f707d60f640c182310c3a129c144835314b615b4397835105be214c5b78b6916522c442898db51a9e36846e986ef005a03dc17f90f48adb08c430e835314b60f641f5828903060f841ba8b6f16d21d8c6f68d7f170a2b9a1a9c76d0ee208c43a685130dde0bfc41f860d07b20fac30e82890c2208f41a8818316de2da41a987631b6a353c6d08dd3005a15b21a9c23103062da45b7876d0ee21d3428986ef05fe20fc30683d907d618741448611047a0d441a9802b04e2368c6eb8de501ee0b0440188ab0fc62cfc0eb474d907e18341ec83eb046218741448611047a0dcc1ec83eb0462187414485f70c0e129c0c1876f0eda2dbc5b4874d0ec636d46f28ded1b42374c24880f717422e7c38784e1109a00b45fd47638ee22c623a6c83f0c1a0f641f5861d0512184411e823906a609c43a68de50dd230da1a9c3d907d60a242fb8607094e1dcc3b88d551a9e2d0c5388aa706a619ac60b474d8bee181c30e84a7107e18341388de5164e07341a98853018e032c22c845d166a058c50f43538ee61dc459e42318c52060c1ec83e7064a180c2fb853d0c1e18343b7876d07d608c41408a7314ba0b7c3978353119a152c3408269113e2ecc1ac8da48d032db46c54353830608c41f583d905020f9c19286030bee) (ReplayFast.packedGroup 6 0x18ac62c4b3784da2e72571cb370ee619ac38789dd15c6482c6264b9d8c0e447c2fb8b21093e1dcc3b88b9b173a18ac6da4b838ede2e7c3b68ba113161c443878b8324162e626dac607223e17dc590849f131608c40c1917496232c84303911f0bee127c1188183083e36d424491631622262c8bacd7f16aa37b48b7c64123b5458e118916304da35fa6dacdb522c7181c88f85f71642127c629516194961dcc3b8876d176219a45da4c538ee61dc431686311762292c62951498c8222e289fc64314bb021452e4b8d806607a2538c7730eda29c45258b8d0cd22e4289ec077044d21ee03b835910f544e60148bb8a24b32c46f281f91aa932568928cad03ee3252892c1f503fa353a88fc1830ee61db431f8686a23718fc34251178c861162884c6830ec144061528be101d943fe00780ed01d60abc03750f7807607b287ac285050e00ec15181eaa1e7019c1a48150a1e310bc1fb50eb8d5e16342764bb997721012873c3b521c70cfc1924bbd84c22ef286ac489088d434e0e281c7047e0b4c65d41d384d6074a867c55b02a136c607b8db0a18b48a48e450bfa28e08a228ac7a10ef50c0e28a830298ff163463f50b7834618625ffc23f17fd42be1c782a107dd37be30f841899ab335466983ee9b7b1a8c35f87329b77451c113480783de201a6d8c3070579074e07b830703a61f943f390c721de089c5b382bc9b3b117c3e14d958862086a1b0c53d02610b9635882e506c1201e0e381c505a608fc15e8807044d35ae0798e969a930b4c0e34d4185d6071a5adc02d16b5322e8648c8a9a73146c62a4d0581ea2fce0138bf29a0313c426f4cfb85d60b3267bc0f701ea3c7a633cc67108933ce17f82c099db1e1c4434ce3a1de1dfa665c49718c5330e399872f0772229a5adc48b16b532ee1148cb5900e0afa64fc45f07f1139e273851307ee322e20f8c5496b72d6c2024c878ad6117c8724c838a020fda1e2c5b9078917be41b85ee8b0307dc70245798af216043054c818a020fe263fc6af09dd2e965d284e098fb0b4c15e4c7b89121de485c4c75883e0fca639c44b2306137a638c7430db131be32391da82ff05a40ce817f0c152f568638bd498db1eb43fc4c6b90a21372634c3771041319e3c3822698cb10c41fb4c63885a1062630c26d044d317e244840098bb1f641e74c5784d200ac0ec4309a17e089a181c3090606208262ac02f080d312e07a8e9098930fdc1fa85550b52182a623c14300dd3116192833f026130e620f8c3789e20fda618c4f109b9309636b863d03ad308e1a8914a98430d4417f82d0983f1ac40d4864722f530762b58448983309a41134c1789e2136a60ac423080d303e07a8f4697ff07bc0e24bfd805a122c869844697f7490c10482f703d207ac1da83ee97f30fd41fc841f09e2101c896874c97ef00943c14bf58f06202415e4bf380321e121b0c361059d2f963108647034a476a1b2c36517c92fb61788207038d2fae15e80ff0e992f961b583ee97bb159c08b4bd985ea07225ebc5b107321f6a5eac35104512f4e9148738979f188413b820503d111fe23f83f8978f191c31081a522492f0e06c80a097830bb45b54bbd85fe07b25d9c2ff24312e9e289848508392e968c190e497471e8c3fc4b978aaa0fda5c7c02501b2005c3bd87a101412e2e3588b8586320b425bdc31924312dd6323861f11712dbe1758b6a96db00e40d18be096d71ac41b882ce96d308a415f8b67847e0b4c0e44b5b888e2d6620f8c18918b2e2c3bb4891805a224245cc1a323b522ce040817902d922ae218803500d5228e35882d0913300e45f0489189161022441c06301dd21e636c84e10e8615ac39a43c583260f1243bc19523dd1ade0c186b690eb47748e54873811222ca340c2310d0121be0d491128f931d9c3e4483986864652381c7690e051c063b4870082eb06540ba47498eca1d223a5c7650e951d1e3b287468dff1da437f40e583320392349c76b0d251a663b58698827b065c09e413f832e04fa39dc7670e751ce63b387388d2b1dac34a481790f220e23ecc8790fb11e1640b87849017205c40547c1902e1f023cec8170f391efe43787be8f4721bc3d1479b90de1e6a423c891108d218e4518862906b228c41a48679172219a40ac8b91029219646288648f7b220c3de47a191321e823cbc8ab0f2d17be43b85ee90e321d42f7481f90e617ba40ec8710bdd0f3e40f83ce8eeb20741e7400d8eea00323c2c78500191dde3bb800c947b1dcc0c1876d0d09061e0c98186897712ec51e481b8b92206a453c76d114d2d4e3b891a4943b068450e47ff83421ffa5a8c76b17a92d2e01c8d009683060c91c4315834a0c5259bca4b166d03c60d080f081d7068407540e9834203a2077c1a101dd03b60d080ec846f069c11b469f8ee61a7a59dc76b215d05460cf815083cf06940f341e9834a07a2590c64322010b460d482d083d706940f541ed834a07b23b0c76d0ec11c2e3b8870a838b068c0e241c38346070a0e4c1a303910b360d482cc859706a416542c983520b22167c1a9059d08ee0d3823a847b069c11e4239834e08e23afc76d0ebd1d763b6875c8eb71db43ad4b1981062d02418c1a11061046e0c1811a9603022c8b74ae78c422f72572c03124651fbe45187ee90f70b04403822890430f3c2f7887b1041206640c83ce9047)) (q (ReplayFast.packedGroup 6 0x70434645e98df60f6452d83c105fe05dc2a5818310a6186432083e106ea447c3b8876f0eda17f42fb8d851b460d642f48c1318221c3c5588c068bd30d646e4876d0bfa17dc88e85911bae15cc90a86cd18110f060bb805f0a96060c42986190c820f841ec86fb06ea447c2fe85f721ee0f043798ab1159d0f0652d817707821b2c02f854b0306214c30c864107c20f6437d83750ee21db43a280df16922c941358d3d0c560d64609417794b61b2c1e086fb00be152c0c188530c32190488f87730ee21dbc6f88da71b9a364403f85e921ee2e3c6ae817704d61b04361911d155e2dfc5be8c3b0c72074a2f4ca5b00be152c0c188530c32190437d911f1be21b2c1f383d905fe0c94554911d007637346c88da70306181c2fb8ddf01ee12942f4841d0a2629d2554c48f1b99296e02f854b0306214c30c864114b62d046f945e98ee21dbc40485e894eb436c886879d14e6137252dca5b1b161bec6d283590782152c0c188530c3219041f083d906ea29d426a8ae094eb372c3b885fd0bee16446ee857315e1296e02f854b168117a688c82bc8783017c2a5818310a6186432086fb0ee21db46e28da11afe37b42f48deb078248fc3758dd305fe144c91645e980be37b488f8de50a96060c3b987710ede1b2c3a2803915da07a42f486c10d86117c61d81c10cc91bee02f854b0306214c30c8641223e1dc43b685fd0bee296c87b86ed14ea37946e28d7f1bd637b437d8745219a16446e98573175d29d602f818314b643dc3b8876d0a961bb442986190c822ad453a8d8b1ab209ac6ac8df30bfa17dc1f583e7223a43842c88aa91a5d29d655a805f0306296c87b854b10a6186432083eb07ce29d459287451aba4384699821503ee43643678b1694eb296c55a818300be43dc53a4ab5a23e313a52dc05f0a962d0452d4aa9842a07dc59146338ee61dc43198aa894b7447c594854b0306214c30c864115ba1dc43b785fd0bee296c5aa8d7f1bda1b04361911d05da01fc3a284f1058616446e98cfd156a15cc07a8a4b18e52d5656e861b0ee21dbc3b685fd0bee1b0c88e90e1058616446938d330ae61d14602862b18f12b7656e8dc494b731446f545e99bda1d142f4848101c51e7603f84468a97017c353879d24761a8435286a316aa152c3b9876f0c26197c32e911f08da120452d803901c5296e2fe85f70b222abc5c0866b0ee60fac1f38b8f0e8a35646e5826b039a15cc52d8b5d049608525c0c7730c0e17dc2528bd08f3b060c02f803b03d21dcc3b786130cbe197488f877108da1e725aac76f0ee6184c32e805f08da060c5aa803b03d2197c88f87710f3b1e740c186070bee12e25aac76f0ee6184c32e805f16aa1a8c5c083c100be1db42fe85f708da16445d78bcd164b1dc43b68bb501be0fac1f38b2497031dc43b68b55176a037c02f83eb07ce1a9c5768b258c7218dc5928d9517212d563518b5496ef021c1b9823c96ab1a9c02f923b0a96017c3b987710ede2ea429d853117422dfc5be8b810cd22e0c5bc840b16aa2dda5d4c05f00721dbc3b986130cba447c0c186070bee107423684a49743152c3b787730c26197402f85fd0bee14ec2988aaf171e1d145c1846d1b9616442b98bac971f35746f983071b4d2e0e2a5876f0ee6184c32e87710bfa17dc3a2870f08da16446f58bab0c562ea25aac6371bd92c4603a8bc295c701d45c74aaf9bba1d146ef4a7587d60f9c1f083d914e309c4136918e94b736443a28d8a94b30db411e454ba23e152c5908dc88de7355417f87710eda1bcc29d86ee8a9710f488f87730ede184c32f865d00be060c3b886070bee12942a5803b03d210643cec3f10d9210c445d454b80be00e488f876f0ee6184c32e865f166a181c21e85f7094a017c0c183eb07ce10643ce8cdf0a9610c428c8cb10436449452d80d914711e763b9876f0c2629d22a5cbdb1bc90fb63ce882e80bf2c84303911f0bee127c11881830ee61dc43b783eb07c2214c2a58dc51b5a35c46e4805f19a201dc1f6865f047e097c52c8b371a8a09ac01782270fe642ec0ea86330c5e2ec252ccdad1b8a181c3018ca30876108c53843ed964208c4429854b223e37246e286070bee127c1f68c5314e10fb61f68653107f0fc455743ed964208c4429854b0c2635c402f8cd100ee447c6e48dc51b5a181c2fb849f03061dcc3b8876f0eda180c332823f07ea107c21d83ed171a3514135802f107e089c8b087f3219242ec20381d90a261b443758dca87db1dcc3b786652342298a02fd11f164208c4429854b1b9235c46e286070bee127c3b9876f090219741fa86411b9a0fb4136883f00be2e0a429c7730ede185453a84268a97447c2a58de50462181c2fb8b21093e060c4298a5915c62e3452d883e95c7447c59088530462361430385f7093e2b8c6f88b551622296a5cec45f0cc92c461048bda9607223c4654a599bca36e4303860307d610ec65880ef07ea108c2408a5901b2337a571c18322dd152e247854a884f1dcc3b783eb07c2068c30a84268a97181c301911f0bee2c8424f8b1114e210ec11881830ee61dbc1f583e1173a2b8c320865d0cbe120412f81a30c321abc354853d16061a04135854b166f08245c64ae3973a181c301911f0bee2c8424f8b1114e210ec1188183166e2b8c5c68a5a95c736446bf8a710ee21db402f8ae301be) (q (ReplayFast.packedGroup 6 0xf9e0bc811887c31d145df43d98112162c22d43c198da03521a9c08b04750a4e045823c8463107c116c48b005a451490b41838076106a08dc249038903ee019820900dd037e0d3919880bf06541c0809b235900fe3b9876f00be2c8401f841f01be371408d86450842373432f822d01f62a9c5598adb0e222c7a08dcb2101be046c6e686a3030507761838aea8307037c590811b1b9a19040c188530c31046e3868b2101be35c46e2803f0ee61dc41f083d915ba18c43168d9906ea0d6460540df83ba046c06f805f06a642cc31f818323b60f046c841dd82360d4c01f87730ee20fac1f3851915ce085431a86310c5a2d9208dc11b04620d4c06f8d7f15ce353c015851907d60f9c10a8d2b00fa18fc242805f04c21dcc3b792110cbe117c59a81dd107a42ec0ea8c95006a0a4a06fc3530c7e046c118848500be09843b9876f2422037c32f442780fe45343ce43538236181c1188b210bee1292194c1f703a908c601f841f00be060c3878427083105de10481c48237017c1f583d90462046a06fc23f08be18ca01fc0df16421dc43b78dc5223a374c01f8d7f0652184c31f86410d8237946f684f10a2215cc67e817701ea4482194cb2101be371401f8d7f00fe214c88e8dd300be09840c187730ede21b432e91db047e117c6f682270ae6437201fc0df223a374c5908dc50306069c11886450a3247d4194861923b634ac22f8481047e1a9c6f68cd71b420d4c2b98079003e03dc2188603089232b4169883b108a1e7c3ee8785014200fc0df411b82361f320eecb21088e371207dc51904622c8402f81830c0e17dc1f583e7042a087457381dd086212e206fc0fb0c8a2ba406f40fb81f6037a0edc1db050117a60d49158824701fc8a7411b9642181c2fb84a081f72c8402f81830ee21dbc3b683eb07c20f64350811b0dd61b0427881230c7e190414181db172a0dd42f480fb1b4e490452a45e98bfa17dc271859082471dc43b786a10d8213c4361811b1642017c13081830ee617f42fb812310da197422f87310bd2194c3fd856b0b221bf41a886b72482366403f914d21c91ade59086b71b811fee3b8876f0d421b0427881830eda0f841ec872d06ea03ec6ef92411b4d194e0e090ac8bd31dc43b786a10d8213c40c18d772482358a06fc05f0ee21dbc3b685e90ca6037c32087fb0d4621b4397872d0d821b0c1a8822d0ad613c416983711ac6209e07b910e8ff701fc10f864100be09843b9876f07d60f6432f865d047e117c11387f921b61e7424287cd8e1e0a1a06fc5e901be017c13087730ede1f3431f870f090a21b432e823f08be1fec6c8863380fe18ca3e6c0df0f9a36443fdc5190c3634ca3e6c05f07d60f6410f82868ca7037c3298a548e1f060c3b9876d2235194e2f486530d6f190402f82610ee61dbc3b686a310da1974397872d047e08b422f856b1aee439403f8c668ca719048ff41238306048c3e686188c570dcc58c45e981be2c846e684218c821dcc3b7865f0cba1204210417383de352206fc3e107b21c3406f8173043e18ac1ba821f10a6017c1f583d90bd2194c90882868ca7060c32986a70c311a0631f86188c67319c223462b843e186c3868b210c0e17f42fb911d0bd2164407d86030382468445d8d1f090210c4908849f1a36209c69646038ee21dbc53183f10d9117a63b9876f107e1992117c6b305a103ee30180fa82e7037c02f85e9034e08c4322886d045e103c00a8a3d084d03ee0b980fb16c5180e3b987710ede180c07d870f181a304431c8b388c071dbc60286030c722d843888b328c071dc43b78c770e22301a2f4c05f07d60f6414383c1a422117c3b6863f03061dcc342848510da2c846b8870d00be1dc43b785fd0bee0fac1f383e107b242cc30c92170d4e1a94420919106ea16446bb910b01ee15cc26f8633180a13c430d862b0d92343c0e08b5e86a71c34590805f03061dbc3b685fd0bee069c32283290c3208b4352859106a603ec1e043538ede1db45f48c2d0e2230aa06fc353223a186c06f86030e1a2c842fe85f70b221a042b985e88d031dcc3b88c290c56309a2f4c70d00be09840c1876f0eda0f841ec8d270a3243848fe83751aee10645f88bef090a17a2301c70d16421dbc3b685fd0bee0f841ec8add1a3e447428c859106ea2fa41e0cbf10e1e2fba1a9c70d1642180c2fe85f706a6037c590868100be098403f822b0ff2436c1e086b715c215cc22540df8ee21dbc3b680df0c5630cc3888c3481bf1dcc3b780df0e2230ba1e0cb2100be09843b9876f0ff618ac06f83c1185d1fee590805f04c21dc43b7876d186630d41e0c70f0e8a0f048724353a23a164429e8c0306a636b2340c70d0c0617f42fb911d0b2214f43408c028d6f2c846e581830ee61db4242911b21f1152e3fd822a884f0fac1ec803b051110860c1876f0eda0fac1f086a311721cbc35b825e80bf108402f86430a96060c3b9876f0c32197423a84268843017c321854b08411df6138802b03a91bee01a841a80bf152c0c1805f034e191430c46f38c8a093c04182388d1b264c334898e82ef01fc3b9876f218e44a422590e5149605da2f4c07f169905de0bb82268783117c3be4177847e2e72071d0df0ff1017e02f818307ce0f6437d8a5b0d9605dc1e08325007607a42f487450a96017c3b987710ede1b0436180e31876) (ReplayFast.packedGroup 6 0x123c13686329be31b7438547d1811a0392373c6ad05a21b9c3e8487190e237b6431851c8eeb1e343ba4deb863648626f2c46f1812297262fcdc5005e20bc202477989120fdc1fc841f08be1de462f4d4b877a19fc14486250ec10d7e1af82ce983301ec60c4ac1832a06640c98a0f00c62b02087c345021e32ae2b081509923352c65581f71921352e0fa81fd1a95377e13686729bbb01bc0774bc38ca22f0a6ebc0b7180d374e15580f09b9b141c286860a9b9711b422d4dc981ee48326e2c02f0f09370601484089b73106c261841c9b6b287426384d30d150f061e0822a9b5b116c260845c9b4f1904351873d0e651bee21886fa9b4b00946d1c48f183536861b683529b3317643ae4c278b4a0fdc2648c269aff21cc2c5861309dd3576167833b05a1302e3228c0a96fb0ebc0e48b7d038d3566324845c9a7b137c8ad87188f972bb42e4845a88a31a8c327873d0e661cbc06f83bd0cfe229a210c0730bfe06740cd85f91a7a135421085911aba1f2c1b981668843356469e856b08a212146bf84f1089a002c00383f5083e1014210882a9aff46ec2284d599afe36640398d59007647026ccc451089a36626bfc451089a35fc0d0819d00e602ec6ac4d7f88a211340398d991afe2d94303c3e503360f5c0cf8039025e181c0984d998342067403980ba9b2b1d3c904445180e611446c8c46d08b1362e17f81329b0b188413d868888a306840ce80730ca2114405d8d7f80ea01ec6634d77825e04cc01c853c9ae3066c0cf8037064604ba6acc075199934f66ae8d3d00ea35626b1c41f00d535762cd8d3c9ab30f941ef83e907ae162c66a4d558342067405c4d3d9a7a353e03e807b1add34f60d0807d00ea34f46674d45834234f62408b8e9a6706840ce80ba9a5b06a45f047cb9a5a1f2a697c2db057d1f3e0cd819f0f9d34b603f8077199d1f2e66380791add166e0d0819d0665038607081870b361f2a694c1f91a51322667182c080e306840cf81ef008a01c464447258e4a1d7a695c33f03d531262638c489a4f0d0c19d81ea9a3f096c0e445a782ce169c3ed4d1b80d201bc2688a1c9a1f00b42458bba99fb0cec0e34cdf853e12fc34b4cd78aae14f2668c3390dfd32c60188136995b00ac0128e3a994711bc1fa42e78c2618340f681eb059a0b441d882a306860b9c1f74c958aba155420d4c798be217ec252425984b2094c1f7425184a2095c1f747eda4521fb263bcbef0d3e134c03647b18f621b22639c6252335319e01b831f03d931663108033041205dc59b8bcf038e09fc07d803e98a713440774c518b92129a627c47504b602f2626c829080903ee01980fb068a071a07dc0690ffe03ea124c249091e12448234249a0ae122c826411b849208e411d8ab30235312615280ec9877172c393875c986b19441de83b3052530ce2b1855f8abe0fda617c651076a0ebc1494c2d877a2ec2615c5d518530ee43ae4c278b8e182c609c557172d30261fc845b07ea15742e485a30986182a5f8c65117862c0420c841d173b171c5ce411b8492046c5f88c09039130462b98c729817003c11d8239038a07246018387181530261c38c08981b192c11c4c0b8762302615183ee980f16bc3ed4c058b5a1f6a601c1c9068607125fdc211038d2fc6124811b0686072259cc03b16712fbe267869e97d308245edc1c5071e071a5e8c53b02692f3601d841c9787022c22c4bbf8ae613825dac5d50ebd2ec62ea9108975f0d240974bad8c4e43da1cbc39707dd2eae11e838904712ea613982b1055a07a400782389743192c310868e973b155c4074b95891e112a440c89b11012dfe313803b03d22dfc11e4b9186463e825c7c24f0bed2e0e235842f0c152e0604586510c4e00ec14981e916ff08e41d78b7d867a2dda1a9c65106a52dde154838907dd1f063e0885496c706840cf803316c517f60cd819f0bf92d960cd819d06da059a5b1c20900d12d860ce819f230d2b763118adc96bf215426e4b5d80f61e125aac19b033a059a5a6cd130c36367a5a4c19d033e04525a0c6bf07f12ce63138418966b1834331865f09961a7a599c27b0c4208f400781ec965300c45f04b258b9e182a591c6b1059d2c862ac870a963f14cc35584ea962f168404d81750f5e1ce2578c5d107721b9c3ae4aed88da445a569c567069a0542520cad3012a026c5204ad395a6025c50a4ae98aae159409a4ae78d4e0b9c1654ae18302044a56ec0390a76107256dc14f087201aa567c6a922d92ad624083f49567020c11c83b104752ac62d285a909d92abe05f80bb055603ba01fc03f215d2aa601f8bfa954f00fc624417f807e05fa2bcc03f0af10d9601f8364901f00fc40747b5807e1ed253ac03f23a1298e01f91d6907300fc41c4a5b807e478a52ac03f2379182e01f860a87df00fc1f744018a361002525c69f054e28f61238238917700b420248b98ad6121422e48118fb22042436c1a722f108965ff822490a707bc0e3483f834e486a410c5c5075a47923fdc5c5075a20823eec6a901bd1f36406874a8ee716340b44771a48e137a3b7c0c5018618ca3b6c6150c2e1cc639681630e5d1c3e327837304751bf620286b796b21e72329c50307f118c63278b768c0f14ec1924603810e05ba2fec319025d17de04180bc8a3300ec0f544b9810205e405f4421a216137a1f5c07b01a1))))) (q (q (q (ReplayFast.packedGroup 6 0x4b2e0c2816ea593161c22e52c784f618840f44c73834a31ca962c26915bd09d613a83eea5871a8c320914ea5830be408b5281834e4a0295fc73d0e59046e041811aa57b068c8c9529f834e4a7a8d1c73d23454aee1838c56a5731cf432f52b785e22fea95ac13902654aa6415882f21de450c6d892a9224d4ace01784dd225a101a958c6a3250d491e3269246a43b193490e52af8c4a1f72956c51b1066137442688552176202c9548db0a55700bc1358224a1fb065487e52a985a60ae40e392a783de441287ec197020920ce28d90fd224d089641982d3057e200c40290bb218e08940ea4833838e07240f7823f10660752952c6450c863e2a951c0791d914a8632490cca53f1a848bb52578d421c6687788af057e495c38c50dd8d42437294ec7e90ef94a6e39e865ca53301f403a8ed8849b1914126836304754a5e15780ee8eb717443ad527d8c8649f294ac60f0e7a369c3978b3507aa229a949c24f163242b423a87230cc54a4619e8324a51f0efc3b0528d80de01ac1578214a51708fc33052898f0243ea92fc73d24be369a943c73d0d8d4a1618390faa50700ac5ae47218e42198a461c02711854a0632287908f83092c0e2474d8f821d32400c801057949fe136822aa4fb124c24c860b08e215f422d520181ae480293dc07f06b2322293cc66f0e3549de2b983590245217e42f851ea3ff0bfc43e91fea4eb01fc225525580560d6403d9254a4e715cc6d2c07d1b4949c63f481d6a4df17443af521380f6484a91ed23d0dd52cde5b18b36a4db09440e4526b8d423e0a934c27b0c962dfa25bc4b7119d498e13587830fd21fe4931519b8c9a466a160c2c104c20d441495267890a2b72932c26b24c7089c5ff81d4a2d31ac48b440df8d62037a59bcbe9166e08240bb81eb038e0a841da8d2707dd4986693803ea4bf1cb492ec3b30ec1496e17b81c8a4b3193c3239030a4af1cdc16986c6846f08fc11b524d83ee00ac92652138056484a341c3bd0d062ed28d8c30f236149568a3914aa4a709c406a4bcb8de62f2c58c525181ce0fba927c2ff17592f163808bc50851120e23d8482830306041f7524d8f021df2925c48f20f549261348328a48f163c22d431184e60c42920c0771db10c4613c8310a4271e0c9094dbb84da36ea5e5c351179548fe1da8280a42b1fa4404921503b145d68ba81d8a47b1bc41dc8bb48a4b149420d523b83f207525a2c48b168948e61ac822aa28b06540cb8102888f45142235233908a43528ffd1ff0de920063db8800a46301a43ff806ea437107c90d522f96760804916c7f1112948ae03a8782a44f09ec88e5225a46a075a911d13b019d45fe016917f0809488613081d4a43f42ec882521d8b1e117290dc0d700d948568ba82c0a4271fe460c521184da31062488c40a413146c897520784c218c28ffc7430ce944be89784dca3fb15ac90951fb8a36101a8fbc1ef00d147d60f481ed067a08728f8cf9d03f23dda8f7c32303d50dbe1b7823aa3cb0a941f751e384f607b28eec51b0811120e241860aa3b3144c5e651d7883e121459c4469810a11a4305849308b1474615682b301794736332883101791fee0c987faa3970c7490c50fda1fa13728e0c3b5007d46fe29a84a488e70ebc1f7446988d211ca8dec43300d546ee1d783b117592c9622e8dad16492ebe01b830f175e07aa188c3ef062246c610681eaa35f00cc5f051ad833e067408951a5854a03ba8d0c389018146660be83eea32f0ef43af425d894217242e7821884ab097412a83eea32b0c64166519186360b32029c13900a522e620488b909c1462e2b58218a30f0db416751818a7645e601c841aa2eb0d44130823ca24b44b4202447388e6182a887c2a70501343e42884de96b701f45ad47fb8eca1fea16ec19905b9208603e8d0e878301ec1e0459f8326208202fc59f00bd2aa60198aa882ff02040bf50f9833243e26f2c0851bc903ee10480fa98b32d8c62c4b83885a2e0a5bfcb7f17593026604845897fb01f45fe4cfd8982449214ac295221d08ce1c48232962f0cf467e47cb88da1f2a52fc07f14bd2c4600b8b10959f191c567438387062c5a5c0cb8117591ebe25f87ae9b97190c6e5516d8a220fda10cc6b309dd085e10c83e3042d32b60168cac9b0b192c6c24d958c8e3652605c24b181533462a98cd0989f02146274b338c962cca5d0c27b1741458e01781d48c070db43014a59810e29623e4c5a10f9145663289158a23b00dc88e4dd7872a375a3e7c0390f9d2f363138bcc9b330efc6cc41838c4e060a5b2c08716c91c3e043870e98770ecc61d42938ca20a4a879c56521e5458635982cea2a7068c8a9515b898e03b28acc08b08b5453e0d29196a29b11b43e1512589860fd2556c49115594486007814302be04ba88fc87f0fc94476312832303d9446e356831d0599153e2a786370e0144661508280a22f096c0e2510f8cda1a5a0edc2a3076a076a884c60d08ca0fd4261845884671cac1198374a1f30de414c882285bb0a7c25f82dca1ef1a8485950e1810a116a86fc51b17f14376312861897631ccc3c486a9176143668638c189613066c0ce816a94cf06840cd8b0914ce030c5cc50cd8c3a1e42859c61d0d011ebe14f869482eb1ebc0ba50af8e8a1b62856c643010a11d422d4d2f81e634ba44fc89f0891077628d81dc9be7) (ReplayFast.packedGroup 6 0x1c4c2ba8865116a1ce258fc03101022b8419f8b1f16fa05f40c880e714b60fbc1da819300b20204594893f044224e25bec193126e2ca258fc199032602c446a8b2895c306640c988d5002924fe49f8014959706b41348d06957f08845484a8b80d20cf40564801806201a23e2c33b17f5016602c87bf806220fa3c5c4d326191c4610781c481570da411e40598332064c02c8d73006202ac2788711024a04741fb841f00c62b0446a8a31002a135c0ad8a328e2301646b980ab09e200c40cb81950332064c17f8711022e0b4c17d82ed1a16357c07b82bd10121e8c3c588f9140200544008073198a007c64f809e8f171c4405584f1022a45b41fc843708721e2a388c0591ae602ac2788197032a06441fb83f9086e10e4388812b0f162a1426b8a870b9a203a3c5c1910b5e062c3054711832e06540cc819314ee28042d780b31bae019499681c5151e2a3454981ad1a1514560158a8924e102ae05582eb9a1602be30d8d78815701646b98197032a064417f81811abe03dc05582d305f60af40578ce8815701646b981910302357c07b80ab162e068c662878b006206540cc924303920c9411f83b5076e0ee400a807305d633a400e90fd013a1e843dd42eb9a6a02ac3c58031032e064c0a187bf152236d41388d8083031a9c1758b7c815702ac6af81a9165102ae02c8d730062065c0ca819103320bfc07b80ab061e0c7c3e28d0b0e2233a40a1851500d227fc10581808f8b082412881c4815701646b980f7006206540cc819305fe34d43e28143023a33a43888d0b034600540159327014e02ac50747c58f1634d402c8d7301ee0adc01882ff0f7e2a2c67487110056342c0d187c5264d2a2e018878b056e1efc40083b7064a0bcc8f04801832e06540c988f914ee029488947bf832e06640c98a0100d20edc948478b80b235cc0c882ff063a0c8c18983211abe03dc3c58ce902861efc400851581ce145417c83ee9003065c0cc88d116511efe0c88d350f1633a43df8d0b198a007c40082d3057a2024544c02b245520060a191e0815b0e541f782a901591efe12c91528f17065c0ca81910e22342c3c590fd020e0074169926d19891e2e0c887bf10120af4169825903911c4601082db100243f22bdc47707e914565709250815f20243df8106815b0aac03440a98c4e2cda02cc0a9015a01646af8195033200c40578ce905b603cc68581a32486005469a81c900e608fc3888be1198a00ac28a809c815f02b40a18503022d02a617f80591abe02a467480ad032e064c0a1890102262a4c0a99112815b01646af82ff05a615ec67480a981e6065c0ca819900622004083810309e2008400e8d0b198a068c1fc83f7002a02bc05680a9038a019c4ff4711804200746858cc503462ca22bdc197032a064c01e81430af6044447b8a77238204ac0af816118fe29f45438d8d0d7e1c4c544457b80b2050c19d8115032e064c58f80310af6069497a88f88af700540ad878a80b315ec0d4871122c201643c5471185da15ee0d4932b05862ca42bd8219180a4c7a2bdc317063a0b0c3598197032a160c2bd858d1b1a1d749968abf025604742758a7d15161afc3888a88957f0b0c3598197032a064c53b8acd157e049438884eb0d7e2b2a996c3910fb53016095816b07223012995d161006206a40cb8195032621bc8f6815f02ca29dc09282188243048400a4059832a06640c9816502ba058c00a811300b2283a8e0d113192d45ae03b801d0eed11ce19d8472984b09ac0ea436f86760dbc8e0916a912f06e415f430d912e42ec864802f0a360c1c6128d3885c70c3417182cc84ff09fc6335329864600dc0f553278392071416981ef24494c9635382ce84fb193c39a427584fa09d25d4c64b0c422ea43435323806e04ba990c2b103894c7e35984eca63b022c3288238a6372c7c299831d223632c40878132a6332cd430c5317907a4c5643e8b14a6271214576481986ee2062988c6ad05a120661988818a61f1ab48bb530d856603b25becb7d059d4c2e35284eca6130ed415383eea60f1a8c36386c10ac60d1c38553058176131c55753038072149c0a8812ea6031a9428084eaa5ff183c306845b09da13bc2d48555164944e62119138a5fb168c2aa85c70c154bee2638418a5f31b041c982fca5d74bac1fb4bdd97ba1b1297bc7090ace04d409892f5876e0c9238bc5730e2d11766d691f308b94bce36186c10de20e4419d811105f94bc62b3834d0e154bbe0d281a31eea186c7eb52ed973a11ac3da845ca5d70fe45ce84eca5d3172430552e7826a32c42b085d70c154b960b385cd02d94b8e134826d20011d8e0d28762a5c301d494452d785424b5a96fc26904e2406a593c271164d4b768b88b26a5b7175c25352d985f6071a160c7e910120b040ec529380ea3a8a188c625062149f6044927c968b01f45a25211805a484216ec76b05b9167e3b2859e95532d8c55450dd834a43728bbc1a722ed49663219292966f00cc59b51bd806a46f207dc3e301f5309e61383f8a36300c48d851e38c9a49628d7c62123c512c60d291ae86df193c1b7429589620a523e5c6430f95491e0449246a43b022490e424d810e09328c0c623230117f601b85fc99cb067c0ce811519c94b5e0b792d587760a22969c7772176315a968c17902cd4b3e06a856b06a24b2a966c56b02dd)) (q (ReplayFast.packedGroup 6 0xc458947298e5237cc6db4a7187d20f5c14185f90c12127c1f281a107be067c6b78d83231e359c2478271045a00c45518a4d008e3262163c61f22d1088e303822314560b1c6a9861f0d4e29ba163c60714562d84111823f0336067c01c87cf025e2db41638d8319fe375466d80f5003a484a163c1a30bf217fc30f916914de16441638b0894df18fc85b4a4796f2291c0628afa94cf17e41ef85ff07ae0dd42c88b08946707e46e14a2f833606741ef83d70ee630fa111c5f90c12199c2528add14a617e43048667094a353c1f483d7050608fc0cd819f00721f3c097860705fe28cc098851314ce0d445378a2f06e2088c87d8d431a8e15cc6ad42238fca1f9c863889b044636248578d8e94df17e42ff83710b21299e2fc85ff16122c8c2c84a3385fe294c6a78a2b047e06840cf81c100d228cc11387f30ff242ec86d82c321f62c246a1856b1729294e1f283df07d20f5c5384a338bf2182433384a507d20f5c14183e507be35bc64c918f091e09c45194a358c0a182421d4a338342067c5518a4d008a2c6a517c1a10336294c53340e381c6089a515ca2b07d20f7c12f80811a6528ae1f483df1453120412f4a098bf2066c0ce85ff02d2059c1b985908adb06942b64a05968a364a482c4910811233e2fc86090826187425348678342066c43348b584d2458a453c21b1a81219e57e88671492032c51548678342066c53748178c0a17e40cd860902fd1ca62458df30c6609a46a943618e5218142fc819b033a067c01b914f0ee635c41b047f18a1211fc878860a8a131424287860a8fdf00e45e845b18b621f6a3f6c6ad05991f161a5878b8552086a3a5c6a719f51a6610382e1038d0e5e0e381c9040a0e5a2f6c57703da0eec1f745eb8c4a0c6c2bbc1eb054607b2214c64119850f363b088a70ba208621e5c55b0ac213aa1e1c55b026d0a563569190840315542d5860a82c30ed41d883d307a20bf40adc6a705a102b63af8c5b0eb9029e018812e80b710fc2ca881f10ce15da02cc0a700b601642f683cd032a06640c9803d02b602b45078ac100c21e2c55b8ac90c7605845618c49157608043f7888d0d3108061e683cb04d208020b0c63b0332064c0ca8a0f043e17b42f583c3159a0ee40b0829516762aec33382a5050d0586449881708520ff40b043c38c7617b42f583cd0cd21fb434b43918fe2233a1afc5ed079a0f0c2f286690d2e2c0c3a541ff810a00520b0c1251589056e056805b0326065448d8b28815b0474053c05b032a065c0c98a7702562a1447b819913fe00c400a80ad14f20aac05380ed22b61ffc2668a83082e29fc54083fd011205846d4843f150d02b60188197032a016c47b819314ee016400a819913fe056c26881ff01da0a9405641ff832a065c02d88f71651056e0188197032a016c47b819314ee016400a821f00de076c056ca7b0442057c53e405b83fe0e2c1ee80ad00620d7c02d8059043e065c0ad81db0721056e1af815b24610e460a9839083ff016c3e28031015a0d7c1db8059032e06440aa83ef02a605f40ff82a5054601a23e2c03106be056c1f1833d24610e460be81ff83fe0052056c35f02b6016c1db8059043e06441ca8391006202b2389c60d0cb90e461f187c504bd0d7e08e805a82b7016c08e805b076e06440ad80e72332016402d815b02aa02940588031032e05f400a90b103ff23f411088fe82fb241400a415b8062016c1db8059043e065c0c88199151601a450281db140e08840aa8a0880b7016410f8197032206640c981ff1402056c0be80b101ce2a3c1af8033247e2a441108a9508e6016c0c9819715262a3c54681c315950d7e0cb81ff0326056c04088f90029056e0cc8193032e07fc500815b03560d7c54782ab1452065c0c981ff02b62c5c0cc8a0106be2a3c1558191072a0fbc1dc85e71522016c0328a97064204c43c5915b1b6a2c8454d8a99153a19b431b8de086bf06640c9819703fe280447c8059043e0d7c02d91ed152a076c55f435f847e07140adc1990326065c0ff8a0111f2016410f88b514462a3c517838b07320e4454a8a9f1526088454881db151a06b43898a9700ba056c1af8da71a611c4e0f781ad0e2528be02c81ff0326065c10f88b514462a3c0cc8a0111f206445178a5b08e647b419e8a9300ba2a340d68713152d28be02c81ff0326065c10f88b514462a3c0cc8a0103222a541108a910bce0cec19e8a93151a06b4514c7130ffe2a5a512c7db180e16b41fc47138326065c5468199140200f4389878b1535288e1ca825e916b06640c9819703fe280402c82ab054a2a3c5488221152a064c0cb81ff11f200c48f647ed9126205c21541ff828607fa389c3cd079618ec25d922d0405179e1da91e483ff2c7c5eb81ff163e179c2d687db07ba0e54076878b099a19922f3c1ff00c60fda1e3c2ab04bd0d7e11f81c303260d64389835f035a24d40ad8af286bf34441af86130f16197a0ffcb1f067e01640cc8193007a00c445a8a23145e0f741ca838b07320e445148a35032606645128a21076a235410f85e7079a0f2c1e3815b1466076c1408713143e072c0d681ff0fda1ce20adc15b002928be1da81910fb6301c98483ef0b620a8433248b580622c7c02c81930332049451888d50bce0f1c2f291ed145208845708a2102b60e5451987db0b5a16c45178a3509ae) (q (ReplayFast.packedGroup 6 0x4c42998325034a1d8c0ef84031612021c537837509ca464a201c2330b1608cc4368a350062067c0cd80a70262144c15b83e507ae14cc192876316c615ac039841f080629e668e861b1b85100e016848b2266100a53bcb4519e928d6119886d0f9e28d2538c19b033a021c0b44a6f87be0f5c58484ed0d5e0dd2535ca7b0265290e245889121a21112515c46d07e9233e0978533064921b664182329003459c068472b8342066c0cf8031014e04c403482ff0a2629da37cc26517f91ba60d0819f14e114be2448446846708cc1fd82b70c0a17e40cd819f0df2066c0ce83e90d4214bc007801102ce05a437483730e561c8c2c78071159e4c62374c19b033a14bc0078169056e17e42ff88a70b220044328800f0d4218644678d908a5f1a8415b819b033e04bc09886e90a5e229c521886d141114be297819f033a03cc07b8a2a8a5f066c0cf812f05fe35c4119819d1002351c297802f194e29ac56781a30026348c0b4801b03ea108490f877694d7351c0cf819b0262144c09782ff155a3752400c19b033e04bc09886e90a260bfc3508a6f0026464a394c491195d1be63948d7684670784400819b033a067c5358cf114f208cc099812f014e144c0118c9d003205a42b584211b9108ce1198a7903c229ac678880101ee0adc0cd819f05fe1ca41918d3f0df204c42898a6e8df3066c0ce8023002200c464e86f900321e0c3f490fb254236da394c6050bf20f940cd83d7033e14f453d423394f207845358cf110020adc1f2819b07ae067c6d5872905fe29bc119851314f70c9401b81308467200453581e119e229e46d5872905fe0c8c1198d3e8e53066c0ce819f026604bc05385130046327400c807d0e523722119ca6b1b5629e40f08cf1100203dc0cd819f14de144c09880230062327403e80190efe1e0c87787e9057a43ec16d8db71a2e4a7c1194a7994d60adc30285f90336067c0078013148604bc098853d0dd219043c84a6b90020adc0cd819f0072181c097813105fe144c5354a6f833606745374a6b856e066c0ce8a6b14df059c0b4835123f929ae9618a4283c306740cf81e09443338c15f48018336067c6d7880114420bfc9914a43810e229a510c19d033e28840798a2a944306740cf8a211457078467c4a21833e06844558ca71002069401c82b707ca066c0ce83df07d20f5c00c92c317c23354453808702ce009403a83511911229e0cd819d07be0f5c53383750112059a400c2b70c0d14be018819b033e029c09882ff0646144c29d8d471b5e06840cf806900d607bc20f852e846718741198a6e84cb06840cd82651002229c04d8a21019628fa453c1a10336067450980cb141d20060cd819d012e031404a8ab884cb200404a8264900306840ce8a430136285a119c6ad100101c64538233145629ac4538071046618945158a790d5629ba53cc8a700e208cc3128a2b14ce1ab45374a6b83462b3a371cca10dc636aa453c07104660fa41eb82872239219e35492bc90031aac3548a66846701c42fe823286c3123c1368b148467219c0388801033606741eb816702d208cc1b046e38dc6370a433c00f033e066c09880710c0a17e44338a67258614f2433c07114562d8c30286090f9e10ec64146e38c0a17e430483fb0846128421d886684471e5c3bb4071844601c40078a2b07ca066c1eb819f025e04c419285330dc61ba495e8a66844729ac515822300e2003c0cf81a1114e01a40e086050bf2066c0cf8131223614f2453ca2b07ca0fa44534a7787ca06841f4819f03de086c6b1852e94d71acc0388073001e088c11f819b033e04bc09882ff0a2629ac6b78d67168a15ac28084ec94d729ac5198d3f168a22442b5882917aa2c22535ca331a8529a61348d829467306443ad0bd18ad20065178a668df310840b4449f805e066c0cf90c92176102485a85131b1501c624f80711a8609a46a7823f044e127c0388d4304d2088c6d587f32176458c0f786f91466328237cc1a1033e200224fc2230c1228ac0d186050df201c411f849f0ad6297c1a88b548e5315ac0b446f988be21d224fc19b033a05a2132c19b033a2b5c0618ac280e3088c2fc860909420f5c88c807114560f941ef83e91ade463c6b38729093e359c245826504de068c30286090df221d688a83f48df335ec31f819d0342285c64286050bf20f940cd819107ae196c32c8a6b0d161a241c285a10c3a1d743858d890e1a29a439c86f92189127e394848b0cce17e40cd819d07ae067c43a80c3158629dc663863f012a2c1c32d8659161e1a2c344849f161529de0d0819d033e29da394c48b034206740cf8aa3149a1ca453bc0bb08be08b420f8047193229c6018806a8e530684526819d15ae199c2fc83d7198e18fc04a8b930cb619645cf868b0d122e6c24fc3850b4218743d7875d11161c345e94071844628ac2fc83e5034206741ef860907d20f5c0cf849f0506096c0388d6f1b06463c6b38cc7091e09c456b8a4d01b2025464c8a711ac608b2038ca2b04b617e43048223093e353c1f483d7050608fc0d0819d14ee1ca40388db71aa6336c245826914f101c6394848f00e129e656b8095149901c61f483d7050606840ce819f14a6089c56b8aa3149a1fcc04a90c921763304666916300e2107c45d4a778bf2182424f81a1199e36ac6a18dc7092209c452680d91942) (ReplayFast.packedGroup 6 0x9960fa8d28825b1cf436140c18142066c0ce808902d10286060858b014217f40cd819f025a144c0998131063a00e41328d471aae146c69f4265833e066c050812d0a2604c401c800f02660c7417f80c104ca166c16f8d890a36359a16fc19f0336144c09880310072003c099831d05fe17f40ce826902ce0d4416191ad114e146c85a8cb319c2340c3f4801701ea2a22132cd7518ae1f94863819b033a308c0b341d181b2090c51f412d814217f406084210ad618142fc819b033e04b417f81331aee04bc053853b0046166c0e88d471982324c00b8265105620bc885878501ea305c67242659a7e008c13289051aa5074605080c1033e18142fc819b025a0bfc6bb80a7026614ec09780230d5a0b441a881d11932327416f840904ca1ca216fc829058f431c8a541d1814217f4060819f0c0a17e40cd812d05fe35dc05381330a760fa41eb82810b36068430481d11ace333413480d9058e10ec52442c783420fa41eb8281033e281c1f2804b043628e20e8c0a10182067c30285f9033604b417f8d77025e008c0e8840918aa124421182651bc5074605082ff033e18142fc819b1aee1ab4168835101820fa41eb85fd050204bc2cd80230d9610840d0882f22860b1c06c81d1084635ec13491630096281a163c829218e452c66341d1905245c441287950466005c06c804f00a20cd40e680cd01a2170c1d2818710220c2a096c0a10bfa03040cd819f025a0c743f780a703a10996324861d0bd10746302860908760fa41eb828107ea0744226861d04ca294c5348d5284cb06840cd8a4683a3113c2f4412d818206840ce833307d20f5c05085fd050204b40e8425d8046295a096c0c107be0fa412f80a116c206a40968a57001e2bb2096c19f0c0a17e40cd80a11aee03042fe81a90ad6121422a801510de008c01c812d04ba0b1c575826904ca35d2163c1a110da359a132caeb226209a407a8cea84bb0f941ef83e907ae351c6738d3f01ea44c20e8c19f0c0a17e40cd80a11aee0fa41eb85fd050203040d481a1033a0744660825d089a115400a886f025a324c06c8a19148a026c530425d8bfa06a40d0819b04ca114c00a886f025a324c12e80d905be29920e8c19f0c0a17e40cd80a11aee03040d481d114ad09960d0819b033a099451682c716e2024c56a42c78186031c58341d187d20f5c05085fd050203040d0819b033a00e4018812d03a2331c64c825d01b20b7c50c8a4514ca026c2268a6084bb06840ce8ad914a2024c5b941d18342066c0ce826915b22bfc5288b73018a024c5758ccc818302842fe84210ad618142fc819b033a17fc1f483d7033e01c40608591240a4864007808105fe0c7409882810a7a144c0e8844509e20974278856b07ca06841ef83e907ae067c1638d7509b600ac371884d230a42ec5b081d71a1a07d44558c98858f15ac1638cd309b644ac62b42c78ad61ba416384da8dd31b8c5198cf904862d8469142c7835218241f4884f2252439422f82c70c821a7c330425d87d20f5c1408d471a6e330426d884f22520972222c56b088a351c69b86e919c911165a483e907ae0a0437184448dd303d464f8ba48dc710842b5802b0dc635d466380f5003a4832371c4210ad6315c3f490db221a4394225848504ca334c07a84e0888b10842b583e507be0fa41eb9185196e315c3f490db04bb4394225848504c907466df8d6f1a86315c3f4910d09c2136c07a84f1169233d2060c19b014217f43e780c11b56350c6b783e907ae067c14081d10a26097409782ff18ae1fa44168c55083e1ba4371425d814201c43e780c107d20f5c2fe82811a8635bc13481d109c6144c6d5856b034206740cf800f006235545a48ca1199e29dc06c8a07142603f452741d18336067c09880310dc503063e78071014217f4210856b07ca06840cd83df0c120fa41eb819f03a2359c8c7825d0502122c0608445148620f428990c9217604cc09888bb05fe00c48828c990092233e0258a0a818306840ce845f04ca030466344e585fe0d4411741d187d20f5c05085fd050201c40cd86090f9e09742fe84210ad606740cf81d102ce0d44272813302620bfc01188a70916112c41e90c9080a107c64148a79a7e21d643a914a90db333464e826901b22942272c7cf03360674304819f0a262d1469f802b229609a43f987f92176076486d82ff21ca029c22f8265155e33320e8c19b0f9e17f40cf800f026204bc28984e305fe0fdc1fc841f0ad618140d08609033e117c872883d108a139421d91f703a11396000800909c9074685d90c903a2101c69f44e5a506208469f40a18ad608cc0cd819f09ca365c0508a2f001e100c09840a1846613946cb80711ac215ac1f2819b07d2067c6cd8a670142068c0e2883b21ca210488591a310da0fdc37484f109b6144c8ce813090db190430283e507d20fc435191db0e7a1b0459a861d0e1502862728a670466365c0388d610466344c0d0819d2372332400f8243014220ee22f91a2814310842b5823321ca20ec3cf80a1084215ac87288450f0e089c41d879f0342066c0cf8b110ede326c0638af71156206c57c44e58b16163c45344038a2608cc3e78a04846728d401884e516c6100c11987cf1a2e186c6d944e584660adc1f2819b07ae067c4678130880708cc15b83e50342066c1ef83d7033e28d401880a700d2)))) (q (q (ReplayFast.packedGroup 6 0x10ec20e83f90b8e174c2e886b9158122f639d8463108e22f2562c5f10346069c046825f0fb623f404d88f69587174c2e88ac18e5a483a55fc709069a0d2c1a085f1002201bc03484d10c16004409a8ab98ba6029a1abc3570b8a2ae255dc1a503524a4255cc359096f061c25b8748956316fc2e289ee955f06a40d1810b05f92ab61d790e29557004c0b74a67802606a40d383b114cd2a9e8878684953f185c54f4aa581e60b6c9124aa38c3640f254fc55d0aae13aa54ec5f10022184420d8def0b9e125e24b860a953712041fc4a99802206940d4813121ce04da54bc61700221844295841d0b9213ba54ac1f5003604ea549c243003e451c89e4101820203fc47b4a918c2e06a40d1834525f12a3e0d181a5042d2a364b4896b0c6e2572545c9df07fa2732543c38d06e92a1633d8bb4950707dc79b4a818346069c1c4825e850706940d382a1050529f613481f512a929ee07b82be8be311f42f84a798026059a40fc093012a25e22f8c5f107f117ee30a81a3034e1974156825e80b716dc256805a8be317ec2f88a028a8f151c40f4a778352068c1ee83e305f910ce008843294eb32548784a719c823a041838e5e94df06940d180591922341c0fc8c8c94d7140c51b4a698c4e2f346dc85c90c15166e2e485a309f6182c3b791e8843304c409b85610b35058e98d85330c0a058c10c4a6782d20e2c1ba4a6180fe01dc75d4a5586da0b42529c0f5100621345f54a51891e4c5c225420d841608341f74a4f86360b42524c5cf07ea13043e94a4785fe46d2522c6a50a0228da521c5550a7928fe0158269078110ce308843325f646f251bca3709d508c61fc83f708be08c24e1d14122c506064e1861880e301c40c04a3780e24baa51ac07124c1179e03885e684eb01c413a450980e214221cbc071072d08060388200945f01c498447f180e21fc222ec07108b928b60388b24943f01c497f436f80e20dba50cc07125f911ce0388472942701c49764a0980e24b9a2f6c0710bd9120e0388482940f01c49344a0580e249f208dc07102350c46038831088d301c4234425580e20952501c0711b9924160388de484a301c4128425980e20962467c071181522a60388b9c914f01c461342e780e20b9a44fc07116ed21b60388b82907301c45f8481780e22e02408c07116fd203e0388c08807f01c401f47d380e22a9a2bcc0710af10d9603883648f9f01c440747b580e21ed23b8c0710fa51dbe0388a748e5701c48f9472980e220e237cc07114a9182e038860a87df01c41f746e9885a11941fa45ab80e2126424d860b0b561ba2207c46d001e0044576840f07e91ba632e86630dc70ab45f746098ae6227a303d2190d620dc417f8c710e69181618e93108bff02d46e945fd90fe431c248826d1bbe089c348928a8bf301f424585e9805a2ee22e1c1310b370cfc0a8440d80e210c429884170836183c20683f721822ac426084fb25d1165e31285e8893f1904639445588da0fe2206c40d07e9088e111804c88a71e5c5db804e889f122c90b4445801e01aa210c46d0c861972201c57308910fa61218ae287cb2aac16843df8d5a42ca1ebc64906650cd63c190ca8667022422c430b8c7e45ea12ec1a704b90b7e96e877a851f008490642658c86198a119c4df080a13c463a41e1a2161dc20efc27b1819076e121822683a300b43c141a18ad6343a0cfc6a90de1066e3119280808301040ea419180fa290a070c22300a102860fa88a903ad01c60508b6500e1028611981911b26038464d81db0466038464d81911b2600a405081e119de00640ef87772176066c0cf82650a2604cc0e882ff0646068469d42658466038464d81911b2600a405081e119de006446281df80e2108453841db8846367a0e8c3e503360f5c0cf8a6a814301c453880a10466078467780f50b16366a0d0c8c31b3d067624288ba832301c4050817f80722caa09dc02f0f02458a070c071014203060188b2a814301c411980a11a8a3322050c0a10ad608cc6cb807900e217e40d0819b0c12067c0438a090f9e364c250802d0916100c2258133026220f417f80370062432485d8d3b1936075c06c88cf080902865388071846602840708071102e3322038c0a10c0a17e40cd860902fe01c40508b090336067c007812f058646b417f80730bfa03840ef83e507be0fa41eb8cc1198e32f465b8021018233343e78cd301ea00ac96940c181c203046678cc701422c241a882de80e317f407080c100e202845848351027635546668cc1199e0b7c663413b83522a92070c1db03be030403880a107ca06840cd8191033a0f7c1f483d7033e0ccc140821303a232148c78c991a1a07d406c8a3b1422280c50f8a39146e165c1c085b9051e09bc0708187027631720e8c3e903be0f940ed833304260f5c140830b018201c40d081d11a12323c13480d904ca28e20e8c1a10336067412181d1192609a451f8af515a202543b741d18342074430d82691a990cce0ef82330bfa2d320edc30b03be030403882330bf20f940d0819b0c120fa40cf8031014e22ac09880690942144c0ed82150bfa1be46c9430b83be030453c42df891609a48a5849f0fe5077e0608071039207140508b0903360f7c1eb819f05be04bc16183750616077c8a4430b84660f941f48d3b0c0e086c3958d9285bf0f941f480372221) (q (ReplayFast.packedGroup 6 0x1c43a548f38f3a01fc87645058d4a141427548ed85622fba474c16702d602242c848c189ae16d443848bd8992182a2ffc4cd0bfd22a61c591a08ffb1c2c35086c6848b47243fe824490ef1304531485da5c63f5241dc38707620fba411c03b0c4e07a428c81c7038a203e1da8a349003021c50347fb95da372c3b78a2a8fa3194490e86310b1e0dcc5d847c7801e11643b7845a8f671924237880e8f1b12241358122861301fc18447598a362c3239cc49104e22002384c71b04561d0c13087b28cd715cc07b83591822137c42790c7115a49e411545e58da626322f1c5630986182a2efcaf50f1a23422dbc37f0c1516ce30a86110eb21a122a6c98b13ba19ac4f1437f802204bc2e98134869b14d420e4341802201a4268806e864f401c0fe8f808537133426883f483f7132c26783f481ff004409740fd808e2572078c6150cc1012e025870906820d3407885f10022182c2eb812e81e333f4025c7070e1217c430b80110c220d2c1a383d301e216cc305804b12c217042dd85b712de25944b3875d0e3a1b1c2718c630a79012e38485f101e216cc30585e50bc617743838617002218441a38341064e0f4c0258995133217042dd85b7134a26744cf875d18761c7438689970d8e268c1ce837b09c61ce429e88c10832208c268829b11b9012e1e98327069a0d041a3834b0e0e2afc07880ff0e1217c42d9860b009607ec2e080fc83f72b5c4d582b90a9a26ec089815d02aa276c2dc894481fb2afc1a0834b0e0e03c438485f10b66182c1e98327069a0d1c07f804b15ae17842ef80130c2a068c0d383db07c616dc1bf84d1099207ec07e8459053603e442e808d04be123406390b115aa38aa1bfc0f10b6e16ec1a0834b0e0e1c242f885b30c160f4c193834d068e2afc07f804b0022184420c837f23c215321bfc617136226dc4d7875d0a7a1c7427186c686ef13341fa404b834a06a40d1804b008a04040be85c10b6e07ec2688ac113a2272415c8c3b137107ee46f88f511da0ae461d88e082fb271426888e6820347c40fa81fd1fc503fe2f285e30bba16cc00881a5002606a40d18903120223ec48585c10b6e2464488875d18761c74386817d122e0ae41ce837715ae1ce48f888c103f6208a078c1a3034e0d341ed83e301e203fc1bf8909020228a447e478d8092241a080c34d01fe03c4468837f12120d2c47d834712020d044818abf0e0e185c00881a5034618440d681010d8e0fc420c890700922b64570410186960d3407f88fb068e24040d680f111a20dfc48483db0d72045c48684810201153657d8ad689673c240fc8f14820317c40d187db11ee04040498e8a86ff0d34468834b11f60d1c480834112062afc2f8801303460c9c1ed83e307a6117c1bf86b9022e243456284b311fa02f40d687db02023a2a259c011034a004c0d481a3034e195c39e891306ea05f415c839d06ee2b5c16e81fd23e10dfe468829b03320c9c48b876706fe167439d88c110460e8c85888fe81ff03c455f87090346069c1a58347069a0c9c1ed83e315fe1e344ab896111ae12cc3e8825f12a60df414c87fb12be025c07f86b90f8d03fe4ab85f1022e258c3ed854d01fe166448e8cb910ed1fee2f880110c221324305843b07e210744b188a90ba617442a68967126a25bc2c987fa8fa30d2c3c6896101e2235c25987d10902257a3e8c08d0696235c1a38957068225640cb80130352069c19383db07a6117c05e87c70d721cf432b896306ea25a42a6859912b61dac14f87d08f8f22f44b6478d8f1a2bfc0788013068e0d0419383db07c60f4c02288df11ba239c3e3808d0902239405e84ad10761ae447988bd86fe167445e483b91ba065c30b81a9034e1b1c474873d0cae15342cc837511de23843b5829d0fa30e7463447c791ba185c0d281a90346069c12f88d9035a47c415c88e106ea20ec47283f1250d1e3657f80f1068e0d348f080fd957e1c1c38481a906960d1c1a0832707b60f4c52986b901fa25644ab896315f603fc70940fd83462b5c07e8afb158626b407f8e1b03ee383207ecad70be2069446e89991606266c259829b1c1e153407e813f12461f1c3ed878d0fa1294e30b86c70a0206a40d18a5312b2255c5388afb0c36389a57dc1a315860c1c57d8e32958706940d18e2305b6383a529c1a503462b5c561843b14a617d47228e3b1c46383c71f853d05b6146c4ce4ac38be2185c00880130c2a06a40d38611083a318c50c8ac30c152b5e0d481a315ad2bfe0788abf0e0e00440d481a30c220d2c1a3834108320fdc2888c831612269c4ae8af515fe29c452981f71c4d2c26584804b008e235a584c611002210640d48aff14a62b84583c61b1cbd294e0d18b0314a62bec16d895903ee386a529ce0d1c5238cc7178e2d060e146c1868a529607068c4ca895714e20c1c0fb8e3295ff06940d18e2315fb186c7204afb85b60c1c70f4a71834a06a45384af983ee383a56bcad71c4d2bde2c4873295eb011402588e295e717443964ad7834a06a456b4ae18352068c7138f9708463e7256cce33060e388a56bce3903ee397a56ac955035a25c2560c9590096269a078cabf158213341f1848101e12b462e3816895832b041fa4acd8ba614f2565c61b1cd12b26493892d07fa24aa560cabf0e1217c430b8011002618540d481a70c220f6c1e984d10c16) (ReplayFast.packedGroup 6 0x224576439780ae122c6b243778f2e325c58980730eee020400b8cc48433127424b415f830614ac59c415b8306292459c40d383f235e202bc039032e06640ad815f026a04c46bc82ff00b20edc64b80d30432107c21783771a6a2f3418c830f0646175c6af870b0c160e5c3cc805703de07f44118d0a80af015c0008054872f03dc87782bd05a611a41cb8ce888d3143c08b439781ee43bc15e82d30f7a006487e82db09e2342c1cb86c886ef065c0cc802703f2230c111c7e100a908666bc81970332105c0c185d71a6a272401381f9118633a43f480190f360132069c42d082e060c0698d3482bf056c0af81ad807206b400a88ab08622f8487f84cd0f8506b6308843311ed057e29d8d8702b6065c0af8223025606b429b8039032e06540cc801514c6054c284821913fd088e0cb81990326280449e80eb043310b41bb41ad83524bbc590890282bf06b40958ce901ea325c29b8527007216bc0af807300ea01f400a8cc51ada18542f8846882bf325c012801901ea065c0cc815f0eee33143cb8b6d009a07d468541ad99d203d40ad8039032e064c47c8be1198a06b46b6807902bd06b60c9819702b623e401c8a5682bf325c01281970332005c3bb8797009a2c940d68d7882b700e40c9815b1abe03dc10c8143192e1f046bc815f023a088c49e8cc51422295c6b68815090a123c9018d809423064c0d181a514de085c49a493d832a064c44c81791235088e00b801b198a2db4685415f807235e40cb8199026e16bc0c5802703f2057c5f08015198a01cc00b82228f8308640a18c9702b6357c07b8039032a06640c9853b024a047c6c385af060e24f455e8a2717c20434075842d099a0fca2d7c039032e06649778d3517c2005431381eb198a01cc0f78017004a088a10cc15b1abe00e40c98a110b5e086429d81251b0e1f043b180151a6a0c1c49e47c1843214ec6c3812519d2325c98183450692071c28c8d0b11fe34d210cc039026e016410c45af9422056c6af8039010216bc02c812504330cfc10c90f102a116be6748cc5003a00e409b85130a4e14dc3a684f11af20fdc1fc842d0f8216bc305474d81ee065c0ca874d0209284601c811f023a062c6bc815f17c200540a987c1082e33f48e247c1832a0664216843121e603ac64b8519142206b60fc8d3482bf00e430885f1083636e4574860a82b700e40d481ad023a00540af815a835b06b40388d0a835b00e40d487c1035a23a60398014835b33a407a803903522f8466281ad11d20164658921914ae144c6c68d6d1b3a1822474cc97004e34d43138319175e4c0c5a347c1807206a45f081950332064c0a188e9192e042c5078d790f8207f455b41ad803e065c0ca819901ea1ddc3bd800d0f2e1e843db809d228a43f40d684f1009a319464b48e996d636340d484d50286295c6b6857311d2043409048e997c206540cc81930232283c563850f01d6482c2fa88e8964b189c01c81970332064c026804f03de107c28c81e9167204940958a011647131c8d244dd8a361372590c3071abd22ee41687a31176122c2488d6d1b0219240ca8199038a297411f8cc500ea005c04e48bb8332064c06788bb00fa01d420f8d6d19463312069c2ff005606640c9848501a6360459087e90f5a033c039807d00ea35b43d98cc496430bfc02c8c97118635e2069c02b0332064c13890fb22e6034a58fc059192e0bfc0eb81f5216e342a153c6471b2a1a3c153923e961f0bb499282cd06a20bfc43a4b0d85d2446a585c56b16892c26002800316070d6465d4aff899a198257dc08102dd2126300884895eb20b486d8b5a95c301f45ca481580ea009406c92230eed1c960c28513026d0b8e35682e300660a54312831b0bd60b4441d81ec8cfb184c311841d0dea17541d9867d0e490d6e40a835a879f0a5c1be83ce947b191451e4547832e151a239c38708e52b662e484c10c152b162e787d29587193450183f10b0a116a560c3d107ba0a0254bc07b24fd284e24588ba8a57173c4e44411801e140c8ae861308b610441fb44ed8ba6175c6bf441582de05a41c58c0688230fc427684e90c26284a0acc0890b16287c0ac8a57082a0fc420884e8882b119423583f709f6182c2958499082905662328617152e13bc43687d282431a9c0d48117264a0b3408c815902412afe6308491169e22ea407d0ad227e172423a8a2b19fa0fe42ae91cf0c150b16151821307a60a02161c26b2279079616182c51985078e0f181e5101d146631385188f830abc074424b810e08e6322824b0f8208ec11c81c918060a8c41d4aa5860e230a531c153023e0452529c61f220e1fd421785370c15086e1a4821a946b132421d4a2984d207e48ab4a0780960c4c37849db8f5a0faa4e4c3f507ee130428449c585fe4a9a4dccc67063e0eec99149b18062311a4d6c12902dd10d6293843522f1268e28190ea933f1e7c588499b85a20b2430987290475265e18c8bac859f0b3c6ae803e932b1ac4043836fa4320dbc8c34967854a314a4b1c03114ad256e3a786470d0d255e1e983d1021a1f6c5948150862300cc18849238692084a48bc3670e6a0ee4168432d808e0cb42a8813e92130f441ee8286894b17242524907877a1d72480c4ff07f123fe01381f5060e2a9247ec30717e923de21886fb0a6e1f4a44fc3af113d1d2e1c683ee80e3))) (q (ReplayFast.packedGroup 6 0xbae22c85850bc5041e01b86b30632041c16642518996182a117c4770c15088e00e8dfa828f119430541118c9a2974651912309862b0a087c6a30c824afa083c0af045d041653584110c2e295a081c5012615033e17d915325b21f1436240b78de21bb41d9926e815f15dc0f68d271075029e27f860a814b096c23d91a28147188c1a64059806a103202bc143014d015602b80551ae61a9451b405780aa14046b9405580aa015c6b280591a6a00bc0528d5f0146068c6858bf9015e007c2408cc4815f015c6b2805500b234d40528d5f005e028c0d18d0b015e33a45fc85f10c2e004430a8611032e066405b841f09923154412882f0f2a450c0278b1f192e2ba40a185b6816f015c6b2805500b234d40528d5f0146068c68580b7015f03dc0cb819500420b6c3a6810309e21ee464583f6814702946af80f700b234d405180150062325c08284f1019d028e039800f00b234d402a80571aca295c0518d6c814b029401881a9015e295c6b640af814a21bc03980591a6a015402b8d650147122c05140a5992e029427880af020b015c6b280591a6a0154082807d00ea35b466292b3083e328a082c0571aca016469a805501461214248848b1b0235b43248a5d198a005c6e28b5e815f016469a805500ae359400580f519d2028c2428491091636046b680891ab219242c3845908ca1422052cc97015e33a407a8019020a0292057c0591a6a02bc64b80cf819e041603e8075021d033e02a80571aca029405180170916043a057c1a900ae359402c8d3500aa065c0cc8193001608c46b68a570112028c24284911b02356432485870afa297422c84650c1603ac0a38a0102522832051c02f0332064c067917d08110196572814305c62ae466b83f680b30164051806519d2069401b8015015e050c9228114815f0164051803700ae0fdc1fc8ae91469029602b8d650052065c0cc84530eed0166051806519d2069401b801500e6015402b8d650332064c17f80590632325c6af802901ee02bc16981170232049408e8a31014a331400b8bb7118902be07b80571aca00a402a82bd1006432460a8d78814701942888ce881434914089406580aa03d403287b7109630c403287bb0f421ee486480571aca02bc6858037034a01540ca819907ee0fe420f845f080e00040038029013e325c66283c902ed01960578d0b006e35e407a805500ae359405184f100ca36045f6862104fe2f3c55483ef192e2f6c00c81ef0141028e0cb8195020a041c0518d4880cb03d407c805500ae35941fb811100ca451464b82d310a60282088c05500ae3594001801d0ef2043e66291231ad902860cb8199005230541f6804c80ab0bac05080571aca146c6c38625006e47bc02a8ce9014603d40f781970332082464b802906ee0132051c0190042325c1048d0a80ab015c6b2851b1b0e0284312803723de07bc88e82610646069428981970332064c5728015192e01cc01480cd0f4a1e5412880548143028405180b7a2da33a2051c19700ae359469a802f016e325c0518d0b03ea066400d804d0f321ef428d8d8701ea1b248a240b78146342c05080571aca34d4017851b1b0e144c0cb819500b200c45728ce901ea008436481030f7a1edc3bf884b00e60fdc1fa84f10b52137c2b58135002a052c30886150c2e01f437a845d1ad9028e0508d3500ae35942898197032a06641fb83f5092e13c405b805900622b94674810f1bae028c0e3811107fa28540308a7e822301645728dd7006216a40ca81990222285c2608a08822302d42668a1c814708fc22f8197032a066416981c1020e01b43dd80b50f42331400e80a2821f144c02c80571aca2b94674803109e2125c0d1802f032e06540e281c903de0b4c08387b90b5e44ec1fe81990326005403980ce816f02841fb83f50b52117c24b80571aca34d40178513032e066464b8223016e07140e482d3021e04cc1cb811119d24cb424e8ca308f202cc0c583fd0942282a1cbc197032a06644ff84cd252d02de64b83f5092e015c6b28195033217fc05b8a1504a3108c6bc40d38ac2182a05bc23f08be02dc0694223892e015c6b2802f0a36361c17f831d06420c4c6af9327047e0944069cae31989028602b8d651a6a00bc28d8d870332107c06982ff00b20c7464b8d5f0142088c23480f71a1607bc3d581c721de31f2069c41f00ae359469a802f0a26034c21b843915ca35e467480f50f6607dc23f8d0b0f721ef40d190c9080a12141cb8d6d0f361dfc0398aec8f67107c67480f51af2186c68581a30b5e01943cdc01d16523312032c197032a06648a2810505a613c40e381c907f243cc0328dd713fd16be0d180f50062015c6b2802f0f721ef486490bb080a16bc662801d11d21dfa364c2d305b6446c6af45af80ae3594245877d1ada3604295c0850f6511fe67480f51af2065c0ca8199032607bc0fb8d0b038e07141698103020e007427884d7198a0fe423f80b51bae182c50785cd143511a602b8d65005e146c6c381990142342c24b822303de071c169849d19d22c346af82bd100620248648405090a22ea111c02f032e066411191048143006c05040d39a6a11a40698c96893b065c0cc8019228a013c3cb87b8892f015c6b2851b1b0e03dc07a8d5f161a33a2234cc97083e015c6b2802f032e066402a8795104a101424283971ada) (q (ReplayFast.packedGroup 6 0x1c8c2e48ad90c16131425b866d13de27044fc85990a820e7c3b587928523065439f8611236e012c30b86f50d961c341488297075e0fbc25b899312de0abc06188f4852f18448db819502e20a9c2f886170022185439a85c90bc6106c2c7828a85230a5c30891b7032a0a9c14842eb8f7a182a153c611080e256a14bcab1032a18448db86cb0e1a0fec25b89ef13260ea40c387d710c6147c2a086b913cd0a4630891b7032a05c420385f100261854145829108b60bac1fa42919562064c30891b7032a1aec365870d096e26944c989f906620ea43b581870fb20f3c32d898082e318448db81950096185c37a86cb0be2004430a870d02e21cd42ed838d0262159c3058297052212dc1534291875e0fbc4a58949128a16d449c8291126a0abc1c14297834a069c5178d9505090a464a2895112720eac33787491196223c1c182b30f822cec4a641718c2200448db81950d76185c37a86cb034a004c30a81a70e1a1c8c0b8839b07aa0ed43478297127e25244a88945127624e42de866f06be24d4148837700aa09a46a8435f80960d360d281a304290a5e02581a50346085455886bb052e0a9e27f89e2852f064c3b2834d101a0a9c065898312aa168414e8297131e195c4b842a7937626644b0898b052220620b8c1950e4618448db86bb0096185c37a86cb034a069c386817106be064c55883a10b3e1d941d6834d101a0a9c142883b08ba0e641f7828d0b42032c4dd881912c116864c3881912a9167e4f189330732167c51784fe8b3f278c0d281a71b2a032c142899287430d7c0ca8611236e012c38683a113c624cc1cc83ef054613fe065899287431b2c25b435f8c2246dc0ca86bb0096185c37a86cb0022004c386893f1292254448d894512760e842de83990e920fbc406835f126a0a8c15784af92720e0e06388d486bf0a343b283a110320664537835f11aa0acc4a64171832a1c8c009817102cd065630891b70c2e1b2c2f880110c2a1c34397872d0262159c1c18ad90b7e05742fd84af0b3e06544e789ed129e27842a183fd09fe0d322cfc91b125a12bc5648927069a150c27f44af8bba12ba0cac5bf0c2200442f886150c2e1cb48db81310ace0e0c56c86cb0e1a16842fd8195095f17842de85c10b3e271a0cac611236e185430b872d002204c42b383830be22b642fd85a1032a16fc3b286cb0e1a12bc1a688c724521f22257c949128a12bc4a045fb8b121f3a2dfc6110022185430b872d236e1cbc098856707061b2c4f7895113fa16fc0c985fa895f150c1fe84af096517ee3b385f115b2278c2c4815d0f9e182c49989d1095616842a183fd0967217c40e43838c22185c37a91b70096185439783af0e5a1b2c38684b302ba19b42fd84b7130224cc1c189fc8cdb250c4eb84b795620eb425b454d8a9a1a34337866d13f1167e4ec894513c6150c2cf47c181ae131c268817d1282032c4c445fb926e253c1c1891a89670e2412a85fa88a71c7c555438f8ed61da44fb4347a562114c25986a30e7a1b041a3838f0f8123a61de83b10e5d23262e8925c9177130456c872b021d22ae0f28cc310a70ebc1924585876200fa259c73d09664c1c1fb44b38d461cf436087050c82197423e84770f9a182a208c4110b0a12ca41dc921019624aa3f0c2ad0d3d1f06320873d0d460ab41b283ef0e5e1d5c3a9869f0c021c2a33bc5a50b8e182a23fc3650e5d114e8d186410e7a197c26586a30d824ac41a385f108a6043c6d383b3070e0fbc34e847f0c161c1492f447f8be611fa229c6a30c8219dc2f891a30e7a197c26586c125620d1c229872f070e214c2c4815d0c16159c08a44538d4619048d1873d0cbe132c36085cb08a6182a36dc61b20f119de320873d0d461b043e087330e5e1b6c33b47c18d461cf436086410cbe468c26587c10ace4bc436d87e1021d1f06455836b25620e1c351873d0d82190432f834707de1a743e0883b021d22ae1b891a325621a8c39e86c10c82197c1c3834705fa22ac34e83649157132c990869e90a7190435191490c3206a417e483b8db61c2c2f9925e8fc316942c4860a8f9b1d443e2c589021d1f060ae81148cef190439e865f187619dc94a413da34e04f2373c5830c150b3e21c83f70ac201aa11dc08706da2964167823a8cfb00e40d4831d0d5a1814311867d0c310f362c690eb16d60dc490c86bf1b7a1e241dc86470dce0f323dec46d23a628aa284c46d15da1f2c28447bb8dbe30a23d9ca9704da4c543f946ab8d5613ba284c3f907ea130c28447ab810a068c88b8b2d189d1e9631d922e8f43442450183f88f370db4164479984d2306401591548e9b00ec31381e88e2b00a400b8782833f2b7429d8623033e2ed437742c3984a42f416141d7860e075a249c499092614244e4886d07f117f6248802d00e6190c515846d083e17f462646e38e7a0fd48d186e30cb91b2638a8674888b050c22245ff8d5642ca2dbc51b2261082e019843915b6053c076820b00dd16be00d8bf68b0b07d40fe8f2689ff2324431851e893b05c40b54497891649da23fc7510eaa1c2c1f1869e88d31d948b2445d933224ec065898288a7158c1fb40ff827203fa158c2b10429104670d8af91c19103633b8760880f19541f6c6b907f10f260fa81f71ca10c9e1cb83271c850e5e0fa81f71cfd0dde3b283a10f9a20621a6c3ad0e91) (ReplayFast.packedGroup 6 0x11fe1cc805e825b185c30a8657055a11fa022c0450be2170430591c3025905c60d3827104da4bba096c01102e218ec09a81a5025a06a41df83250dbe01142e0861714061cf436043ed8c2e0fb232ac593118118ee30880450be21704305863b186646da31dc171008a17c42e0860b025a17742f346378d3e15322f3c011026a2ba458245dd834a06a497a45c1831605c2096c04502e217c409685c10aca16fa2e0c12d008a05c42f88b050b7f062c30540fd8bbe235c07e88fa825b012c0088135067604b22dec65507e904b630b812c8b03186c70243ed94061b12022c1fb00890ee66fc85811bed0c9e19383971f0201260fc8fc2808b05c4024876d07720fb402243b982e2012402284c908f61db2109c6170c2a196c398409b8426026c4bc43ab8c2a4a6a0aac6170c2a055c0aa87348737184430a839a808b01243088615008a0e6e67e8684808b05c402486110c2e1bac02283b907060e6c67e83ab0a990e6e1d58cfd07350ee60d281a9076e438a1cdc611002236e40d280130c2a069c8209087201a09a44c6898b07fa122c4c483b921310e0e1cd838313d5011614d86110c2e01243758171002201142a2813487370e6c4f786cf135d15161db8aba808b012438683410a8a130c2ee804512de235c4b4896512c216f436686690e8e16fc465404580920d042a284c30bba184430b86eb034a068c2f389f913d223bc48986cd008a170471981f71c89179e02483410a8a130c2ee86150c221a1420f86170dd618e431d85c11232179c31b890a8b8301142e0463b91ea23ac0be86cd0c6f19a485245dd8c2a184434289fb13ee23c448a896b13be011433483968a8b0d0402485450bba17ee2fd89f70c7627322fdc6390c7a272a2eec049068215142ef85dc8bcf243c48c86cd12291776308861700921bac2e0c1a71ca206947208e8114e205c40d485c1135e0edc19290b104d226322e0c611002236e4734851b18fe39e22a2c6110c2e1bac4b7896b11ae259447d8a8d12ba1b340238e80872f06940d18e31072e390a024c54502e2017c024874f0b82196c30a86e28a8b07ec009861508ee151432e45c183f611dc078409b8426026c48f45458e3a1c7c0b642138a8a024c109454591a6025c49442b991be0ae4470447b8d720fda1cec28b035227744d989bf13420ae4124437d88f609548f5405f8c2e185402f421391ca026e40f809b11b101860d281a3055e0184109432f8c2e1844503404983f605c41df85f5251e01241f18611034a18540d382810bb9016e00881a50346016a02fc15702aa1cca02dc34900d6085a024c1710bea4a3c34d8011034a06a40b883bf064a180438585f5251e18446dc84ab034e1c341c7837d0bc20e744d989f711de0cbc368854503321704616828122322774151897d0b7625a402489cb0992274c02d805f13e2055c49740498a8a0ff4024863d1789170630a86110bb90e762f086010e1606940d483250cce18540d18611073a26d447885e70d12264426084c301e227342e0896b055208522e0c29f039a0cac2e045e791e200440d281a7185a0a0488c82a312d603c426489cd151601b431d80491cd117860d28615034e1844263859f0d110e76300870b034a18540d18611073a18e42f08a8d042a0a8c2ee45e1834a18540d386110986132434483a3a23219821cec1a503520c9433384ab0c2a18441ce88df19be22348d983a30bbb33f434443a38a8a06940d382810546256419b8702873b15140d281a7065e1b44804903d0e0209a4452888f19be1a5c46d828d05010df61c78011026a199c0d281a3135e27ac4f4832f073a259410b82150552050c0338061051a0a8c4bd8a77138e23ac4c6899d0c6e066466f83a306fa457a1cec32f13d2199c25586150c2218e414e8697073a1a244c684c3098e07344e388eb0b8301243d2439d911648a444a8171077e06940d3828122320a944bd88eb0b8226f41ce90f88b8305c4386871f02aa27b43e4892c8b7f223c3d745a1860a1dd2257cf8308a7186c80440c5818a12ba1dcc4c908b1031606580c511b503fe07f88fa8563012c0d281a305620ea600884d3099e01b20b8c01102e206940d4813702620ee419f83250dbe168422986170c2a1ccc1d486c28b4305c40088137034a06a41dc8131067e0c9436f871d0e4e185c00981a90346184497981668b3f0a94140414f8d8a053c548451f802206940d1928c89ff470c30544b789960fd21e7c3cf034a06a4134826d1fc90f3e0d481a725be4bba1d5c1a5034e0a121d4c013070e2abc0b443a1886e15ea1cdc6cd0da226da1c1c9fb0da626d21bbc07d00f640520b8c1710022065430a86170e7a1cba1afc24324250cc60158782854f04340b4429780f64b12148c1a50352214a0cac1a50352064c55681368327004409841718be2184436591b702e2064c4a48195128e0a442e485e307ed0a462a089510b7a1c344a5859309ae15d46f68868832b065430886b9236d064e0b881950c2246dc02586170dea1b2c008870d052204c42b3829703261ae425b89e6852f17c430b86150e1a12ac30585c90e6a0e342f38a2f096e27e425f88f48327184430b86f5236e012c1488193032a1b2c30a870d052e1cd41c68a2f096e27bc4fa89f90a82164c3b588c0852f18448db80110262159c558819302e2065436585f10e1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9a41848c5710ea2bbc1bc87e9073e436c3c192750f3a16e42ca8187078a1f5407b835a90c303dc466485f8c1e214e8a187870ecd20ee044858b143d20ce218916c903f1fa41564815803a007c00b8e0c8dc31b84614449b8eba0a0434743d788da126c1eb480d9e12007c74647d9a20e1fd429b88bc8f9f406472482ad1f9d1f2622f8b108f8309a415647af840a081c1f742e786320b9a2a9c07501b2154a3d2c2ed26491e4e18382c08eeb146c448476d8baa1d7227bc03b09ed1dae51e83ee8ed301f43c14153828600c4222806f055e08541a181530225048617681208ecf452c6108c568ea72bc4615841c8e9f00b42488be7152d1d2e24584a88e8f0c1c39fc35910e91ce62ca83c482074c04081851316151cd60228ace8e63061402b45fb8bf60b32393c3b10e951c8e4aa80148e3f1334075420d841a2e3238ec08125a11c0e03d826921d21dda380c48f04da048a368c029005e388a367c4910bd11b3632691da8a4310bc290841a8d8707e461246978032388a346c0191c6119be63683ea8cdb006c00f8dfc8a4b10bc292466b869234aa334c3d30439199603a801d0efd198e92791b48caf30d43af465580fe48e231ec1f90ef918ee022861f18dd17ee05782d08bdf0c8c59745a38c7e182c23b869b0cb913de2d18c9509ed178601d86270bbf1bec21885d1158a10622e8ccfd18c5170603f866a8b4301dc549459f8a821952285c50b17b9167601592e084a30a2c1284111810a0442105c6010415164e00b88148aa700bc39c455180fa29422a7c00f26090e163208384865b0cb40e4453d8d62245a28ec07b157d076e03c81da8243144409044f7807629a2269c0f7057904162c58104897701ec63044838052305223fc8cf1655089e03f8226879f187c665427384e62ea21dcc33d113d09fe310827e8767176494743ab81ee4ab21d4c64125290e5e07b8832870b1a8c92f43818de21744376437d80fe306a19cc48104b6347c196c1c507f20fd435f86650cc618fc47643278ca2297215cc4d101d50ab6013923a854b0a141528ab305110a662cc85ef0849095610e8217067a2eb205ac3bb076a04ba04ac1a5034e0952023c171034a068c0d380b4808b011402385c70ba2043a023c04701290a0e19e821484ab0ec488740c5802201b41d485e0816b3e441348f8080b7134c57f4047808e01142f88013018a016c05880b50aae134412a40b5818a016c05a83f484a306a4128425595a2182a128c249079e262a065c17102ea25840658934845f09a4728405b808a304c02d41cf8bf62a320cfc989132218f44aa40e380fe038a0bec02f138505560d488dd02fa0ae4124412da3d2182a02dc73d018a011c2f88011034a004c0d381cf0c16067c26591d1098a133c34d8285025a016c63b8155030306940d38285030205d2096c19f018a17c40e7860b0022131426786110832011430b861504aa04b41d987530e661634450419f839e067c062421382a204341fc419f8c2a120c32e40c5818a196c0cf81cf808a185c30a85c715e5067e0cf80c50be208ba0cfc0450aaa0d1a062c1a703460eac1568a811446011c53c40c3818a251447380c3131506060628171131505d60d281a3064d055649a88d701862552049c157017d017e0d281a70b3d011e02280470aae174c30087d2808f011c02285d30be20a6c3054047808a047c023809302aa1afc02f41558b820fda049c0470b8213dc02285d30be205541df809308fe43ac0ba8181172e182a0c0c37d00b60d3a0bac3bf0ba6156428e86dd153a2b32049c0930b8201142e9863a817323ec0ba896a8127017c023c0450ba6185c00980470176024c05c86c70302011205cc013008e02e432d80ba8127004c02380b90176170432d80450ba6024c09f81818aaa120a0bac553027904fe30b86c0812b01142f886150e7a0d1c8d1865f0aaa0942023c047012a1cf43b64095808a15640258df0812701142ac804b0ba606a40d185930d760bf435e876d07a243ac36e851d153a14f2023c0110b8201ac27b870d027e0604547801100d6065c4b5895912ba23ec46b891d0ed20ce402384bd012602544a94093834a06a41c08299012603946fc85a11bf9025632b865912da257c2ce83850f9202540ba4181827e00442e0806b0c2e185430885df0772067c0e7863d124e238c04a8093030219644bb41cf91e224c404a809313aa19644bf419f8022170403585df077204fc34884f70346069c7288e2f0486067c46f892512e6025432c89a8833f00442e0806b0c22177c0d28e4109ee0114289861714e2073c0e686ed0e9e0efc1cb819f188239a209fc0110b8201ac27b81a50346069c1fa832d0bbe17ec56b83b91c82394471781f30486154410984bb027e223448a890323660c1c2a74213834a390427b89a712ee29c40e682130e9e0a0c4c44551834a390427b89b312fa29c40e682130e9e263c141c3bf050504fe2a884bb1126467c09f432d834a004403581a3042e25644ae88fb11ae2a344b48b511126467c19643b9834a068c1dc463b8af6080223fc5f1022e11fc3ed45c1808a17c42e985570c16132426783aa8b271af435d805f0229147636e876089ef04ac02244d793e627942c989eb0b6a135c27b413d867204f466844f78a3a13dc8d58860833326ac4c2866f136d065e0cc819711a1) (ReplayFast.packedGroup 6 0x18c09f80930c2e004430885c7029f1bac4728136829b01140d481a7150d04fe02280130352069c0b4816f07320dd2031c5f10026018c0c4813f0c16064c2e3816f02830ebc1bf413f8312018c008813f0aaa04c209fc5f30312018c049813f0fa615a209fc0110aae04c2031c5f100c6063427f40638be20f44049806d0022004c09f81410c16050c0a6816702de16c42e38137076a018a0a6c3d302860f441ea806d0022004c39383af026e171c0b485b100c72ad403180c28283185c2b0814e827f17c427f83d507a6185c00880130be6054409e86c5021a059c0b485c7075e04da09ec0110026042c0b3816908e604f2049c04b08f6024c5a9413d8b8e04da049c6bb0d72024c2f8847b027a158c3058407009601b400881a5034e028c2d9843b07f2196c240813f00c60a1415a83ef031a030a09fc0450022004c0d481a7022e01a460387ff07aa0dd4972413d8be2158c305804b008a069400981a90346069c547821500ce0f541fc811709020dd460392e481cb01b40d281a708ba039416d8ad51e7209a479440e5808a068c0d38fb5008e3eac7e58fbd092e3e42059c06d002618549644093835217c400881a500260e641c6816702da1734049860a81371734619860a8127156438292f680db0394059809b012601b42f8855e81cb024c8f440b38126292404980b300da17c400880130c2a04c40c5815701ca36b42af40e580da012c04980b3002204c409a85dd0dbe062c308841b09420a2c262839a812701b42f887b50126178a059ca49016502e60a080e4816701b42b385f123d2182c049c8e701260e2c04dc013031617240b44093808a00440d481a70316239c09b83af06e901b604d806d0172185c008813d1116024c19e8343026a15543624093827a02e4445809301660acc1a6413d816620c404940b38166024c03685f30c0202e430b80110c22106c04d806b026204d42b48849094e062434184f10cf61bac2a280fd170e049630886170dd6004420d8045034a06a40d381251c823a0c72f8e691d02394473c8359072d04960d281a3034e067c30d8e2304d2389204dc06d01722c12049c06d01722c140598093017212140088131030a026a059c0b91491024e0368045002204f4049855b0a52218a049c13d00da17cc0228011012630a46cc81368127184400880b908360114092806d0c02185c00981a9034e1bc41908849160a01bc6ee813101d60f7415583750126206c059816c8127004c30a809308b504f603686170c2204f429486ea827b01b42f986010172004430a8611027a156c0a5841b16461a1c253413d802202e40368125025a18442f98601034a18540d4851f1bba2c8c1ea8687064a129c2938134825b18041f1814d1bb9049630880b900da17cc30080450022069430a81a3042e052c21a851f21620cf409781350a52129c6cc868680db02e42f8806d031604b204dc045002206940d3806b11a62a3c0e780fd1c823a0c728822f06b200ac1e0406d8172004c0368393013501b605c801300da026e0b3816f10ee0fd2036c0b9008a17c400881a50352068c0d3813d0b9e182c26284c1098e026c097806d042a03c61ea83dd06e901b630b801100da0544078810b021a1b12078c045002606a40d380bb01e20e2454083d506e9026e02280110352069c09283af00d60dd4547838b071222a40e780fd0136381209ec0b90be2185c0088611026e0a4437591e90e5502e62f88617002218443da84c301721cac30586eb0316065447340b9817210e45474115871e065c07c811502ae0a3409e890f12262444486813f11a10a361c789eb13ca27dc4f988f1027f12fc2cf40b98be21ed4008856502620624574855d0a7e011430b81a50352068c30888eb06760c9436586eb247a2a14333813f07de0bf414680f9022a055c05c84d7066e1bfc09e88a51226223c31c8692870f01140d481a7070e0dd2341c0450c2e06940d486110d0642c4375832491d7157430b86c48abf157c30548e7802617242eb816e872701140d481a707a60f6c1ba413f872604fa472c011034a06a462248e387aa0f4c1a648e1805e450488248df837628ca46ec011034a18540d38611050a02d455348db95e204ba46cc1a50c2a069c3088285158242c4517868491ab49540dd897491a700440d281a9034601ac10b81cf01fa397a467c98b131a0ff44c448bd8be20fdc1fc85571179233630d901884a31854308868f04a1232e30d90688dc300bc2119151055917562ea86e08b7318840d285b8918f09b419a4385821e17541c248c18892460c8fc48a1805a4772275c2430f310e7e03f822a814f00e42988b4b082e0e7c307842d0b9a029c275489f8a6200e42d248959c7e39e40fb8e2c912712d4438487b899e28aa42ec66704e221723b7c58b21860f6224acbc322b2172424a8a028dcf2f0c3b791588b870c1c43d45a58b8604da274c5a509920fc421786e709d116962d285a909d122460c283c0911b11bc04481050829222e018806e90d300dc01882168cef11e41fa446b886e182a0a3c46b028d11c604484710c860224502845888e3190c23884670cee28b2205c64308aa11b43748a1908ae102c515486395e2366409747d5883e2ad22dcc6a50d0115e628083468a5b11f448043c58d5e182c2bc852d09dd0e7e86085310c1e1fd21adc02b00fa)) (q (ReplayFast.packedGroup 6 0x11e023804b0026018426483f708ca11e402f82a708290186023804b0c0201b4009861508b2017c0b781690726084a02fc04b00be17d402285f10c2e16442718a3680bf011c02586010bea01b402285f10c2e00440d280130c2a069c30881370b4a017c26484cf08b20184344923f00de05bc535859080c3012c26881a7034a0a1403680c280bf017c25b804a80bf011c0088137009618042d2806d0c2206940098615034e017c344923f00de477c0b3405f808e004409b833f009618042d2806d0bea01140d281a7050a017c190875f0a9a01b40618061019605d44aa405f834e069403682850522239438e83d501d2030a023c04b0c0201b40228011034a069c3088185023a062408f841d00be018c1f181fb02a2026c6cc8093050a153402380ad201a41048438269119d011e0d381a5050a01b40088611083a012c02280130c2a132422c80b1151e14140238ff1201e3fe43a590008163004c03686150096132422c841f034a069c8069041210e4264134807b091645fa04dc04b0bea01b40228617034a18540d386110dea1d7c344911922da0256264866080c7017c0368611023e062408e804b0bea011430b81a50c2a069c14080630dea1bc43af8ad30d12133c8b64063834e047408f805f034a068c4918189050201146cc8095008e4bbc03680110c2210740d48cad00c601ec8068fe51c863fc47c0809b003605141f7850505f205ec800811901ee146c2788c6a808f06a40d38063016202cc96f8269008e0c1c72981f512b102ce4c985e5130902c60d181a71d0a410453e8fc880c701b40088611083a012c00986150a9a06640b884cf0996264c4c5898d119e116424786d320e9017e08f8189023a050c02f8062815b4bc41c1409b808a06940d481a3034e4bbc7f28f291fe23e04807807b01e60084016806985b60d6451040638c2e184437a804b00da01140d286150352068c0d381fb0d0a0a142a692f107063dc480690ab20d641047e480f30042495202fc06d0c22012c2fa80450c2e069430a81a7015a1d7c158868905020a8c21b80c4809717c4025806900c6017c658814b0b7d017e03686110c2a026c46c868f00be0f5431b80130096047402f83af02ce0cfc03181430352068c1e882fd00da026c46c80110c2201a420e85f10296182c05982510bb6160c30a868f018602c403080e480bf004c025811d017e059c308809b00da236403181430c2a1a3c02f80bd1bae1f8432e40bd8be2018c0258143023a004c05f816701de0f743ed80e7090202f2077c61101360694025833f00c601b446c80110c2a1a3c02f81a3042a31dc32f40bf8c2201a404d81a9034a012c19f806d11b2004420e85f100c6052c30580b304a204742ed85830286185434780450346069c037847306ea0e2410a8c770a9a039204dc04b067e018c2f880130296047430585cb02de05a40378a5a80c7026c034804b00be17c430b832f017e03bc078860b02a2018c08586c681e302fc8e3804a81df02fc02585f101de471c30540ef80de02fc034809b065e012c00885f30316054409b813d14b6046205fc06901360cbc0368011009617c40d281a70ac232ac305810d0316018c09b806f247e03bc061409b80d2012c2f8801101361584305818b026e169419f8291021a018a04dc069009601b42f8801107ee1594305818b153204dc2d2833f05221c7407580c2812b01b402281a50c2a069c308818b0312126a049c06d008a185430886890d0a366454c40698096017c2f886170026156c30585d30b8e05bc0b4839307162abc36380690be2012c2ad860b0b8e174c009816f02d20e2c0868ab50fb501a62f8804b0ab6182c2e385d3008a004c0b78a6700de01b444180c2809706940d180930096026c034821500df01140d481a701e101a604985f100d2157c049804b0be61c2c0c5801100d201bc04d806d017e025441880c2817f062c04d805f00da011430a81a9034e16cc05f83750712197a05fc01100d201bc04d806d07aa0ebc077818101fd01a604980690be2158c305804b00da004438580a3087501a62f880930ac6182c04d805f002201a40a080450c2e004c0d481a706ea0e1c1ee838b07121b1c3ff83f1017d026e009809b02de17c42df8c330125026e04985f101360452049c05f0c2e1b04049818b140502c60d181a7072a02c41e34093808a004400981a9034e04540b4816f0716024a08ac1931432229a069c2db1441024e1ba83af025d018e00992e480bf01140698063024a1d7436585f10c1614fc3af814d012601b400986150352068c308812b025a05b41cc814f0d7e055c55782fd07de1a74344852900be04520abc0450c2e0cec45e80ac829f018c04980d3024a0fb2096c12d00c6034c09280450be2053c2c8412d8126018c06981250be2182c022812d0eb9053e03180d3024a04fe2f882ea825701142f8813f025a04ac2c8412d8c2e2a7c29183cb09fa15a2095c0130ff504962ec85cb027d034e0a780d3024a174c45e4125824a053c2f8818b0bce182a069c125029e17c4008818d0316034c09a4125829e018c049806d0be20044095833d067e055c278818d03162374305855d09fa222c09680fd024906362e982008257185c0d281a90c220c9409586ea82af185c19d86c4829f018c0498157029e080445e814f8c2e0044308814e82af) (q (ReplayFast.packedGroup 6 0x133208fc77721760c1c08f81d68ac31cd484043978c363d6c1cb90948abf41cc9269070896f41d425b90708997132c810835f1dc915660158f2f24923d122aac61b1ea1153657a87e88a8b2bd41d5453fa26e284a071c48b04d2038a1b7ce5b06de380229ac61b205d14a60dd81b70f31106e30d8f5a871718141c58156835f20a486384ba8127055c049841a81c7038c93a81af107a42ec45a42eb85d60eaa0d9c1b31b61148e30d90828a3f186c73845058c363bca27fc61b1d0113f630d909489c7186c82a44d780561da41d5436f81060dba267c61f02a913361839175224d0dbe358836e899700ac83881f706521c0c13086f32041131e30d909c8983072c0fa8894897f1aa43118124896f07dc0eb44ab8c36424a24dc61b20e1125e30d908a88f300ac23c447b802e44e21d2c02b002e036421181f901c1090628d92b283e709ac015807b242610e494187030eee49340368241074a221c0f9913b1bbe0b741f5442b885620d43eb447989222d5c1d5446b88da491a21bc089086d0ef62c7924706e618c4387865b0fa20ef43c4445d8c364092223c0390029111601c8198887301ec01582690f5110de2c7921906e20054093816e886b1e0c1d5443380f6231a20ec4910e9e1c9451f441b892209c4600917f05fe1cc21f2c3e50f25101e7c483d71f210ffe757801d1e2d0fb640a8df700323a2a1f2d10d105a146c45c43df9d46005c71243cb802e3ac20ffc26b03fe0cd21e3cea3003a3c2a1dfcea7003a3c3a1d5c7e90ff21d9a1d1c4850ad616da1cec02f226a2ee21cdc0211d3908ce2368dcb15da15ac242823287330614099439785b623f21cac61b1ec50e4e30d8f36871f186c77d438d8c363b72058c82d221a02c426e438983ea13aa09dc38902750e2e18e9120871306c490943878c3639e21c1c61b20690636311818c8703186c767437f8c3639421bac01f06bd0d3623786e719450d0e30d8ee8868300ac90981b10e050cfe30d904a867b00ac38143378c36426a197c61b20b90c4601a806a861707d42d7929c85fb09c42a842eba1b649d2173c079003e07ea166c511068d0b1631786728587120437142b58106055a159c27116290a3e07a828e846b0c6c159803303da165c188823515cd0ace18d87ed016f02dc35e83f707f213242b1843a856301f4247829a81fb00ec07e91ae855f19ac10e42ab84c21542139c35904e50a9e288916d07f2107c22f84468547122489784f10ef10a7e01b80c6853715cc60d429187fe2efa146cc1b018a4832139c025003609ca141c0c5177d0a061ac827380fe49ec5de8334808f1ac401b8319008e2e2a128c2190fb108be4219274842b122420242139822112c278883d11120fda05bc6ad016e0b42100c07f10a247e20ffc35107c907ee6e292328023004436641cf80220c2a0dac0110bfd06a60088c6e834f00444b141a58022255a0d1c01107bd067e00892a08333004452b419780221f8a0cac0112199064e0089168831b00448cd4181802243da0bac011216505c6008879082db00445944167802244020abc0112225055600891da82a7004444c414f80221ad20a6c01117c1005600880148137004430c4093883e026c049414184860b0a09ec0f70a360c344268bbe82631224254412d80221a02095c0350bbd04960089192823f06d45fa411d80221a9c3404115810621ba086c02f04d612240ec8bdf0fc9042e015876881ff19041278721163103f613d8621007617843a9874d04e60952078cb5d105d03be17d91530a221ec2029c13503de014a074c03705cd039e31286ed0702465c88e40e589022fe2065c01122dd031e356831b0bf5031624291d8818707bc3a6851904c20bfc36a406785f645b403391e0817f005c3c240bd8c4610c401a841b0ba214d43e940b98a7619f204ac431012902ce95483ab016330e469c40af98d630e446240ad860e2fd43c182d30fd2071c0f781d68137111404d89b0812b11144d8809501370abc141409580221f8c049c15300ad01be104803302ee16140f3406d80564a22035c01103fd018e21c846a80c3122413586e08097009c3614047815e0b32022c36d0c09004e5d3920c8023012c0fd804b0536018c022804700da06940d382850a9a01840d381a5050a01b40088013034601bc035809280df069c0d2828500da004400981a300de024e10b817511ae2584063872280df004c03686150096132422c841f095606940d181a7007a0d0421988e30e520aa410a83db07260cf412f839d02aa023414f80b90d290186023804b002218540378a8f012a01aa022c04b0bea01143af83bf00c101be023804b0c2a01bc04a80fc80df011c025834100c6069c0d2806d050a01bc0c480c280df069c0d28285009617d403680450352068c3af854d1c8638c47308e531d0e0d64134898715aa0e1c4c1406380da069430a81a70c221a1434483bd074601b4022804b0bea185430886850d12011c00881a50346069c26484cd00d60b1407e8063026a0bfc3dd81cf11a63904741873f1ca1018e02584cd008e13240d3806d0346184430a8689034a004403582c501fa1a141de81a9008a2b041ba91190bea241c36e8533039e234c73c8e2f1c823a0c72880f706b22352030c047008a004446d8130808f012c1d0804680bf017c849848b2101017e248848f20e1) (ReplayFast.packedGroup 6 0xd7603f80791d9d0ca624482a685af08fc1a8857e857703dc057426f81ea07620ffc48904d62baa0f9c56b021d07c607a8f4083b31e040ff4197805e43542978c7b107a107c28990bb06dd05f639688c90e6505e603a85048277007c0108e96826701d47724127803e0084748405d824e14a402e412780ba049c315805d0253049c00d816d06fd049e00d801f0702021c0ab85808247441447087e908822e2202ec05d08d61c340938129024604ec2bc84968253049c1fd802b00ba11ac094813300fa122c0bc80f303b20c1c15d817d010e0dcc26d81970e6a00540ab828b10d21304598417d81e605f20ecc46b0266122c0be863109b6186c1308f631802107c8b6417d8c3640d44d18f3682f300ac099807d039612dc3b488211b8a1fa4289884518fe05f439a81790c3617642b4909a82f340d492690368267125c26d85348253049c015805d01ee04a4099807d091617e43b488210eee150c3f4851722760764551873502f209c430d903a82f300ac194817883b300ac3bb913b0c62186c1308178826711ac015805d024e04a427e86a901ee0fec0e5873503b2193c04386310e1e186c3ee85d90542424c02f856b0b120a240ab91311a96062419088e90b06144c377813300ea1aec35c8ad307ce3bca0ecc3fb0516072c8179031050a07dc926827109222c6c0398157042d065e1538f6682fb40e4043819702ae39f20bcc02b152a076406a80d1060a061c25e842a825303dc28d80b1060e03dc015870d0fd2202444e81d703b236c489386d903e2098413782d70eca18c41ae80550935049e02e846b02fa04a4093846b02f20d7c01584c70e6a02f4260861b03e6050484d435f84d24aec3f290c70872076c30d812703e7161477d417984d201ec01580f706be1e0c3f492bb065212fc0a98f02825304a40f980f701e60e5c354821f18fe29ac0bc421f81ee1b6a0f9c26900f6087c01587830fd20ca4265908303e61582094c26900f600ac95d87e90fca1e0c86380f701e611440ed861b1dd241e40948f5088a341bc4d18f4c872f41f44d18f5483e7123c0f9417d80ba0e5c228817d010e136c30d844720f105f62af84b701e605f44d18382896f01f408587e9101212da228c3970056017407b810b0fd2163432783730c62186c0cb85a708a21aa42ee45a7810e055c734458d80fa03dc08587e9101212dc2afc45d097e2a8a25bc02b0e1a0c1c47e81d7224e076416b81f103ee0984137863106ba01546be849b902620621cbc05d08d60e5c03a85350c3618ac7794397872e126c21cc127092d0e5e015849b01ee0e5c27e86a90872478c2ee44398cce160c05e855e872f1e0c3f486cb03ae12dc1cb81f703ea20cc738412384d2122c09d835b060a10e415d842702461ce451f443980560df421c873911e516160a9907882f314cc7aa412982f2020463f814d02521dca2acc185259904ee134807b01ee04ea26dc373010e16342c28c7e84fb19fc13e436f93622714572419783ea4884318417d9e623cd4093c53118fd038e2d3816e80bb11ac0be81270036008400f836f032e017405d814d01c6156401a8b0681c705e404082690002122c071856b09b622ca2acd04b03ee1e6411f8481097102ee00f838c80bb3b6472d8081029a05e455a848100ba02ea0cbc21f1e823a447098081032e3cfc2a6855886df006c010801f000600042e6836f0bbe178c2f283730c621c741308185065205b43f481530f5a396424580d48bcb05b472445e382da397a2efc01f0cda1efc763436fa02a3b640b6836e8b9b3a440b68e1289b705a41a88890824f186c90c82ff02fa008400f88df06e248644ca8f371d9e0534093871c881b03d47a243a98c82468c95c845f0d2222da0bec3a909b605f430d840c8aff369c64391a2881b417463f85130b1a1abc2bf85330c761cf4096810f20961d5c3aa840d17fa117c389457f98fe163429985cc82fb186c0be86a90752136c0e5857f203205d42d8c70f048e18c42df82888aff1aa40ba9065091e07cc07a82cd1e8905f626d83a90c3615fc833817d20320dcc228863082fb05f431d904a8aff186c83390650afe174c80c457f891e05f40f9904b01ea00e47a2814d1dba13ac0fa88331cbd0ea626d921905fe0f344ca86b10c821c34015861b0afe40d413485b120f217744ca903524320bfc1b886b10c820c2411f8c1f0752026a2bfd21905fe186c1b889950c821c342ef85b10916181481e87750a3620ac41088e1113603d40f783c90c0e3cdc4d8857f0b12018a2efc5df0c360dc44ca86b10bc60eac08580f5183e1e947a845e3839e40922efc3710c0a07922eec6230135079690c8b6b0c821cf40f244db88d6138c320846b132a48641b883cd05fe177430d902f2116315c3f487e70c0a20b4886889b212a34e428d841f0c0e15ac61b84da8bbb486417f89950c3640bc8388a3304863bcc01c8d2c82fb09a424587750a3620a40be81b121b1176e07a8c1a8bb3021c1b9863125ae1c3a2e9c73d0d4619041b9863115ee1cbc2df87608b9b369c464810e8b971a446ef45bf8c821a8c2d9c73d11d116c6245835a8b3f00d40a64597891e0d6a2c2c9ad0029139e22f8c1d09cd03fe24086f3049e03fc0968679197d14b62479216878b1abc1d0852d146e13ec1e245838616493473845698ad62b822b3d1431016)))) (q (q (ReplayFast.packedGroup 6 0x186c6f38de9215215cc5df91f9183611242a085bb095a166425940fd858e004c07b807d00560e1a009c01308a60b1c07b801301fa00ec313801b07c215cc30d92c3215103f600980c5856e052427f401380720b1c07e821d018a03dc009435f848632ea009c01b00fa009430d8785201621142b9801315c2187c8034251a3120fe210ec0fd018a094430d82db0c4e006c16380f7056e052403e802507c21dec5fa857322e20bfc28c81ed0aee053410e82611e0a2ebc06c81850199094631380fd018a006c16380f7004a0944140861b1ede14440a683f91e0a117c1f44251858e03dc062801b0c4e0f8430d8573107e1a5207ec0c52586186c128861b058e03dc320863b058603f41178ebe84a30d7c7eb40fd899e401a062c2b70292031401d8afc818b0adc0a4861b1c82186c35780c505b6094416382b702923a0c07e85731cfe1914349855084a30b1c07b82b702923a0c728807f06b232ec121814d1c09031615b81491c820b1c41f8627056e05247418e511c3603142888e7f07f243c412846af8c360adc0a492c31c81094623e82508d37144454d43e180fa0094009c0131835031607b8359018908be13680250b4103162b9874507c203141174695a58640fa1b1c07900fe37ea0b4c3630fb605a2349c261010e2042340c0250ed10e1e0db811e858f0c243408059070e0adc0a48e2d1f1a3eec04a87c11f821f941ac82c68d072e8c588468180b20e1c7be862700720adc0a486811f7e0abe19184db0aee0abc3f7468180b20e1c34080f31e26057c21786271f1a4b0c2888fc107f20d6423e87d9043212143d98fbc8d03016415b8149070e38b40a98eab002e3e3403f8681004e1ddc85d87c11f751a0602c8387056e0524716802500b20e1c7be803b0c4e0adc0a48e2d02a63aac00b8f8d05024b0c7e04387856e0524341868102a61a4c30d838703ea01642758efa8d27016433b46838d061a0430d868f00fe00ec31380591df6090c961909f06b208a43fc87a304e603cc7b185110f920fe2347c03b02991a1603f8ae1091e09b49678a968ab301e401285930ab2306a341c2b702920e1e02c83868d0301641c145a98f4e034220bc02b0cc90c960158781257508961ac822483a703dc1ba8504835b0e840be418b84d603dc183880703a505262f08431230200d41fb87c3035a16a40a581490742182c29b818b082e04dc2e483248cff186c75f467d8c46219a2e6c02b257617343c0467b80fe03dc60891f90192213c86386548c571fe4404862b0ca90a362b9828c8ce315cc2a8411985f205ec08c45158c5e19c20bec5a90a0e22ec39e8a03082e171c0be4173805614540b98bf48cf3417430d8f9a812b025402e8fba8cef3df4334c61b1ffd198e7fb861b1ef5194e03f80791d6918e65308fd2846f098411b415984c233cc5d6405982b20162112c02b044918de19a88090c570984331461983062f3424c886c8c2f186c7fb46158c36425a308c03b033118061ac84328bff15dc28c866921e9177e2ef8019003a381a2fdce4700363e122f3c42d0ced17962f28019003a37f22f2ce13002e3a422f1c37f1c26006c786437f80420dfa2efce9b002e38722eece8d002e383a1f6c3ed102a006c0108df4844b09a411245cd860e00140008a33047e4c9a2d6c5ab1c12007470f45ab802e006474e41b7800a000418381b7037a48d40eb45319d66005c71a44ef860e4c9a1cbc7e90ff24992053c1c70f16072202cc0390a6201641cb860f09de029c51b45a791fa05cc0eb44cd810e13322cdd21317fe0cf22cbc07d0056123c92943af8c8a08ea192c325075e06940b542779f42186c833420d87de09dc10644fb8c9608ea053ca6b0b3613ec05385a48b1b12143844585807620fa2c1c14d1e05157e40487f90abd160630d8fe2896f12dc1368513231615422b0c3590e01157e1ac8b688a9b00ac5774299896a0a622a4c6a7161d0e9603a83a4816703dc059453f8dce0fd2292c46507f114862c5888c834b16b40d240c78c4a031a033c06725b10996236826489ef189c27b44e98c461492272c641257105660ac876e853f189414f44db8c4a4ca202ec1ab00b9132e26185aa86970d2c3fe433b867622aa14cc5490531019618c8064897b190437143978a621fd41cb91788477295411d83b514b112de24784b709ca1eca25bd0af11020d8224dc26d0aa1114613090ef0cc50e5e01c853100b214842748653113e175c1cb442b830a2bea1cbc9010df10e061b08ced0975076e136836119da076a04bc7351f41025602e81cb072e025c01c801502a63aac00e80171e260254716409780ba0e5c04b8f8d061300e441f409780ba025c7cd83091f7e0c1c2158fbd0e1a165a184c4bf072d025e02e842b1f7a0e04247827100fa00ac358805d07560bac3d690db0ad60fac06a852d24320dc40c282ff02de0c2404080971d55110671680171d5510e617f835a885718ec1cbc05d1f4e0e5c7de805d08563e3421c8489240e1b82215caf507cf09ac244802f0fd222141628c24872f01741cb8f9b1f4e1cd47df830707ce3e3421584398f7e38b2215c4230a7e230a1f3c54d25750e5e02e8fa700ba26547c686b10a890e064ca8f8c8483120455a83f9083e13c4120437f8032389a1b7caf70a0e168a065c0cb0e7a1a6c38942c38c820b0a1afc63b0ba5) (ReplayFast.packedGroup 6 0x1224018816d1d56026400287050656034406d80dd021a1ad47df410d84da12243d985510dda04341aa856f0ae20c0a109c26d00fe00cc0638fbf005a12245bd87051f8203545f1820b830a144c5a341ff84160a74018816d005a084c0ff848900fe0a9a109c31d0c0a472c1a8841d097107fe1098f0903fe3c6214ec16d0539082e01983fb029a0a74063831904160de401682128417082c02b8acd15c9084e03f80f504260f9c758429d80fe1224752802d04260a9c7864213891203d414e404385a2010c716830104263df2195cfc108724862180c0371c5a0534755802909120dfa021c2d101260cac021830080c30f2c71940438da212241c880610d5a18148e5835100861adc25c878d09b211e225cc4011f09010e25c878d0ae6010c71a44b9880217ea1c8c6d100fe146c85c90d7105615ac44d83910c82181a1c8c51b217220a489490c722e20e44040868483ff146c09881ff17663c6a030cf831c6601847e243018da201fc2448e271eee0c041358f0d0e0a034406c8ea5156a120420f851d047e12e2195c32b05a110062b9870087cf146c151432b81260cac14f803709122dec0a683911c663ac4014837e872301fc24481310e5638d4759800906ff09b438280d907d50de614f8f1902622dec78d432b9c4e00a4244803704da1c141f580d9060b053475243019c4e00a4244837f01ea1ada168c093055e3e641fd81a31f620a7c7db851b06321a9c16883510e9d010e248826b0052214c1d5882f0f5a101402183ea85bf12441368be284df006413742dd95ea1fe214ec01d0d6d097e43a82ff0839024e5228092834b3ee43a38fb6832f291c0f64167802e0b7a049c1a51f1a0abc7d8807f02ce3df412f816d1d56026404986fe81331224017807f15ea1adc3fc801d18323c4c04c819684bf06947c681671efa0abc7d88e2d042701847dd41a582ce0abc0d28f8b1eea12241388af50fd222143be86730c5e3e3a101c6951f1d06960b381a504be01fc244803d01ee1004109802f04d60a8c93b851704d6122439c8af50fd222141f388b518ae19d4195829d060a1d241c8820284bf059c15781a50bd23dea0d2c167034a01fc24482af07f60a2c142821304d649dc12f873915ea1a443f487f907ce315c8818a97060a0c0411f837905ba32fc52684810e3d097e27f8fc684271224136873915ea49dc34887f909ca3e120d2c2af1ef60abc715826b09221b847d94167855e059c7c58f8d01ee084c7ca849f1f26146c12f815700e6069212fc51b055e3e2c712825f005201e40728ea2842703dc1578f8b091215cc03e802d0425059e0b382af1f6215dc57a87390ff21a44272c4bb047e1392382d171227620a441e8b5a8d6f01fc4798b591771170689c8fba8aef3f041ac8fb115ea1fe454b416781ee1cc40b3849f0912100416684bd05863c6422f8eb1003a00b4479440180fe122428d877909e21374426884f219244a435b840084bf03dc39541a5805a0a8a0b3c731091201fc07b872b0e7e1a840b383590ae6170422584f10e3221020b3c73109121c94019807f01ee1cac39f86a10c4a0e847e3911d0646136c2bb80e70e0a05b40b38eb312120a1c39c823104be26e4316851121e60694520822c8e7f1d4c7e6472b8912146c3bc84f1005a44ba392c731055e1cac39280290e7d1c962448e350e4a49da39fc07f09120a9c350862501ee1d841ac873e8ec33c6c00c875fa2723f1a3aec57304251cae244872b0ea709b493b473181ee0abc398849f068e3edc27884dd109a43243754731855e3ee41ac87311f6e1894350873f81ee124403d826d152e1d3c56f87f30a2647fa39cc48915ea22146ef47339c5604c4719473186b2146c3a7472b9f723f047e68e35091201fc07b851b00520a9c5dd872980323c6a393c51b08da2fe2119c08904651c96130911c8e4700dc0cc4721806e0532389c03303311c0e01487028e1700a400b87098a3602ba381c017015d1bfe07980f71e25012e85d804a8deb1a9453546f181b238b2376c02f092209c45f142b389220aca36ec2b7087a1b740d146eb89222282373c4911bbd1b8e1a88b848dbf1ddc3bf90c9221608ca36ec83b020d12b689684dc880f09d43b541a3895a068c7d28f79148a3e9c3248f970d4e04844828f0f1d4e0efc07a8a890fd21fe4333876709f6101a0d1c4ad055e29147bd8fb31f3204847888fb103463edc28d802f0dbe107c2118ab51c563aa436e886e8dbf3ec47cc86a7005e47ec41784fb1f16214c7cc46d9805a1b6236ec0730d811b6603a86c08dab022428446cd81ea0e8e6e583a315d91b1e35384fa8d8744341d546c181ea007405746bb803a2a2235cd14b217a22d2357c7c707e912b62568693055e3e947cc86af1f691ad6302831d06a21072357c6af1f164a94353823a8d5f3ecc2598e2b0bd33ecc248807b02da3aa40498f1101ea007419e86350bd11a562598e248d2729141578fb08b0711b464044ff896638d2267c00f15da1ef48d48a2a8967124413886e0895b3dec157c0890ff503f601484231189035e00982b70292188c01d82ae818b035c8f5401380260b1c15b814901fa031401184ff00fa006c02e80f70f0a186c42a88452152114e8fc8573043b13c412840c581fa004c16380c500f2186c2c140c580ba03dc1fd80c50036009c3c28855108a)) (q (ReplayFast.packedGroup 6 0x164c0c281690b9216420b4c08702d205ba061c77710fa2ce420f8fb3018603820a3c627007620e424c86e9028e45642be860b085e149c0c141478c32149c0a344e78076189c7dc8e35004a01ac40b88391d660984242838a89b301047d2804b008238a47d38f0f010e023c01283010b0e0f7625c83dd1d4d12e61938cfd094d0f760208025060215ac332910b09be13c429284a715d90c068ac8b0108be11bc2428ea700ea2b8c1808166809701041ee84d90972012a26dcf0b0032389226cc14909b1012e1ee808f09b6139c02584019f363e8c9398e2680970b1c025857308023694712404b9f2a3e1471a807f004e1ddc0258fc689cf136c1ee808f0c4e00ec2738f9b1f4613b471344e78076189c16384e71f2a3894276c57307c1139e163840109cb01fc71a8025091e09b4340877702ce23cc3fc913b1d66117c25d920101a1136e1ee804109b33e5c7d78fa71f1210061ac840087bb01041ee84b3034e12e61f6815308e912ce7d28f110292006471544759e1e006471443dd811e01042058041011e0f742228474827f1f2c09f44759f2e3ebc7c492551ef1102e7d28f8b1f323ee40a48601004a38aa1eec089011e01041ee840b1b9613dc22a44519f2a38d4759807b04da0094989816687bb3e5c7d78f890c0200943b18e2887b311443bf43558e5238d218ec50109ce3202159c3e507d90a9634b8f0880832914020425d8ca2162c43983d91b5a129c27685208263189401b85ef026a19ac2f640918ca2024206ec5f30b9e175c2d24091849e11d437982a5171d01060488fbd01ba04c47da804104ba01147e4425d80821d2c4ca8fca8263037421e82b707f60c740d140dd812204c47de8041010e055c7188fb509163e7c07b80410ada3e0412e863104c2037212ecfb500fa122c1bf8fca826302447cf80910082022c0ab8e311f7a03dc1fd83551d5e15b47c083a51f85024612e80910082265412e8041167a04c2048c0911f360f747d88fc100822cf47be82b3008a3efa159c2b305fa22142b587ad0c0606142cb43dd887a0244349430381622272168c3f907ea13c420f912523f10246048804106060114098cf77010e055c71384b31f39024618182af0082021c0ab80910da212441f281311f6e3f347c18eb100f215cc13880d90b522b82098c4910a36370409888291f723e14759917100f22c9a098c51b02620b421c8c4f118210d6e00b8ea8812b11ac04a8fb084bb0d6c12e83dd072111e61388af50fd22214226c2c50ef91076043876287bb010495780410d52193c3878631054216cc144439180820e4404381571c5a15b41ee43918082021c07b804102ae0e441f2c481156a093c37989670bed0e460ab802d092215b41c883e51d4210746fb43e5805a124422683e51c5601d43ae43e589220f942598fb2889b3dec71183e58ae60f9220ec4b31d590f9603c801718350f767be84b31f750f2e328808b07a20f741448baa86b70104045835b0082022c6e543919c6a3acc7c28271071701d40b3435b95da113429f431d967e010212ec25d060601041de831d1f7e3df47d883070912176487d856b00fa1faa18ec0410e1e18c41508373010e03dc18e8fb702ae38cc2ec82890ad60eec6d2806100321c7478c431d81ee01042ec856b0eb10c06130823f26390a06017830084bb010412e8001000600141408087002a00dc18e835b1f9a3edc244837f98220de6278823086b7146c1f38fb905a31bb47bd428184ba0104595803700820fec0d3835500c20a041688fc086ab11bc193915919fa3142140c00500060004030851b0602388c3818ea084bb010412e808702ae0244014830305020c767e082d11f7d0a06020808702ae03dc1408fcd1c6649cc7db4281857601f47dc82811ef50aee28d82ba86072cf4020429789120a6a12ec04104ba0a5c7e08fbf0e460b461408f7c852f0b4414b430181ee194404583e485a31c9c40780751d610a765e18b010b0e051a14bc0f70082022c36f4281a50a447c1594213856e068a101c351052d07fe96580d482e312443d940c78066031a0b2c02d09222eea086c64302e1024e04492470b1e1052048ce2d0e6638d2029c32300a6136a047c6ff1f3603d47864041948a0102021c48b0d6d01060218fbd1f220abc7da8041021a00b4245807f02da3abc0498f8104d21c140688165011e0244319416580fe09a4016848b0e0a03540c286b701ea3c5c1c580571f920bfc254835a821b010c7188f91055e3ed40498f81091609a406ec6e11f85024e5bd829f1f961d2c7e4404180863ef47c882af1f6a3e7c02080f702da00b4245807f0d6e0a9c1ff404180863ef40218e31005203dc7c882af1f6a024c7c080dd04d21adc3828af507d61fa402040dd80860abc2458fb4812700a407b8fb500fe00dc0a68eaf002e024c7e4862505023f2c3548124812703dc3c2882f0eea3ed2021c043040607fc15780431f1612240498f8707f60a2c06e8f75050a09c40868f9310de472c30281651f2a15cc5cc41ff808607fc101ca451f1907fe02182af1f16024c7c380dd04063dd2086c4890a3604c45758bb31f29037614f8f9302622dec7ca40998a661aaa021ca4505a2024c02181ff01323e6a032c3190066031c0a1806515ca2ae45214099842602647be40db905e21145ad409984da00b46908d2500fe) (q (ReplayFast.packedGroup 6 0x3b32272c64f02aa188486e85d289b703cc07b8f4e89b3190c76c42c9803e0b22269c61b1e0912de31f812d0d0e175434444b380823eaa24cc0351f55114600f80211d2910e600f801b1c0110de00f801b1bfd10ae00f801b1c0510a6010801b1c310e6e00f839a883315ac30344018c821a8c1a3873d15ee280a1eecca5195220721dec42903cd0ebe28d887884cb09943f08420871700d47de4361806a3f2a128ca7b104e202427890db04a10d7e00f80211d250d5600f80211d3d0cae00f80211d1d0c9684882c720c50c0622f8c3c82c30d640b042c980ee451c0b040c381863e6a159c07706bd0a8630d8f6e8513035c29a426f85b60d6465a865484d711747c441ad8c3642120c1c07f06b246d4404880521b6431c456858d089505be30d903e82c7186c854416180ee2f22075c0f51e7d01b616d84d280973d8c07b8f44806b199c0258035079a00d402c8667008203ac7bc827100da012c359818314aa3e9417f807d091e43ec2a687e9030a436c2b4860281d701b401a86671686012a036c03500b2199c0208f891f5e012c0b18fad096e1b747d240358cce012c01a89950cce09aa01ac66700da0a240b0816f0862012c07586b10c820fdc1fa8431006a06b20b7c431006a188c37d85d1237e10620b0c1610512199c075870d009605bc7898f8d1efa3ec4716848f00320caa0b7c161051205bc7858f751f1e389426d8f8b01ea12620b7c66702c2012c14480eb0d621c34036826f054205bc90c848f08710a867848e2301ea1002137c66700963dec7888e2b00f600ac13741618cce0582023c627008d0a26333804b086e03aa0c1c36d1b42060c14942798c1e08ea135c0eb0556012a0ecc08706da0c644cb851904f2266a075c0eb1f1a3f04036804b04da01ec0b08f7d00560a247d8848f007202e40a68fbf1d560d8444288870f5a217c09586f101a103ae0b0806d01d607647858f951eea03d42b9807d091e00ac17e8c1b1f2602f426d41d9809601b40ec826b0ae6123c35382ea84d715cc136855101723e0a0eccf1b1f0a03d40ec801d06aa167c75941d98056123c2728d9d11e503ae07582891f1503ae0b08285009601b413580eb05123c4407a802b00f600e40a68ea9003a1a9c0ec4289888a01b2075c04b00da3dec78481a701ea09b471182a5004a2d744438e230dd200e405c814d1f063dfc10b8ea101d61d1406c8515147109ae78d8fb91f0a03d404481a7005601ec2288e3504de01ac23786130d5d0976136867082c301b402586270632265c87a91bb02c20b22062c03b0c4e0c642ff899680db012c062899500820a247bc825d009603147d38f891f4a01fc13586b11e1e03d490c837105fe123c03682eb0a9a0efc2b5842a8513031402581e59bd6079212ec0c5086e012a062c0411f4e3ebc06282890ae601047bc8f0f01ea012c1508f89010e055c12e42ab8d4e0eba150c573091e0bf417586ad1f590a2606282130095060e1508289185e05843cd40c580823e9c7d7804b018a3e942b986a7030603a47c4425d9c5211d46d240e98d4e03a411d418395c220f443e870106c20d445278fac818b010402580c5083a01047d38f0f01ea38a401283010b0e0104714808b1f4e3c3c07a83dc818b3ebc7c4871304da3e9c78780f51c5211d4012843316ba0d4404480c51f5a1ab452740c5910e4c4c58a404b818a15e402540c5818a052406287bf00820abc7d2804b1f12123c136807f097a0ea422f823f1be5059e23684bc818b059c71380250bc6023c02580c508d63e64247863104c20e2c1f28ea4818b389c0128f8704da01ec5ae87770ef6211489d90c7097608fc0c1848f0a5a0e2c1f5845f018a3a920c1c46b1f31059e0c1816704ba023c02582ab00fa0c9471184bf056601b41838e32864b0acc6d2856b0bb10aae0c1804b055609720b3c25d0306023c02580410556059c1f692590965059e1de81668557193c313815484bb09740c1808f00960aac1928e2509b63dd47c784998d0209c440f4325880201fc71184bf1c660c9416183ec880305bc012807f0f061e143fc8885108a123c25d852d1bbe08fc22f8691197d0aae02592c3030509760c1808f00960104961846b1c563dec7c584b31f6607fe0fc833c8307023c02580411c52009423a81830c620984043837304ba3e9403e848f1b4a1ddc2b5913b03fd09762c7830083073e2403d8b5d0f061ddc42287f9227612ec11f8f8904da11ac7d2848f0a5a0e2c1f5845f018a3a9a025ca45009505a6043805904b9030e1638fb08097030c3df804a82630c8c09840c382d2030c0b7c15307d9030e061808f0802030c0b4804b011e054c163816f030615cc1558e231bee01e40158da285570b1c0b7927303073e1471a8eb3004e01e43bb8fc721762a940cd8fcc82df0b1c043816f0ae6060c0cd86451c660aac4084183a4e60b1a0b7c03b0c4e021c71a8eb3004a123c1c58261147a47d20b4c0c3011e01047d38475008238a49398fae8187012c02080c309660d341f64147804a0e2a061c4d90096023c0618f0d1f32389c0a38f77069a3a9435d87e902021df2061c4d90096023c061817f02cf38ac7bd816707ca3aa20b3c02704e201d42ce8167060e121456e8fb68187139c0a38e2b004a3c4401d814d1d5201d406c8665113605a456e8fb70e8a030a0b4c48518f2) (ReplayFast.packedGroup 6 0x21c30d87fb211501ae034806b051b00b4114406b80d2021c035803702b901ae035828d057f1894940428d8c360a3403a8037029a3bca146c61b005a1ddc86490950dd6424a035c61b005a0a3403a865121ba0fec03587271e050a3601683fb0efe442c146428380ea3b2a12ac07b03a20412128cef71dea1cd477c422980fa07f63bb877b219244a45ad41b980fa122c14d41838846050c2fc8ed882f700b4248826d0cde12ea0a1c4230285057e31086490135050e0fe80e0826747ec61c84dc822700b407b807b0eee44ec5ae8887105e124413684330dd619d41ab80d481af18344824069873e01a406b81b904a2057c099862104fe050c8d8820d02f60be40894133806606647d28faf1f2e3e241ac84b304da1c042478573084e04cc7d3415f80d20e7c06b8251037200cc0af814d077d057e7cb8faf1f123c3c079803302b2069c7d2815f0932188478780f3006a0d6403d80331a2a19ec2b984f109e613d40c182ff03da0fe4130845f24ee152c114860884a310740dc42298b76121c1d386d308d1087e041815c837300dc06b80691c5206e400b814d1d4d06e61cf806901ae3e5c7d78e29004a2cf47c4815901ee057e5228fa682b30d6403d8601066a1dfc259826121de18840cb40d780d2035c01d80590c223e647cd839f1f4615cc0a48e270c4e05641f0808f0b0a06e401d83cf02be10bc61e847d043106e67c380591f3615cc7cf850109362e420acce27002e0c1206bc68f0292016403480d704520f5c06180f71002087c0dc800306b6005c0ac862b1d4506e601280f70076189c2768ea903723e2a114c05900d208a407b8723018508a606b805900d20e7c01d86270b0a1844061821f04523abc7da801709d908a6114835b002e15cc2b08ea2845349cc205421f9c56389403e81590c5506e603a835907b20cd206bc05900d20e7c01d86271f823acc71a80f700ea005c012878303723f2c1eb80d71f7106e602c8fc101ee16147ca826d028e12142478b39179a3ee42ab847082b315cc86d910d0506112a06bc8011f2a05641f08351013e09843a68bad096e1a7412a409f8ad60094006879f0eee44ec06c8147019a10fc0c2849d013d01a606b8069067d04ce2818c9e80d3291403441058ff2202415f81b9045101a606b821f00d102160b082430d0501a604280d7026601a4082861b204a41e483883590ae61c048408621236209fc10682511ea214440a192c084a315cc1ac807d05b60942137d10d0e3213c48fc406981ae02141cf813300d209bc180837b1cce3d3c811802506b21a6c1648ee686f7186c2b9837b003600942b9807d0d021e143bb8c1b1b921fe442a88450f2e121c24691f9089215042cc84f910b646ac41b8847084a118c06c8161009e35a42a3437b9c9638541ac8c3d0d36117c1dc81b914bd0c061cf80d7010a04cc034902b1eae39b461e869b08be0fa4777426fa0ee3994810801b004a01ec1ac81ad8f0642fc404889680d30084034807d035a0dec2b9826f004609ce3c28855108a087610e91f884df09bc18086210c3609ca1dcce4b1bfe0d6415942739cd209cc8124301804239ac180902684df00849398e4b04da09ba1bdc0211cce408c180c68106b20c02034c02120ee3994810802500f601a2180c8091a5d04ce20e813282bb192c13d92c7235e077c1dc823c826704cc04280d7073e06b430d815d07ca01f421b83011cd2009434088b120f21e1442288550ae62efc8fc8c1b089215042428599174213e43a1878f0e2e1c6c45f837b0e750c0603e84b9004a1e14422851524963d3c18092168a2b01f40128785108a15cc939844906023d4a25cc07d1cce39ac2b9848f18360c9e011883e82bb39947a683e5003645b461e8ee5083e117c07081b115c504ce3df83e50f7e041404280d70c3641e416d80211cd204cc4048d2f057a0d4417f8b3320e249cc8404133804a1e0c3408132820b035c1cf81ac810b203c082406b8ca2021423783270ec601ac870854f0b92057425c827b0525041606b851501e603dc30d8f51020a41e228ac51501ae0e7c30d90851dd20d6415982db0daa3d4228ac0d7051211721c6c56508750a36236808b178645643e5856b094e137c27885248513022c3fd40d78d1e035c28a828900b21844197838d0a420a3407a82430c363d1482a815f187a10b4217845f08fa37cc10c9064851b00940a4866d00f60a34271452182922c1a28ac0d70b0a2332144c39f1196035e308805901ae125c144839f0c2214841ac807b01ee145400d80250b5e18da28ac61102921452290c0d70c29145e07b927281c3009403a80e0851318442c2828889cb0f9421c439f89ca0e7c9618f9689cb4b0c1cf833e84330864529439f89ca4b0c1cf851717ca3e947d583a98c82123c136807b075208fc25d8df30fe6117c43e85cb2535145e28b8be50585145e1cf92c309ca186c7748be50486186c8389081097a117c6f9439fa5860e7c0088621059a12621cfd2c3073e291436d439f89ca4b0c1cf80110c420e8439e8264873f03dc1cf40e181b203821cfc07b00220444310834304862b2c2d787f90c3612ec8404093812636b496d415990121fe40ac839e8a2b035c28f45018076189c2ff8bac89ff00d434684f689cb139459e92c31f110d6e1ad8e2a89ef00d478b44e589ca4b0c22e44e780ea))))) (q (q (q (ReplayFast.packedGroup 6 0x1a4021804700d6186c83883a9210101ae4ca845c808f011c021406980862f1c0b34057884221ec1324043847a010c03581631f0e01ec7cd80690e463e642458057000a025c1bf8fa2812f01a4021806b02c61c8c7cc8057000a3e6c020821f012d015e01b8f871f36122c03d802d02f23e8c07285730e96023c93a8fa1029a0c8c88e883d1d4a098489d80d501a2061406c80571c4d03c600b8ea481cb00b40dc406b808601ac114806880d70a2c0ce806900860104310806b006603c413f91b1041a0afc03d802d0082188416880e51f62122c06d87871016195415382610dfe065a072c07b005a0fec07b8159057200b402081811f6e146c07282550a220462168c0411f823ee407b821f03023f3215fcf8b1f2a3e34146c07d05190ae6245837e851b08c407b848b072103c6021806b006603c2145c583034e01aa12acea9003a3c4211ec069008608a62dc804081e303c4034421f891600b4114406b8e4201a4021804100d6110410f823d06b6122c14580171d661d2c0309227223a0954751428b8916010471a874b00c2489c88e8e2504ab098493b423d8daa0fb210fc06b00d200b410f806900860d6c2458005005a010439a80610453146c1bc912e843f01a402180410e4e1cd4030406b80d200b4021806b00fa122c0ce821f1c5a08a415386fe845301a4245807d0086170210fc069091601f4016804301ee0a6c3af8e34833b01a4021817997ca0102035c069005a010c1fd806b0e463ee47d880f702c63e2c01b815882c700dc034804301e303c4020406b80d200b402180410e463ec4754807505761cd47db404380d612c402140bb874205e2035c163017601aa0b1c069033a040c0b1419d82c60abc03580210dea106a0b1c163008608a4035801f006606741c7821f04790676114806b00d2067412a848b000a000c1bf80210c361a6c7b7425589160014001837f003e134a0cec043055e01ac00f84b10a09058e11482af00d6010c034801f04aa00140018163033a122c1d08481156a0fe4049841f09e230440dec61b037640fc28e90a6833b058c1d084810126186c0de81bb212e2c24817416382c6007c15f819c82c7007c0b18255871e0e842408093047b186c0de81bb206a2c2484f4163847a122c002800104aa120416890df02c5095611e848b00060004153824986aa1d2c1cd423d803e1414010800109020fe4288823c84532f94114423d9ebe437c7ac4229858601ac0efc021003e186c1668e98833b186c0de81bb1d9e2c24782418398963b6a035ca4500d6010c1578069083a0ddc0c1832f01ea138c118861b0a223d120c1c02d0f0a186c06d905482f31204049406b948a01a40358179091601f4016828d01e6186c114417980fa00b407b81fc8127020c049406b808612c40354093849e1914525866080d701a40218033055e024c333806b092e03dc01980f1005a1e1413d811304aa186c1ac8be5212d044e0c0903281270abc24b82af02f20abc01680930c36424c089902e812703dc3c2809282bf01ec273406b80e601ec03a806a82bb00b43c28855105e28ac321846d083e0fe427884df0ad6067422b40938c361914144908b04f6437484a4043808601a4049848b0e42000c00082a707d9027600d801f000a000c000842b1c0e0f9c704409380860abc390843880a700dc029404380d2010c0498103013a0cbc0c08be5091601f401682a7091601f4016815d091601f4016874b0ae6176c7a4415da0da3d2c28d80f5177503c6043815c813b0274197848b00fa00b430d82a720d215cc2068c1a813b127c2e9861b20ca0ea480c40938086024c2c184e28127010c0498625021a138a049c0690086024c01680f10c4218fc0af82af20a641640c1814322da30f434d841f08be027476c91fb202a090c4cf88248307416428d8183202a01ec07e905483070f940c1905482bf396c36a815e81e3024c1fd80f122da30f434d82b908da3b6472d90530492415c145905920b6036428d874514ca1d6c53640f1805a08f40ef905320ae41640a1901501e21baa0efc0890c36077a0afce5b0112057a11ec02d010e0f9430d81df20a6415c82c8143253208f20efd05d20ce1b347a2415f9cba396c70986cd1cc5024e01683fb17ca057c1a382cd093e077c829905909e2024c904427b905e2154099423d8a3605920f8cc0f20bd077e242921d0491024e0a180890222163c90e864d0125050e0f89052813b021c0ef827b0cb208f43438d8506d21db2042c24302f5010e522804280d73b2c0ae8ef4808701a4035808500860274079848b00f600b415381431ed200dc0a68e9704670b740b0409d891601ec016800d11e60df40d685f910421e7c2b5859506a20d642a184b50b6a15d44358865108e0f74231824301b2164c04e81850939050e5f282cd07523d92021c02d01ee010a042c06b028608cc07b80f30e4639bc8488f59187a1a6c22f80851de108ce0a180f701e6057c1668f5882bf1a8c2c7921d02be127c1c2414380d201ac03d802d0286186c0d6835106b2427c6d3858f2115050e0168b5d10aa20bc03d81130c3606b41ac81430466425a0a1c85517ca0d1c24f84f1058613747838e8502864292035c06900d603cc07b8b3d1e6a00dc2888231033240b2114c2a71ec501ae034828d00d6186c157902e80d701a4016822900d6) (ReplayFast.packedGroup 6 0x31e01580c6819b187c08e40c782161e143f48855108a031c2b98f951c6a1f047e340c795421122062c0c5000a04840a48153016e0f7c29883590e8e452c288857300c2495c3fb40c587ae04840a4804f0056010c61e916d08be132421781530e3e0604063810b0f0a1fa442284490ae603147e68fa3154a38d2063c149042e03dc7d18e2701363a9410c857301b2473c51d40b781e2389a04dc1011c4d025e23e850f07f1025604d92748107020c2234065806a13fc92a8f90808f291402180471efa02547be83fb00ca068c0328f9b0d4e010457a83ab09f63e32032cfc1005a01040328fb1091601f415386ff15ea1fa43fc8809012e3e34325929f099a3efa04bc2690ca90196020819f1f7e1d1c7c6808b00ca142437f4065811601040cf8fbf060e192401682c1105a019420f8405090a29747558a8902ae1102032d16d19463c4c35d8eaa808f010c023809700ca02dc7bb80410c8e06545e08f831e1203d410f40b780ca025c023804301ee01043238195018d025e023804300ca01047c2874b1f061874935812c80cb0fec02181a30086011c0328f831ef600b439340658082067c7bd4047948a011c0328097016e033407a80e70a361dd4415889b0082191c03e848b005a0a9c5a28419011d039e7d08bc11e31033605b80cd0d46087c7d085451f25033635180410c8e122c0168155019a039c28d85b70322117c4ca8c3d011d039e4ca8fa0816f02dc07b807d043e2bd47c98fc50fd21fe413487c1045638cc1a883a1080103362b5837304fa18c205bc0f700fa122c016821f054e3c6405b8eb1003a07f204bc047012e019607380cd00ca1a9c08380e901ea046407f8f948233122c3a5857305d63e4a074c21f01d1041e03286a709f6010207fc5491e35039e24580f7019a03a43a581dd01ce09a47ca40e980fa122c1bf8fcc81cf010432580f7005a1dd4183882d01bf021c90a40d580fa0ae2023c04700860fec0d1846b012e3edc18380f708d61a8c02086471f660c34401884d224e0d4418183ae812f1cd4020404787f6010c0d180d5019a011c07b802d101e11b43938eb1012e30f40ae801d1e31035602183fb0346010432580cd005a03dc06a8fb7010e014206ac34d05020104325808b01ee00b4758807501aa1214580856b01ce3c6435d801d242a037c6e440e79d6201d4020864b005a45b40ab841f00c238cc46281d1001a485206ac2811d6201d4020864b011603dc01680d51e321aec00e92151776037e00681a71c6503568b68157083e018462f40cd83020102063c21f1f0502de07f804080a3159c13d404f80f601f47c5400d8a260bfc016800d0f2a1dec8b880d9009a0ff4028804f039a04e41cc80cc809b0bfc03a8017001a1e5406c81470b2607340c292b50099021603e848b005a17e44108785183616d42a188450ade224c227406b891615cc17540659f461d2c7d04047834a3e2a021c04300d60192021c047008601643598085008229ac24c4085810a010a032c043016e0192062cfc70ae63eca04dc83d22760faa04bc07b2525019602380410086025c2f080650931025e02380410086025c7d38fad1f560abc7d280e916f63e2412e8fae812f010c04b80c4810b18840834047948a011a034c6a705da461a023c047010a026c0348021008604841ca4069808602dc03440bb800a000425691fa80d301a401983fb008602ec31286ad06360b8c2f580df093e07b4073828707620b2c35e83f90462120422840bb80d20fec02180c701aa02ec55a841f00ca008430d81bb037a3db47b58f5b07023cda06ac01f07f614140328248818f0b0c0ef409b808e021438980698036000c00080690852026c737809d89160a9a04dc069101e10aa034c043053e010c05b801b000a000c0008069018e027404d80d51cea0ae474440d58a36087c73981791ced02761f2809d09c9031e00d801f0512031c40787fb0bfa381a063c01b003e203c6fd4069803600140018001008601a40b1809b018e061c74240c7843e147a04dce531caa0f9c72640858136021402180c7008602dc20e80330e2603541c1814d0c36422c84f909b213a076c77d40d580860e841b88400810b056404d80470232010c14f80d507060cdc0cb8e7d006e053477f80d90109065e02184910d4e186c84f86e30f65061e1368491005a2e2c1a883c104161d3a06ac1e50085026e021809b016f188408e409b8136011c05b8043018e00b438983fb0086035430d805f030e2a8c84a81210d6e03d47b64187805a0fec021876300e61c2407a80651eb61d2c7b740d596f6010a068c0f50b4102de20e809b82b2011c04d862500860c6c1fd8deb016e0a5204dcb3d008e026c0688aa30086186c852909502420ea47b690a901ea0392068c0d101a905e601682de81a3146c1fd80430c36017c4508b7b105245c443f80d121261d2c85340d587f6010c30d805f205e12a45bd903e81a301ec016826d2422034406a867516a217141d68857030d026e02383fb0086026c30784cf08da015c18c91950d7e0fcc2928ae90875026e02186430d4e026a0b1c9950085037e312930f01be08d2023c04702b3188408e8042808f011c035c29f0085011e157806b008e046430d908520f2420c840907104ba409208cc2ab008501ae035809783b2010a035c627008604ac062404797ca)) (q (ReplayFast.packedGroup 6 0x30f422f916d083e048482f809b037502ae3df80aa81bf00bc08b40ab81560c2406f411789121014868844281bf30f422f916d083e14b4116883d21761df40fa8aca815702ac8b6841f02421444118904d1cd603dc0fa80e115363baa055c1210c3641940cd8012810700d40558497020200d4055861b0242415494f9095060e03dc325802b010641c405880de810745b420f861f0256020c7388ef303ea0382055c101023e1efc8b68c3d099214441fd843b0aca021c325824d022e0bcc20382750155047e0808035253e05e436d81210d36186c8258ee9210603dc00f8079064e047a0bcc12102024a7c01a8013065e4a7c0098121187a117c8b6841f119615cc03e84490c3620f404b90c90361040602482af0242040401a8c3d0d36117c1c181a5119a03dc0bc861b205e409476782e7207505e646681490c3605e481f41a58d3630f422f863f032a233407b81a50c3640fc8179025207a3b3c0dec0790a3618220d2c0130a6904061578121006a0694080832f092e01fc04d861b20f2426c0178328820318fc8b68c3d032a107c22f832f0202186c3a3909c82030404848822d20fd06ee116907a8363419c69c8163209506960908035187a117c34d81bb034a06c40c341a58c3641a40d28f048377074c27141ad803e06b20d8c8450f0e20f485d802b04d230640d881d483731df481841ad81ee0d6403b81ac834b03dc1ba419f84e23b420cec07f005e0e5c244882d21b61bf2077c5730abe436c886821c809314448a9916d25b230f417d80ef0cb60122006c0f700ea005c0b9800d015d065e03e82828323005c0b941878ae643920bcd02f1ca23b3c81d80170a2d058e01c861f079e29d410c41599d063c148549267028d023e033915325b2023c154821a8247072c96f87ce809b00ac7268add0a762db4242804d1d950466134802b01b6450c3c381d517fe3062083c1c9038e08fc0f787988203016419240ff80862252070c01701c103ee329863881f3010c33b40f186560f1a061c0410931004e0d58012813706ac163408f85f64782034c0fb008501960218f7c80c31574265404f8016048a024c5630695011e07b8566806b291401a804700920e2c7d383d7019a030a024ca45006a012436a8fb08093291401a80471f4e10f409080c2806b011c0218049009e01847bc80350c763e02030c0430092011c7bc804f1f0a00d47c083d71ef601f430f8f0901ea04ac71182a5004a031a027c2cd008e010c0248f79009e01847bd851121e20192030c0430092013c0308f85008e15cc03e8f79187a20cc22f8e23089200944228785002e054c750406181ee01a47bb404f8092010c0238f79009e11147bd404f9f0a3dd403d85731eea048461e85111eee117c07b83590892182442090ef115e1c648da871b0da649aa024c047008600ac024804f011e11ac7d2807d01363e2424c8f0f01e23e5c07a806108ea0ad41df40618f0a215403040f18d4613ea04dc46b1f4a12643238f0f01ea03a423a819501360e847d68f9708020c1c10140e984d201f40159283066a484c42282d6813712641a3873d0c8e1a8c28685070b460dc457b408f9e1e12647d7808f01363e941098f9701ea192c01581951f5a1e4c35d8ea7224611bc24a409b8932192c78780f5005601f404d8f9701d20efc0ca8fad060e2f2a074c57301ea09ca073ca7323f1026e3638498811f3ebc24c8f89011e3e9432482131f2e1d1c0ca8fac811f3e241348f0f01ea15cc0478f9706b21d1c32a8fad0ff21fdc350826e811f3e2478780f50d4e023c1df848107f213c436191f8811f1a9c7c480f509ad013e0238049059a013a030c0f7068e13c426f856b06e6369a027c04f1f5601840738faf04e215cc2478ae1107a42ec43e844d1f5101867d7827101f2345468c8f890a923e5c1ac874722963eb43fc87f70d42436c88690ef00c229ec7d282d30a1630f48b6851108ca216408b404f9f5e03e40278f97011e026c073cfa5016f022c284409b81ee15cc03e864b005630f40ca845f1f5a112418390db01bd023e7d78d151a323e2413483590e8e452c7d687f921b64434030819f1f49018607b857324ee43948fc8bbf091a121c2cc854123cd013e353854909f63e22024c02b009e0184235808f006a3c5c7da80f500fa01247c88fc3132a05247cf84ff1c621e0c0fc87e903ae12fc7e44049806a3c5c07a809b029213fc71880490679026e23580351f6a3c5c07a86a3075603c4085408f859a0182032c49305390186184804f148a010c03080b7013600d41b0808f1f6a3e7c8a68064813730f441980e701fe026c236869b06b5026e04d80e881ff11b47c5409ba4aa026c19e40e99f2a38d40ff8fc681cf03dc2228f98816f048401a8f171f6a3e4407a80350d4e02dc27f831107fd02de03d802b0869018602780e901fe039c0a98149016e0f7c29882690e8e49dc933806081cf10f407480e681ff10f402780e90292010c1428a4501ee023c7d18e2725be3e7c61e916d0ae6040424784c9042e2c742528b1a81d303a4090803501e313fc2cf83fe81d303a4353810b024200d41d58f9081d303d409084f6809f0c2402740c78f0a0316422885508a5013e30f81a9009e0f5c7c58fb9019a3e640a480f724aa054c1ad404f818a0f5c0278a45019a0524047815307da031a073c149009e) (q (ReplayFast.packedGroup 6 0x3cc1b184bf1caa0c1c0b941599c9e017c708801d01e6392c0598e550e6a394c00681671c99045e52280990016017c0f281171c06166c0ac8dff0006173425f8e0882b302cc70487351c0e06742358e00822f017c2cd801d1c32017c00e81591c2a01dc02f811682b3007402f80b30b5a1cd42ef819d08d6385a04cc00b00be05647088dfb003a062c04c807306c61fec726409980b2392c017805f1c2203cc6e28783105e21143f485a71caa02642c58b5b1c99062e00581591bf6062c0cb8363088a39320cbc00b02b237ec0c58e4f00be384400e80f31cae00ac22280c71c99062e02f8e11003a01d47278e4b00be38440798e5701ca057472641598016017c0c5805902b203cc70a82af0232385a0acc19700be07e400e815883f301dc02c805f03f239b4710802f22d61e0c85d85a71d1206d41cb8e8683f301dc198855e8317002c02f818b03cb07340798e188317166c0c5801d032f0894705418b80be05661128e208247006400b8e96801b01e400641178b9a12fc2d6410780be050c08c80ea817f411c384905881573b2476680b31da50036244800d03f5028e02f81191e7d026e08c8f60809b1d1c7af400d88be0e72005c05f001a01640268b75013606ec00581f1075211140a1400b80be0164005802701ee03cc0ed8f65088a02ac7ac409b8136028c76380750146009c006804d16ea026c02f85e50f061fa409140a3817e026e006804d0136028c03980cf0022487420980148147009c02f80830f061fa40568b75097e045a04dc20316ea016402f84bf0b36006400b818a809b00340268039002a022402f80590376026c134800b004e050c08382f1014603a40f880ab1dc619c476d40e98be2058a051c05f04d2028c01385f102c63b84055906a814700e4274815100721fbc56e853b05fe12142d281850a99026e02f8059004e03dc0798f6906b228a47b1404d801a013404d8ec700ea016480b805f0bca009c3c2878310aa21143f480a307ae048a051d01f08a6405204dc00d017e0136074804d013601cc3fd409b809a017c04180270f0602b43f486e907ae17c4321846d0f7a11542078a2b0c1601840518116809b033c02f8083004e013402c8ed51d9a031c765404d80be020c01380ad00b2013482290332072065c1589040809b017c0138083015a1e0c3f48059039606040f2804d208618f41388158809b031c026809a83cb40dc816885d03bb123c0a3419780b2060408980c7207103a60ee81fe819701fc92040838032005c747400d804e017c00685e502ea020c39e857901d23b1c809901701961c2480e8735097a015c80d845f03f64052074c3470a0e14342bc819703ca3b6c03d80e902ba3b620f2c3470a0e143427885790e7a009c03b87150f0a0e5c42a81e50e12137c2b5810f03e641ac3a884bd08ee280a0f9c7550b4507961d2905c832f0d1c278873d004e017c76b90491e7e01dc682878310aa0e5c26f904d0ad6168c3aa810e82eb017c52281bb01d60464157814281d703ac824408380be00342f280830b363b1a041ca4500be00342f280270106407c809901701961c2480e818120360a5c80a864303f1032e03980790ff64052041c05f001a020a05fc05f010717942cd400d80be003404180f701e606e42bc84db08d604647ac40838196065c2bc873d00be020c7648e8f1d9a00645f980b310aa3b3c0f991391da2015c2448eca810719040aa8347004e072c00b80bf015a215404184bd02ea18a2041c3470a0e14342bc84f10e7a19040ca85a3010640e2065c07b0af21cf4320802700be032c0f280191d263a5c05985ad032a015c74d819d1d29079602f81ab0f0a1e0c0568855072e07cc25e8e9b19b2337423b840106a207920f9c3470a0e14342bc84f10e7a19040ca85a31dfe020e3aa81f30105062e2ef85ab03163a5a065c3470a0e1cf401381cb002e02fc0568855108a082c2368a2b00ae032c21d420b868e141c28685790c820554278873d033e18a42d185f50eaa10ec08783f50ad6117c04190e5211d067e1a38641032a12f40bac4770f9a280a006c05f001a05d452281da82eb07fc0cb805f1d1e00640138783015a1fa476986a102ea3b3c0cf82ac840701cc3fd80ce83ff017c2cd8019044a3a7a0f2c335144242fc131826705aa0b64122400d83ca00340cbc073032d00365228017004e017c0f281b90f061fa4056800d074a40a435081750c7a409a006c027204a003481a41f988da28ac3de843b09860cca0f2c05f03ba03dc0798a4509b63d8c7b481f906b21ae20efc35903b3076451041dd802e166a0dcca450371065e3fd819683b703dc6b541d996ce42fa0e9c7471ea9073607b80f51c2506ee0dc8f2f01ea405a0dcc0f701e63cd20d8c0d902f5069601780271cc906463c180ad0fd2044c0dc417985ea095c0e4411f8ad6026208bd03d1caa18f482040bf804e02fa080c2590389033e03d8196810703dc26f405f80be01740418034816f107c07040ab81b209a41cb848f13b5026e0cb8e4d03223b2a041c05f0396020a028c02f00a1020e351851100ce033a02fc6f500be092c080405f820202dc04d8083006a04043df8309095645b420f861b005641c4738805f03ea101489b877c8137020c0808035015630f422f916d083e045c04d802b0c3641e403e852e8137048404d832e822f) (ReplayFast.packedGroup 6 0x1e8408641198b62040c30d900b1fde06ac06a80f90a664c02081c1030356010c2c04103823206ac02181030026185a081c1ab0086186c804861b0356010c7f781190356010c081814f1ff21bd461e82cd0d36400422f900f037a3b020a7c61b023206ac0218ff70206122403e8141805a0a9a081c1190356010c0818f2900423fe452290010a362082081c61b023206ac0218ff70356010c081807d005a0f9c792802103f904fe1a38ff2825706ac010880c8233022c06881ab0086041e328808b0f962bb423684a710f6149432e8629029d0346374813e819b00947214027804e032c0a980cb0292033402f80ff01960164068818307120732068c0ff00be049c1a040cd81fe032c02c832e804f032c0a9802701fe032c066805f0c3604ac3e1860f0c3e117c068801f034e0d0442980f5108a3dac2968f5a81a314a406840cd8002017c1f6861b019a07d4275805f01a3034474c40cd8c36000402f83ed01a2386a013c0ff0196009c2cf80cb01fe009c06680ff0c36032c0158119101e016413481f500ba059c0ea87e510fe1fa486d909f2116475424786c915c1009e30d80cd004e041c121861b00ba01643e180bd2136427c236909d0702422a013c0cd0c36016400084c1004e059c0a08106804f01640138e7882cf016484d411f8056475208cc0591cf1041e02c8efa81ff000401a40e7804e031a06dc1cd1cb9032e00080350156186c02f80cb148a000a065c06b0b06000401a80ab101e186c02f80cb1d320e240d38e1a8197000407a8efb034e0e2407f84ea80d701ac52280ca81a303d41a040cb800200d4065805f000200d42aa802b000200d4010834101ea02040b68e6703ea1e648ea823f06a212041fc91cd0d7e4c92065c2690056017c0658f4d1dca034483740cb80be155430d86a700be0d7c26b80f520f101ae522807b000200d403580ab0c36017c02e80cb01ea3d8435385448197017484f406b800200d4353806a815714a41a0406b8a52186c02f83ab03a202ac065806b1eb5032e02f85451eb102ae07a85452115016e03f80aa8017000421e81cb03450006000805b0015026e07b8f668017000423f800a800b4adc002400b800201c404d4001867201c4005824b023e092c02f800100e23cbc52280da814b15cc083400180022db4000807100170524184800a80030ce400040998c821cf488b825b014a197c107869e809b01fc581400d81ce061a002c25924b60262000c24b001a01c40028001208d0016038802f0002405476c80cb003a013407a870924c6001482c404d948a414a006c24b00e2000408c800d00e2404c26a80da801b046407a84d5005e059c00e8079001a1c240b980710002406c26a804c82e701c4000818101b640720b3c071000213540268ec68233092c03880010231047e0388000823301c408c8a452091046608c801d00e205d408f412386d6100208fc02f00f21e14038811f009a405a08fc845105e1a9418e411980e2291476d41138692070a083c07d1a1d036e038804c80b71eac02d40ad815a036c17280988107020c0838e1080c702b435881cf0c820b9404c83670eae14f4451872f076a473c1d085890942018c2de868a820f006411140db862e4862059c1230166386205dccd714860fda02dcc4f222e096c321805b252d02ce091801d1c0502b61708bfa815701dc77240a38032381204cc3ef04b21c42026c001009a026421e80a31db63b5c26c87fb08da28ac1fc85fd083e13c476f80bb032a3b82051c05f003a3cfc7a187fb08da28ac32183f90bfa107c2788f47017606547a440998002013404c8ed702323b6204cc05f003a028c7a0404d8016069c00081070b3500160c090568007103482e4001801605241578a4500be0004001804d000a02b400e8ecb01563b3c39a80991da102b602f8f351e663cdc0598f3b0e6a3ce404cc48908f1001602f80010006013400280991d963b3406a8ed48133017c0008003009a001400e8f351e66035479e404d9e6200747644003855e000402f81b9019e000400180cf00023714422882f005e02b40268b5b02250136017804d205e064481886350d9d01366e280da80074084812802b021602b43f4888520520604813877d091e09c416240018016052400581a70016013404c8001000a000c2e6805f023e059c00e81191ebd059e08c8ef6823f1cd400283a1023e00740b3805f02323d7208fc70d023e059e955815986a2100208fc11904a10006002800100be059c39a815909de4adc08f416780be059c00e8f4d07523d4a0b3cee507523baa0acceed003a3d5208fc3a104a6045e1b284008133002c0268117023e166c07b83c500be046404c411f80be166c1e284da822f03cc2cd404d809a026e0d3800a809b013402f811f022e056400e809a82b3046477c411f80be045c7ab801d1ddd045e0028224809b002c2cd81a701e6002c02f804d023e045c0ac411f81e6017c08c8f611eba0d64018825e822f03cc7ab8f531e9a136c1ac811f0e01013608b80f300be056408c804d1ec105660e98f56822f03cc07b800b00be045c08c81b50131045e0da84da813300c40cc8f588017002c04c8e4900be179408b8a451cb9045e02f81cd0b3502660058099022e29146fd805f1c220074079815902ce39340c68e55060e01d40b941679bf6056402f8e11003a)))) (q (q (ReplayFast.packedGroup 6 0x4ba054c043012f208c103815b085a10bc054803b0c4e025c87989b904b20cb423e87d901ba182a04bc097008504be11c80ce81334634097406980861a8c39e8099000a00cc104924300d20f542df80b1077904561f8847702f9035e00581a8812f056c2178823040e10b401b80d7012e062418f860b0a6e04da080c699022a040209ec13d02a104be13f817501ae2f6a089c12f026e433c1a2811282eb00dc5e7827f07de0c3c0ba418b801e0f0c09741758c4209fc3d781ea814f0ba40534159897a11dc20041458016064a09ec3450692071a050cb17001e0bbc0a280a0827700f400c85dc824703cc07b8f64822b081412c87af0e822cd206bc7af04b22f62065cb37008502c6239806e80cb2fb412c81c503920bdc3d740518002017401a400b8c3a019400381590016014409180cb0c3602c427e805d01ea035485440cb80ca001c0ac800b0246008407a802f01121b7c30e80d700ca001c0ac800b00a2048c058861b00ea3c0a058c2db01ea36c4058880880a3001c07f8065001603d40038159005e187c30e805d00a2186c08a80cb205e40f481f851b0ae60a3c120835c822b186c028800700ba01940ac861d0c1e13ec82a90690e96419a028c61b000e035c013860f00a23b3c27d8edc80a301940ac800b01ea008408d400b800e187c08a80cb000e0144307861f022a002c02f861b1e6e13ec7a2411580a2035c003846b02b2017c032861d024604540c58281150605d208ac1150c363db208ac0f702ea07dc7b7813b1d3101460ac800700be0004032861f0c3a014408a803500ba04f420d805d01ee00bc03f818d070e3dca0c6c61b0ae60d642518f6c827b3cf479d8f37027a3cca08ac05f022a032c1c941158002032c7854051800e056402f80650c3a183c0288115031a06440cbc61b0005064630784fa831b00040c6411580ca05640c5861d000e014402f80010c1e04540c6c4fb1e19045630e805100be183c3068115031a106c28d805f177e01e442690c90c3634e43ea8e98831b0174150411580ba017c08a84fb1e95045602f81150ae608ec7a041158a3600bc02f84e1241a213400d90c91a72107c1fa845f0c12385c22881151e81062e30e800700be00040c5405180be0004028818b9eda186c78c405181ee00bc000860d02ea014413d807310161e140d9803482eb0c1c28d80f7005e183c0eb92370fd21f9c169910d1136137436b84f10dee1b120acc00700be000430f81590aaa3c3a0acc00700ca187c30e81590246148c30f802101ea05d416d861b1b6241c4085880882eb187c0ba860f0c3613ec8254175804e11720acc007000200d4003861f01ae019430e846b01ea186c84190851dd204ec14490248277090c2e18026824703fc003411b80ea0572003c00700c70d1c286873d0a0e168c0f987c4800f018c30f8621000e02b67f7861b1ef1001e03180650c3a188405680d7006a046c091812b027603d40ae8073000e0e8a09dc61b1e4d048e36a80ac8237035c761801f00ea057407a86d51e5502b6031861d0c4212bc03280ad0c42046c3a5900a8237018c08bc61b006902b603186210cc5018e03182af0c420194056861d1ff60ce475d851b011e1b6479140ad8c3e188403182af1fd5018e032861f0c42018c07b80ad0742046c1258fd101de3fcc091820f0422045a091c07f038e0714169823f02b232ea077c07f01ee03ba08dc6210c3a019403180ad023603dc1d080d50246404208dc0650236018a091c1230009046e07b821e815b02b4032806301ee187431083390276046c8048e410e163afa09dc0730472194a08dc621015a019403180f70c3a046c722851b10420ce46fc801d011e383a08dc3390846046c00c808f0bb9046e07b85f8815b188430f80ad04963f42056c06500c6188430f807f1c7603dc19c8eb9002e17c40568ff3004a077a056c6210c3e183c306870d027e1cf428385a303e6162439640638c42187430f806500c602b408d8b6f1fb9046e03186210c3a0194306811b00e23f8a08dc08f00e23f9c71c8f1f19ee146c00c80fd00fe01e47e7811b1d6d02b60388fdd1fc63f9c7f48e390a36120c415808f221633dc5df40638c3e1884031806b80e23f72031c6210c3a019403180711fce1d2c7f440638c42023c032806b0c42018c67b821e80c710f4031406b8c4218740568fe680cb1884035813b02ea008400e806503070ce475e417580d61884792818301f104ee310806b027601940ba824b1fa905d6035813b00ca188404781748307188404741758c4201ac0c181751fc23c94079813b00ca187c7f6802d03be4014307860d0be207641a883470e7a0dba0c1c07700fe3af406b8ff482eb01ac09d807100c904ee310866900d7017c03580d701fe04ec30d81750c1a183c82e8027047640d20bac61d00d6035c0ba84c700be186c7b18efb05b603cc03a88fc80d7000430e806b213a186c7df406b80be000430f806b0316060c01a418b80be03fc30d90791ec6422c01782db01e601f447e406b81fe187c0c3818b00d60e0a0c5c60d04f2061e0008678830700841ca4175805e187c36d417380023ea402e9084801b436c886800c82db01ec6dd416780f601f47e9414f88b6314422c4103820606ac02141038206066c08c4093849e120455a809309a217da08cc1190c2e022c08187cb08da) (q (ReplayFast.packedGroup 6 0x2ac06b8e668157000401a846b03ea291401380ab023e13ac26d835901d1045e060800104d5042e060810b000209ac5228001004e045c83c8fa902e603dc08141178002045a085ca450182069c8379021000a010c019801500e6042c82380f702fa0d6409290768217069c00280710085015e2368b4100ad0306061861b148a030c020805f018201140108091055603ac0aa908102e641c401582b081830aac061833f0c960654061817f0c36030c16d81550082420c47f8db11cd22024060810b20e105fe02080c300be15520aaca450082072c36d8154821703d4010810a82f7008c02c40f18002017c078417980823f5a0b4c0ef00b1026e52280f30135053e28c81ef175a09840a391d701c104f602181251cd904e60778eee82330e343e9403b82f200ec41185e70f5e1fc40c88537063e04da084c17b24361472083c0271fc9040e294819881ff156c09e40a381fe028c74c40ff803a005c70d40e98d363bba071c64b0089037e8bb8044818703fc020409180820004045809101a2030a048c08b01a2010404881cb020d024602081cb0796024404580e306a6037c14940e381c601040e583cb01161944235804506a203a42fa8dad08ce195c2b58bc3090a131432e86610e6e091c0b4836907de1c1c060852509e21afc08182db065e03d469e88ca8207072c00082170056008430d83130dde0d3c2898139000604243dc87b72192212c20484e120f1000e079800281d3022c328846d029d038e02081cb0796024404586511b420db452c80df848e4b54071404581be0114020800101d2072c04880c11ed6386c20885531d31037e0748f5102fe011602280e91eb5011652280e91ec603a402282ab1e890116020800109ee03a402281030026037c1468f5481bf010400084f701d2037c081857305f9040e020805d1edd011602280df81d23daa022c04101d2040c0cd8119148a037c07b80450005037e0178573091206a420f840501be20ac22f81e0835315cc0d48841221630dc26f41a98912310a0cdc0e903363d4208cca4501d23d8a081c041000213dc02e8f6f01d30104000861b09ed018e5718b5901c101060318041010e00dc589406380860106074803d04960aac0de81a907f6018c02081190205018e0da8063038201620dac0e9007a0aac0de811981ee06d2074c1c3049606f40d483fb0512001424580e901ee04640e981d11c8a12a40e641d3837a03a407b81a907f6092c94f811883a3122c03e803500360a6c0e6c06300b103a60d482ab037a38e40e6864b01d2146c0ca8fe6839b06a41448005091601f4125803503860aac0de8103054e33da074c24b006a006c0d48289000a0aac0de8a450c96073401180590e96065407441cd83520a244108004838700b40d441c1837a06a414480d5000906f6522824b01f106e600e808f1e4904fe09f8df8829b3adc34d814c836b1efc71c41b38036008470781211c7106a6184824b0159046608c8040827f1a6c70740e9a00603dc7f340a19d7a1a6c7924059855e001409f8f8501d2028402c8ff281430abc050800482330adc08c415980c605620d1c0630979067e09181f081d7136c075419d856e07920ccd255004d06461e9819c82eb05d402141418002001204fc017013d0186321806081d302847f980a780e20522050c0a71e5a291480280f500fa00b40fe80a71e5a008400e80a11f09029e03e848b0281028619c8ec480b3391c02c8447200a021c04080891fb63b1400280a1015e03a480740a181ee03d47f48f2d0142029a0bec20921a505567d380011fd9050e0e081eb03c607a2096c35900fe050a069c02101a5043e005862882033ca4796825d1e55035e0ad802681930ce40564007800e04b2028c28703cd008e0cf810f02020324021846b00a200140aa801301ae018c5228fed01ee04647e88023059a3c820aac10f0202032402180510b01043e064803481af067c52280c9008619041fd80d70c520552064ca45059a049432080c9021e1a8c1a3873d01ae055450185890e5a1d44314413b8bba04ec0c84143944233dc0be410f88ee035c25e40c983322dd425e8b750cfa0ce41a38a0301921624007810f07661052092cbe5024902fe82981430bca02fa0cec3d1076e17b20a2c07f25450496032836b02b104063588125028a188418a8101008505161e68144833310b42bd414596d6486432083710d6204940a2873d06761b94397419381ee077a0c8c01d1bf105360218f1e827f186c8054115800a3f5c30d8f75011e3c7400e80710be23f3c0a48e370072058c7ec80c90a2e3f6a064c6a3068e190408a84bc804701fc16d802101e6032415980d31d72008c0a640c980fe0084079835106b23fcc09f8da709e215ac68784df109e431c894857f24ea08fc0648226812b123c136809481db0abc00240af84da0772018c5731181001630b8f7b148a3fd40028e3d00623aec00b81ab0321001630b8f7b00ce3c8c00280319fee186c19c8f7a800b29147fa8ebb003a3fdc07a8075011a186c7bd8193074200141ea80ed00e200141d085f11fbe05247f5802d057602bc7fd851300620c84167860b031e32c20c9cf7b1c7a06460388fdf0496059c7e98f7b01ee00943c184d50abe07647fe835101ae05620c6ccf71fc205f60798f24808301047bc415b81ee02aa097c33900e6) (ReplayFast.packedGroup 6 0x45340318e36803f000408a8eb4803717c40b1800106723ad402b8114802b003c7c7800102f200dc00a83d307c60f6c103830f02ea014200ac00f1f1e006c00a80712031006e0078f8f000205e40168025001a1784728401581ee003c7c7800102f2006c00f903d002a189c00690df043e11b48174015801e3e3c000817904fe40ec18f8037002a032c63389b903223944130818b026e05442898055001a00ec0a78ece80ab124410f814717c640bc7678111207d007e0078f8f000205e413f903b07a200dc00a80730c4a0a7c09880cb13724064289853b0a72394407b800d023200941518bf908ca40ba00dc00f1f1e00040328178801f018400d801f001a0524040861b0356010c003805b01e2033c035800f00561dec894877f221601541e4902f1d9e35f4728829b23f2100c070848d053102060d58043000e01740b7401f80c2016c0d58043000e03c430d801e80c306ac021800700c20034035800f00b603c430d811b1d9d01860d58043000e01ac007805b01e2190c23680d114561154039806109e200ac0d08456803706ac021800700d6003c02d80f100ba020430d8ecf207e40ec00d800d005e00c408d902e806301e414b401b806206ac30d806b0086001c02d80f10c4602f400d810d205d00c60d5861b00b63b3c035800f0086001c07880311ca20f2400d902f016e28aa018c61b207a020481d81ab0086001c02e903f00d600c4006851b0dd900c60d58043000e017430d903f00d6003c02d87c318ca453422f84f1205e033c0184081948a002c08e406b948a0e0a02dca450c3606ac021800700ba203c54d84f1025240bc81a903f0056003c052401f948a06ac021800700ba40bc81a903f001e039200dc1ab0086001c007805d207e39441ae80e6801f06ac021800700be03d41c94007800e003a004c08901a205740064007803e001c004805b000a052403f801b01ee004c0118081030201641ac81050e0216bc721405b800e1114004401f948a19a200dc0070b01003e30d8178800f291400d800d001e01ac04a80f50042010400f805b01f61a9c0028007011a0a5c0bd408d8082007c02d80fb012a008403580f500360034046800f0f0a2154417813320190236035809501ea016c30d801b001a3afc0bc860506a200b4164405b8c36023403580f50042007c002801b001a2ad420f85f8803f203c035809501ea186c75f801b00d6007c08d800c803f0adc407805a8037007c33f880f00d6007c0908099000a020400d409981ea054c746401b813a01f400f806b0132006c3bf910b0cfe340454d409d804a0266090801f008219fc55a8099086238da04cca450d4e001c03f806b056e2ad42408a9b0862068c27881b300b202646088201091e033204cc0f50172040200fc01f012b186c046c1211e4d007e035861b02f203d400f83d70c364534803822f1c81007e03586a7039e186c803817b000a03d400f808d09e231949398e40811b010404680fb000a123c6084081800a15cc0bd406b948a06ac07c405b803e04ac0908eb6801f00b4006400981da00340048a451fc200b40078a45011a3f8403f869b0142008407982db01a604b4026c35102b20162007ca451d7a008c119805880130034016858103560024026807f001a016c007807f013a04aa02dc1ab0012013402d800c801f1e0c007810480b7016c072817a80b7006c010808102ae04fa026c0f701ea0532004c07f001a0134004809d19ed01362c0804d02f615cc0b087f921b644341489274809b1604164800f86b205ea006c00d001e010c056400d812a2914035805b00ba0264013800d021602ac83b81a5035a41ba006ca4500d6016c04c8243004e017402f84db001a41fc7a782db009900365228099004e017c26d861b02e60034013409981821172035c0c100d6117404a406b948a01ac04a805f004e136c0818098801b0d6403f800d02090266522806b012a017402f802709b63d5c0108340812b003c01a406b801e010c064405b801e0d0c753400f948a03a40078ee700e23b5c1578ee501ae008c09c400f8002003c02d806a801f291402d80e901ae02540389049001e2cdc62c8625209a413c011825d20a1025602d82af00e2411a02dc2b70132016c085800e80b7025404c80f7056e035c15780e900b6003c019820918b2490c59b817702fa183411f825306b231dc01190891be6117c1fc86bf0cb902661578001000a008c08f4095948a0abc8378a4500023fb415b80d7001e01240328bed248605dc07583d505a608fc058804d02b241fa007c125001e291415790472092005c06b80e900b6008c8288573004a036404a904d013e0264075409f96ba0312007c125002e035c15780e900b6027c007802320ee00940c9409f948a035c15780e900b6008c83f8359004a076402484da801f2914092801701ae0abc074805b01ee03bc04f845f07f213c4011832d047e018c057802503de42240ec8d0f038e002c1a8843f0286003c2ac409f824a035c07b8017055e03a402d8117004a2d740ec884506a2088404f8448824b291406b82af1cca396473380ef0279047e52280d7000205a47f6411781ee2b8a074c7210002032206bc339148a00040608fd1006e0abc810814500e2404c8118065004609fc18f81892056409c09b8573091e144c43040ab8216045c5228001006a))) (q (ReplayFast.packedGroup 6 0x3bc0bd400b800600d4008800b00260004001801581aa05ea008c005148a000c000900300e23f8400983fb00f600b408780150282004402c81df06b206e40b88ebd0a56400200ac005148a00b403d8001000607f40dc818280270004001804900e2003e522818c80170abc0a04003801629140548043000607140e482f70f5e007c0bb8bed005e00ac01b8113026a063c05d400b8086000c0e281c905ee1ebc0bb801f0c4a0052001c043002e291411f801f008601c4020800b0006004c00d800f033d004e390801f00862fb40158013006608245f4924300de346c0f38a25007e052c2f883a10776182c65885c702d5004e0028a45005a008403b80030082002c390823f003e004c01d8e7b0bbe1c22010ca450e42010c02086250006002c11f801f0026381c77e8f072486087c02b8ef480270014016804302da12ec28e87f310fa1b9c31680a3001f00cc10480128007291400280410c4a002c390823f003e010c038803d0052003c010800300f629141fd801f008601c43bd8785225220bc39180bf0062122482f870920d5000e52280050006067c211851c804329140028041001608fc00f8045004206c40914021800a011403b80430052003c0ef823f008200843848a45000a00a403b8785105e1dec8948625001605b45718b5b2156117c923909880430014522800f047e00a402280770f0a20bc3bd91290086077c020800b004211ec242816d16b6428490e908c808b0014522823f0052003c020800b0e42007c0ed804502da3bf2022ca45000a003c01480410c4a002c390823f00f605b43848f06801f291401e80410c4a002c390823f003e02cc2ef800f0b59010602180cb003e2fb4015803703d607b401780b504b100ee522800b0c4a3a12018c005080a107c1fa845f0f3a41542118e5a805f43cc65583f68057010c18f806480432914002816d2135007e0248042803729140ce80da80072914001804a802b0f444dc80ff0261004e0848004801f00140d786ea8013291407a80f31fc1001601d80050c360024020805f0d42037c0108013003603d494f8091001e0034017805d002a41a482a9065012600c476e401b948a005482e4013800a0024009800f0076006c00f929f0f7e186c02080f707ca01f4780830b1c09007e002804100be002494f80910076186c043815707ca3bca00dc00d010e186c020805f253e011416d802101ee00bc02e807501a60d4402387bf0082017c94f80911d060a347384013802600ec002804100be002494f8045004203cc007800d0d96024c5228041005e017430d909b1ba2373c77d909f091201e460d8bb9177607ec2da856f0a8611844384013800a010402f8009253e024400d803a801f001400a800902924a7c020805f001e460456e803901ba31e437c4009800a010402f80150012007c0028041000209da004c005008200ec02e8013001a007c04d802b00a20e6c3df8009010e013c0728f728013026c020800d005e0e6c30d8f6d05b6002477b8e75010e014a004cf0300ea0022029c07501a60d440234051800a0ad41f2404f80420b6c020805d005e01f40698351008e03947444047808200bc3c187df03ea2a5411b81be802700140208001006a0014007801f002613f2015ca45003e00540028041000241847df802b001e004c847402b948a3d9c02080011f7e0084079800d148a00047df805d214637646ed8085055e423a00fc01f0056291400a8005030e0102015c01f007600ac522839480570014020803b060e007c07982db11fe0af4877802b0f7e0012015ca4501e601040158bcb082e380a00fc0050082000400f8047036e00d2023c015000a010400085e300760ad4093401f803e00ec0238005001e003400a861b1e8a0014020802f01161b32023c01f0076005402384e3000a0104015805d0c36013c03e80c6809f00548344047948a00540cb403b8186001200fc0050082000401a800501ee01041838015003e0e1c039803b0292003413d880b008e01b4071403b800a010407b838700a20c1c01d81f511fe014c009800d0a36013a029c07507ca3a5201dc00500a200ec28f40518082003c140800c8077010407b807d070d007e19380048037291424b401585560012007c3d701210016522800f000a3e340388a45000a003c7c680011faa005400bc097001900565228005001e3e3419c815f148a00140078f8d00023f5419c80150e4640b200aca45000a00547278029001e3e340008fd51d9a012400b81bb0eee432481a842300ca08541e88175206d00565228005001e3e340008fd5166e002c81b876300e61784006817724860824019807100ce019419c82531e6a06ec766801d063e48c40f3816502960eec2898770800b291400a801b001a007c000803b005a0abc002816709160a9c0388f1d03760ce40fe801d1d6900ee00f80710036003400f80510076014c1578f33206600b428d805480a7291401d81bb003e014400d800d0c4a032c19c8083021a033c726802d01fa1ddc21185130f2e014a02ac339025e1b0476540518076007c00d800d148a01c40dd802d00fa07f406a821f0672020c59b8c590c4a01a4822403b8092007e00780348037003c01a80970072023c2f8801b0c4602f48c08add021a037437c401b948a000419c8eb500e2023c0dd801b038e07240f7823f003e) (q (ReplayFast.packedGroup 3 0x2f431180110012000c157814100fe000404786a10276031c95e8058801b002401a8003055e050400680010029004619c8034801300d4001808f000a291401a800100060ce475e8f25003a004400682af028200b424586b700e20022008ca45006a00040058003017a38fc19c8ebd00722b7429d80b909d2121400885a5001e06142c94011809200d2005c035055e0014005800d0002000c0a0807b00e2004c0088fe7002e01642f8816304ba041a00bc005000601c45ba83a9020d004600680050002000c0088013948a000c000808f014e38fc7928019004a00145228003000201c47f0808f001e077c02681d88023) (ReplayFast.packedGroup 2 0x2001c0028a4500060024294834101e6186c02f8f628013000c000800702b60012003c003004e0012001c003000e000601a8071001200d40018001011e003a004c005002200340058035017a002400182af02820004011805900e203bc71c4011800a0094006800b006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37564 : (runProg 6 (evenMask 217) (s37564,get4 s37564 0) p37564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 54] [15] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 51] [63] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6631 := (m.poolC false [40, 51] [63] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6665 := (m.poolC false [51, 58] [15] 0 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [63] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h7 h50 h66 h75 h77 h98 h116 h118 h122
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u118 Z2734 118)
  have u58 := (R u122 Z2946 122)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s37564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z7614,(R u1 Z3 1)⟩,⟨Z1014,Z4734,Z1014,Z1014⟩,⟨(R (R Z1786 u33 33) u51 51),Z5741,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2481 112),Z6723,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u77 (R u65 Z225 65) 77),Z3822,(R Z7783 u116 116),(R u77 (R u65 Z225 65) 77)⟩,⟨(R Z1195 u71 71),Z4912,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨(R u118 (R u98 Z1969 98) 118),Z5871,(R u118 (R u98 Z1969 98) 118),(R u118 (R u98 Z1969 98) 118)⟩,⟨Z2832,(R Z6872 u116 116),Z2832,Z2832⟩⟩,⟨⟨Z478,Z4070,Z478,Z478⟩,⟨Z1362,Z5230,Z1362,Z1362⟩,⟨(R u122 (R u98 Z2170 98) 122),Z6220,(R u122 (R u98 Z2170 98) 122),(R u122 (R u98 Z2170 98) 122)⟩,⟨Z3077,(R Z7023 u116 116),Z3077,Z3077⟩⟩,⟨⟨Z714,Z4366,Z714,Z714⟩,⟨(R u32 Z1533 32),Z5530,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2333,Z6477,Z2333,Z2333⟩,⟨Z3325,Z7497,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,Z7652,(R u1 Z43 1)⟩,⟨Z1044,Z4769,Z1044,Z1044⟩,⟨Z1824,Z5776,Z1824,Z1824⟩,⟨(R u113 Z2614 113),Z6763,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z270,Z3860,Z7829,Z270⟩,⟨(R u96 Z1229 96),Z4951,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2025 u71 71),Z5998,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R u122 (R u113 Z2921 113) 122),Z6946,(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨(R u75 Z546 75),Z4134,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u75 Z1405 75),Z5337,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2217,Z6373,Z2217,Z2217⟩,⟨Z3138,Z7218,Z3138,Z3138⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4454,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1576 32),Z5565,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2364 48),(R Z6512 u116 116),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3375,Z7520,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z153,Z3666,Z7683,Z153⟩,⟨Z1100,Z4803,Z1100,Z1100⟩,⟨Z1886,Z5816,Z1886,Z1886⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6812 u116 116),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z299 u66 66),Z3879,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1280 u17 17) u57 57),Z5063,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨(R u112 Z2058 112),Z6050,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u122 (R Z2993 u114 114) 122),Z6967,(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z591,Z4214,Z591,Z591⟩,⟨(R u96 Z1446 96),Z5377,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),Z6416,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u118 Z3193 118),Z7240,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z920,Z4550,Z920,Z920⟩,⟨(R u32 Z1628 32),Z5658,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2409 48),Z6604,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3420,Z7551,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z184,Z3718,Z7716,Z184⟩,⟨Z1148,Z4870,Z1148,Z1148⟩,⟨Z1928,Z5852,Z1928,Z1928⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6835,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨(R u7 Z360 7),Z4006,(R u7 Z360 7),(R u7 Z360 7)⟩,⟨Z1335,Z5156,Z1335,Z1335⟩,⟨(R (R Z2109 u33 33) u57 57),Z6094,(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨Z3038,Z6990,Z3038,Z3038⟩⟩,⟨⟨(R u77 Z659 77),Z4282,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨Z1499,Z5410,Z1499,Z1499⟩,⟨(R u112 Z2281 112),Z6450,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3262,Z7271,Z3262,Z3262⟩⟩,⟨⟨Z972,Z4642,Z972,Z972⟩,⟨(R u96 Z1651 96),Z5704,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2458 48),(R Z6657 u116 116),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3498,Z7581,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3560,(R Z7621 u116 116),(R u1 Z9 1)⟩,⟨Z1018,Z4740,Z1018,Z1018⟩,⟨(R (R Z1791 u33 33) u51 51),Z5746,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u112 Z2485 112),Z6729,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),Z3826,Z7793,(R u77 (R u65 Z238 65) 77)⟩,⟨(R Z1199 u71 71),Z4919,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z1989,Z5954,Z1989,Z1989⟩,⟨Z2836,Z6883,Z2836,Z2836⟩⟩,⟨⟨Z483,Z4086,Z483,Z483⟩,⟨Z1378,Z5287,Z1378,Z1378⟩,⟨(R u98 Z2177 98),Z6350,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u122 Z3094 122),Z7202,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4382,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u96 Z1547 96),Z5541,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u77 Z2337 77),Z6486,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3331,Z7503,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,Z7658,(R u1 Z92 1)⟩,⟨(R (R Z1067 u17 17) u53 53),Z4773,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1843,Z5780,Z1843,Z1843⟩,⟨(R Z2626 u116 116),Z6797,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨Z277,Z3866,(R Z7842 u116 116),Z277⟩,⟨(R u96 Z1238 96),Z5020,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2029 u71 71),Z6003,(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨(R u113 Z2930 113),Z6951,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u75 Z556 75),Z4154,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨(R u32 Z1414 32),Z5359,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u75 Z2225 75),(R Z6378 u116 116),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3150,Z7223,Z3150,Z3150⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4478,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1580 32),Z5577,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),Z6569,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3385,(R Z7533 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z160,Z3677,Z7698,Z160⟩,⟨Z1127,Z4816,Z1127,Z1127⟩,⟨(R (R Z1896 u33 33) u53 53),Z5826,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u113 Z2719 113),Z6818,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u7 Z319 7),Z3883,(R u7 Z319 7),(R u7 Z319 7)⟩,⟨(R Z1301 u73 73),Z5069,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R u112 Z2067 112),Z6058,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z6973,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R u75 Z599 75),Z4230,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u96 Z1456 96),Z5389,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6424,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3234,Z7246,Z3234,Z3234⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4570,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u32 Z1636 32),Z5669,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2429 112),Z6616,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3437,Z7562,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3737,(R Z7722 u116 116),(R Z188 u66 66)⟩,⟨(R u7 Z1160 7),Z4880,(R u7 Z1160 7),(R u7 Z1160 7)⟩,⟨Z1954,Z5857,Z1954,Z1954⟩,⟨Z2795,(R Z6850 u116 116),Z2795,Z2795⟩⟩,⟨⟨(R Z400 u71 71),Z4022,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨(R (R Z2131 u73 73) u97 97),Z6185,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3045,(R Z7003 u116 116),Z3045,Z3045⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4298,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u77 Z1506 77),Z5414,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2292,Z6459,Z2292,Z2292⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7277,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z985,Z4678,Z985,Z985⟩,⟨(R u96 Z1655 96),Z5712,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2465 48),(R Z6667 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3505,Z7587,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,Z7632,(R u65 Z26 65)⟩,⟨Z1029,Z4752,Z1029,Z1029⟩,⟨Z1800,Z5750,Z1800,Z1800⟩,⟨(R u113 Z2514 113),Z6752,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z260,Z3830,Z7802,Z260⟩,⟨(R u32 Z1206 32),Z4923,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u7 Z1996 7),Z5977,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2840,Z6906,Z2840,Z2840⟩⟩,⟨⟨Z504,Z4102,Z504,Z504⟩,⟨Z1395,Z5309,Z1395,Z1395⟩,⟨(R u122 (R u98 Z2182 98) 122),Z6357,(R u122 (R u98 Z2182 98) 122),(R u122 (R u98 Z2182 98) 122)⟩,⟨Z3109,Z7207,Z3109,Z3109⟩⟩,⟨⟨Z777,Z4410,Z777,Z777⟩,⟨(R u96 Z1557 96),Z5550,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2342,Z6492,Z2342,Z2342⟩,⟨Z3339,Z7508,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3652,Z7663,(R u75 (R u65 Z116 65) 75)⟩,⟨Z1076,Z4778,Z1076,Z1076⟩,⟨(R u98 Z1848 98),Z5785,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u50 Z2642 50),Z6802,(R u50 Z2642 50),(R u50 Z2642 50)⟩⟩,⟨⟨Z287,Z3871,Z287,Z287⟩,⟨(R u96 Z1245 96),Z5053,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z6016,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2937 113),Z6957,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4178,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u32 Z1424 32),Z5365,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u75 Z2230 75),Z6397,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3155,Z7229,Z3155,Z3155⟩⟩,⟨⟨(R u50 Z896 50),Z4494,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u96 Z1600 96),Z5581,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6576,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3394,Z7539,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z164,Z3703,Z7704,Z164⟩,⟨Z1133,Z4820,Z1133,Z1133⟩,⟨Z1905,Z5831,Z1905,Z1905⟩,⟨(R u113 Z2726 113),(R Z6823 u116 116),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u7 Z323 7),Z3974,(R u7 Z323 7),(R u7 Z323 7)⟩,⟨(R Z1306 u73 73),Z5088,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨(R u112 Z2074 112),Z6072,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3009,Z6978,Z3009,Z3009⟩⟩,⟨⟨Z617,Z4250,Z617,Z617⟩,⟨Z1466,Z5395,Z1466,Z1466⟩,⟨(R u48 Z2260 48),Z6433,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,(R Z7259 u116 116),Z3249,Z3249⟩⟩,⟨⟨(R Z957 u17 17),Z4586,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1643 96),Z5683,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2433 112),(R Z6631 u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3456,Z7569,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3758,(R Z7770 u116 116),(R Z193 u66 66)⟩,⟨(R u7 Z1167 7),Z4900,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R u118 Z1958 118),Z5863,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z6857 u116 116),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z405,Z4038,Z405,Z405⟩,⟨(R u122 Z1348 122),Z5198,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2136,Z6198,Z2136,Z2136⟩,⟨Z3049,Z7009,Z3049,Z3049⟩⟩,⟨⟨Z671,Z4314,Z671,Z671⟩,⟨(R u77 Z1511 77),Z5422,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨Z2309,Z6464,Z2309,Z2309⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7288,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z990,Z4694,Z990,Z990⟩,⟨(R u98 Z1749 98),Z5716,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u112 Z2472 112),Z6700,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3515,Z7601,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3614,(R Z7637 u116 116),(R u1 Z37 1)⟩,⟨(R Z1039 u116 116),Z4762,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1814 u97 97),Z5766,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),Z6757,(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩⟩,⟨⟨Z266,Z3854,Z7813,Z266⟩,⟨(R u32 Z1215 32),Z4929,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2014,Z5982,Z2014,Z2014⟩,⟨(R Z2866 u54 54),(R Z6911 u116 116),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4118,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u75 Z1400 75),Z5330,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2201,Z6367,Z2201,Z2201⟩,⟨(R (R Z3130 u53 53) u57 57),Z7213,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4438,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1561 96),Z5561,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),Z6504,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3355,Z7514,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3658,Z7671,(R u75 (R u65 Z129 65) 75)⟩,⟨Z1091,Z4785,Z1091,Z1091⟩,⟨(R u98 Z1859 98),Z5795,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2646,Z6807,Z2646,Z2646⟩⟩,⟨⟨(R Z294 u66 66),Z3875,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1255,Z5058,Z1255,Z1255⟩,⟨(R u48 Z2045 48),Z6035,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u122 Z2984 122),Z6962,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z565,Z4198,Z565,Z565⟩,⟨(R u32 Z1432 32),Z5371,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2234 75),Z6404,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R Z3182 u54 54),Z7234,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u50 Z901 50),Z4514,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u96 Z1605 96),Z5616,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2405 48),Z6588,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3413,Z7545,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z172,Z3710,Z7710,Z172⟩,⟨(R u118 Z1139 118),Z4860,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R Z1920 u97 97),Z5836,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨(R u118 Z2776 118),Z6830,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R u7 Z354 7),Z3990,(R u7 Z354 7),(R u7 Z354 7)⟩,⟨Z1313,Z5109,Z1313,Z1313⟩,⟨Z2096,Z6085,Z2096,Z2096⟩,⟨(R (R Z3025 u51 51) u57 57),Z6984,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z652 77),Z4266,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨Z1484,Z5405,Z1484,Z1484⟩,⟨(R u112 Z2274 112),Z6444,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3254,Z7265,Z3254,Z3254⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4626,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1647 96),Z5699,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2437 112),Z6645,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,Z7574,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3763,(R Z7776 u116 116),(R u1 Z201 1)⟩,⟨Z1185,Z4906,Z1185,Z1185⟩,⟨(R u98 Z1963 98),Z5867,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z2820,(R Z6863 u116 116),Z2820,Z2820⟩⟩,⟨⟨Z459,Z4054,Z459,Z459⟩,⟨(R u122 Z1352 122),Z5214,(R u122 Z1352 122),(R u122 Z1352 122)⟩,⟨(R (R Z2162 u34 34) u58 58),Z6206,(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3061,Z7015,Z3061,Z3061⟩⟩,⟨⟨(R u77 Z702 77),Z4334,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u32 Z1521 32),Z5524,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2327,(R Z6469 u116 116),Z2327,Z2327⟩,⟨Z3320,Z7492,Z3320,Z3320⟩⟩,⟨⟨Z999,Z4718,Z999,Z999⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5729,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2476 112),Z6718,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3524,Z7608,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3555,Z7616,(R u1 Z4 1)⟩,⟨Z1015,Z4735,Z1015,Z1015⟩,⟨(R Z1787 u33 33),Z5742,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2482 112),Z6724,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u65 Z226 65),Z3823,(R Z7785 u116 116),(R u65 Z226 65)⟩,⟨Z1196,Z4913,Z1196,Z1196⟩,⟨(R u118 Z1970 118),Z5872,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2833,(R Z6873 u116 116),Z2833,Z2833⟩⟩,⟨⟨Z480,Z4074,Z480,Z480⟩,⟨Z1369,Z5234,Z1369,Z1369⟩,⟨(R u98 Z2171 98),Z6226,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z3078 u58 58),(R Z7025 u116 116),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z723,Z4370,Z723,Z723⟩,⟨(R u32 Z1534 32),Z5534,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u77 Z2334 77),Z6478,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3326,Z7499,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3620,Z7653,Z88⟩,⟨(R Z1063 u17 17),Z4770,(R Z1063 u17 17),(R Z1063 u17 17)⟩,⟨Z1828,Z5777,Z1828,Z1828⟩,⟨(R u113 Z2615 113),Z6793,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z273,Z3861,Z7832,Z273⟩,⟨(R u96 Z1232 96),Z4971,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2026 u71 71),Z6000,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨(R u122 (R u113 Z2924 113) 122),Z6947,(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨(R u75 Z547 75),Z4138,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u75 Z1406 75),Z5338,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2218,Z6374,Z2218,Z2218⟩,⟨Z3141,Z7219,Z3141,Z3141⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4462,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1577 32),Z5573,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2375 112),Z6520,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3378,Z7521,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z154,Z3668,Z7684,Z154⟩,⟨Z1101,Z4805,Z1101,Z1101⟩,⟨(R (R Z1892 u33 33) u53 53),Z5823,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6814,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R u7 Z308 7),Z3880,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1281,Z5065,Z1281,Z1281⟩,⟨(R u112 Z2061 112),Z6052,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u122 (R Z2994 u114 114) 122),Z6969,(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨(R u75 Z593 75),Z4218,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1450 96),Z5379,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),Z6418,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3211,Z7241,Z3211,Z3211⟩⟩,⟨⟨(R Z931 u114 114),Z4554,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u32 Z1630 32),Z5661,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2410 48),(R Z6606 u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3433,(R Z7553 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z185,Z3719,Z7717,Z185⟩,⟨Z1149,Z4875,Z1149,Z1149⟩,⟨(R (R Z1950 u34 34) u54 54),Z5854,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R u118 (R Z2785 u114 114) 118),Z6837,(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z372,Z4010,Z372,Z372⟩,⟨Z1336,Z5164,Z1336,Z1336⟩,⟨Z2110,Z6096,Z2110,Z2110⟩,⟨Z3041,Z6991,Z3041,Z3041⟩⟩,⟨⟨(R u77 Z660 77),Z4286,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u77 Z1500 77),Z5411,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2285 112),Z6452,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,(R Z7272 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z979,Z4646,Z979,Z979⟩,⟨(R u96 Z1652 96),Z5706,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2459 48),(R Z6658 u116 116),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3500,(R Z7582 u116 116),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3561,(R Z7622 u116 116),(R u1 Z12 1)⟩,⟨Z1021,Z4743,Z1021,Z1021⟩,⟨Z1796,Z5747,Z1796,Z1796⟩,⟨(R u112 Z2487 112),Z6730,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R u65 Z239 65),Z3827,(R Z7797 u116 116),(R u65 Z239 65)⟩,⟨(R Z1200 u71 71),Z4920,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u7 Z1990 7),Z5956,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2837,Z6903,Z2837,Z2837⟩⟩,⟨⟨Z497,Z4090,Z497,Z497⟩,⟨(R Z1383 u11 11),Z5288,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨(R u122 Z2178 122),Z6353,(R u122 Z2178 122),(R u122 Z2178 122)⟩,⟨(R Z3103 u116 116),Z7203,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4390,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u96 Z1548 96),Z5543,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u77 Z2339 77),Z6488,(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3333,Z7504,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3647,Z7659,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1068 u17 17) u53 53),Z4774,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z1844 u34 34),Z5781,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u50 Z2639 50),Z6798,(R u50 Z2639 50),(R u50 Z2639 50)⟩⟩,⟨⟨Z281,Z3868,Z7851,Z281⟩,⟨(R u96 Z1241 96),Z5028,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2030,(R Z6005 u116 116),Z2030,Z2030⟩,⟨(R u113 Z2933 113),Z6952,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u75 Z557 75),Z4158,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u32 Z1418 32),Z5360,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2226,(R Z6380 u116 116),Z2226,Z2226⟩,⟨Z3151,Z7225,Z3151,Z3151⟩⟩,⟨⟨Z883,Z4482,Z883,Z883⟩,⟨(R u32 Z1581 32),Z5578,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),Z6570,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3386,Z7535,Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z161,Z3697,(R Z7699 u116 116),Z161⟩,⟨(R u118 Z1128 118),Z4817,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R (R Z1897 u33 33) u53 53),Z5827,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u113 Z2720 113),Z6820,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u7 Z320 7),Z3884,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1302,Z5071,Z1302,Z1302⟩,⟨(R u112 Z2070 112),Z6060,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2999,Z6974,Z2999,Z2999⟩⟩,⟨⟨(R u75 Z600 75),Z4234,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u96 Z1457 96),Z5391,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z6425 u116 116),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3235,Z7247,Z3235,Z3235⟩⟩,⟨⟨Z936,Z4574,Z936,Z936⟩,⟨(R u32 Z1637 32),Z5671,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2430 112),Z6624,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3451,Z7563,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3738,Z7728,(R Z189 u66 66)⟩,⟨Z1161,Z4881,Z1161,Z1161⟩,⟨(R u98 Z1955 98),Z5859,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨Z2796,Z6852,Z2796,Z2796⟩⟩,⟨⟨(R Z401 u71 71),Z4026,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨(R u122 Z1342 122),Z5191,(R u122 Z1342 122),(R u122 Z1342 122)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6186,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3046,Z7005,Z3046,Z3046⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4302,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u77 Z1508 77),Z5415,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨Z2295,Z6460,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7279 u116 116),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z986,Z4682,Z986,Z986⟩,⟨(R u96 Z1656 96),Z5713,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2467 48),(R Z6668 u116 116),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3506,Z7597,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,Z7634,(R u65 Z29 65)⟩,⟨Z1036,Z4754,Z1036,Z1036⟩,⟨Z1810,Z5751,Z1810,Z1810⟩,⟨(R u113 Z2515 113),Z6753,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z261,Z3831,(R Z7804 u116 116),Z261⟩,⟨(R u32 Z1209 32),Z4924,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2004,Z5978,Z2004,Z2004⟩,⟨(R Z2862 u54 54),Z6908,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4106,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u75 Z1396 75),Z5311,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨Z2189,Z6358,Z2189,Z2189⟩,⟨Z3115,Z7208,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4418,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1558 96),Z5551,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2349 48),Z6498,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3341,Z7510,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3653,Z7665,(R u65 Z117 65)⟩,⟨Z1077,Z4779,Z1077,Z1077⟩,⟨Z1851,Z5786,Z1851,Z1851⟩,⟨(R u50 Z2643 50),Z6804,(R u50 Z2643 50),(R u50 Z2643 50)⟩⟩,⟨⟨Z288,Z3872,Z288,Z288⟩,⟨(R u96 Z1247 96),Z5055,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2039 48),Z6022,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2939 113),Z6958,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4186,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u32 Z1426 32),Z5368,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2231 75),Z6400,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3156,Z7230,Z3156,Z3156⟩⟩,⟨⟨Z897,Z4498,Z897,Z897⟩,⟨(R u96 Z1602 96),Z5583,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2401,(R Z6578 u116 116),Z2401,Z2401⟩,⟨Z3395,(R Z7540 u116 116),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z165,Z3704,Z7705,Z165⟩,⟨(R u118 Z1134 118),Z4821,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1906,Z5832,Z1906,Z1906⟩,⟨(R u118 Z2770 118),Z6825,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u7 Z325 7),Z3978,(R u7 Z325 7),(R u7 Z325 7)⟩,⟨Z1307,Z5092,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z6074,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3018,Z6980,Z3018,Z3018⟩⟩,⟨⟨(R u77 Z646 77),Z4254,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1473,Z5396,Z1473,Z1473⟩,⟨(R u48 Z2261 48),Z6434,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,Z7261,Z3250,Z3250⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4606,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1644 96),Z5684,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2434 112),(R Z6632 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3460,Z7570,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z194,Z3759,Z7772,Z194⟩,⟨Z1175,Z4902,Z1175,Z1175⟩,⟨Z1959,Z5864,Z1959,Z1959⟩,⟨(R (R Z2810 u51 51) u53 53),Z6859,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z414 1),Z4042,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u122 Z1349 122),Z5203,(R u122 Z1349 122),(R u122 Z1349 122)⟩,⟨Z2140,Z6200,Z2140,Z2140⟩,⟨Z3050,(R Z7010 u116 116),Z3050,Z3050⟩⟩,⟨⟨(R Z694 u13 13),Z4322,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u77 Z1512 77),Z5425,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨Z2312,Z6465,Z2312,Z2312⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7292,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z991,Z4698,Z991,Z991⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5724,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u112 Z2473 112),Z6712,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3519,Z7604,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3615,Z7639,(R u1 Z38 1)⟩,⟨(R Z1040 u116 116),Z4763,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1815 u97 97),Z5767,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u50 (R u49 Z2526 49) 50),(R Z6758 u116 116),(R u50 (R u49 Z2526 49) 50),(R u50 (R u49 Z2526 49) 50)⟩⟩,⟨⟨Z267,Z3855,(R Z7819 u116 116),Z267⟩,⟨(R u32 Z1218 32),Z4933,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2015,Z5986,Z2015,Z2015⟩,⟨(R u118 Z2869 118),Z6913,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u75 Z543 75),Z4122,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨Z1401,Z5332,Z1401,Z1401⟩,⟨Z2203,Z6368,Z2203,Z2203⟩,⟨(R (R Z3131 u53 53) u57 57),Z7214,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4442,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1572,Z5562,Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z6506,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3357,Z7515,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3661,(R Z7674 u116 116),(R u65 Z130 65)⟩,⟨Z1093,Z4794,Z1093,Z1093⟩,⟨(R Z1869 u116 116),Z5801,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2647,Z6809,Z2647,Z2647⟩⟩,⟨⟨(R Z295 u66 66),Z3876,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1266,Z5059,Z1266,Z1266⟩,⟨(R u48 Z2047 48),Z6036,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u122 Z2985 122),Z6963,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z579,Z4202,Z579,Z579⟩,⟨(R u96 Z1440 96),Z5372,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2235 75),Z6406,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R (R Z3184 u54 54) u58 58),Z7236,(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u50 Z902 50),Z4522,(R u50 Z902 50),(R u50 Z902 50)⟩,⟨(R u96 Z1606 96),Z5649,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2406 48),Z6596,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3415,(R Z7546 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z173,Z3712,Z7711,Z173⟩,⟨(R u118 Z1140 118),Z4862,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R Z1922 u97 97),Z5837,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R u118 Z2780 118),Z6831,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u7 Z356 7),Z3994,(R u7 Z356 7),(R u7 Z356 7)⟩,⟨Z1315,Z5114,Z1315,Z1315⟩,⟨(R (R Z2104 u33 33) u57 57),Z6086,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3030,Z6985,Z3030,Z3030⟩⟩,⟨⟨(R u77 Z653 77),Z4270,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R Z1489 u13 13),Z5407,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u112 Z2275 112),Z6446,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3258,(R Z7266 u116 116),Z3258,Z3258⟩⟩,⟨⟨Z967,Z4630,Z967,Z967⟩,⟨(R u96 Z1648 96),Z5700,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2453,Z6647,Z2453,Z2453⟩,⟨Z3467,Z7577,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3764,Z7778,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1187,Z4907,Z1187,Z1187⟩,⟨(R u118 Z1966 118),Z5868,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2821,Z6865,Z2821,Z2821⟩⟩,⟨⟨Z471,Z4058,Z471,Z471⟩,⟨(R u122 Z1353 122),Z5223,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u98 Z2164 98),Z6208,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨(R Z3073 u58 58),(R Z7016 u116 116),(R Z3073 u58 58),(R Z3073 u58 58)⟩⟩,⟨⟨(R u77 Z703 77),Z4346,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u32 Z1523 32),Z5526,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u77 Z2328 77),(R Z6470 u116 116),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3321,Z7493,Z3321,Z3321⟩⟩,⟨⟨Z1001,Z4726,Z1001,Z1001⟩,⟨Z1765,Z5730,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z6719,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3525,Z7610,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3557,Z7617,(R u1 Z5 1)⟩,⟨Z1016,Z4736,Z1016,Z1016⟩,⟨(R (R Z1788 u33 33) u51 51),Z5743,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u112 Z2483 112),(R Z6725 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R u65 Z227 65),Z3824,(R Z7786 u116 116),(R u65 Z227 65)⟩,⟨(R Z1197 u71 71),Z4915,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z1977,Z5907,Z1977,Z1977⟩,⟨Z2834,Z6879,Z2834,Z2834⟩⟩,⟨⟨Z481,Z4078,Z481,Z481⟩,⟨Z1371,Z5269,Z1371,Z1371⟩,⟨(R u122 Z2172 122),Z6232,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u122 Z3081 122),(R Z7026 u116 116),(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z724,Z4374,Z724,Z724⟩,⟨(R u32 Z1535 32),Z5537,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2335,Z6480,Z2335,Z2335⟩,⟨Z3327,Z7500,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3642,(R Z7654 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1064 u17 17) u53 53),Z4771,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1839 u34 34),Z5778,(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨(R u113 Z2616 113),Z6794,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z275,Z3862,(R Z7838 u116 116),Z275⟩,⟨(R u96 Z1235 96),Z5001,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2027 u71 71),Z6001,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R u122 (R u113 Z2927 113) 122),Z6948,(R u122 (R u113 Z2927 113) 122),(R u122 (R u113 Z2927 113) 122)⟩⟩,⟨⟨(R u75 Z548 75),Z4142,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1408,Z5339,Z1408,Z1408⟩,⟨Z2223,Z6375,Z2223,Z2223⟩,⟨Z3146,Z7220,Z3146,Z3146⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4466,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1578 32),Z5574,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2376 112),Z6528,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3382,Z7531,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z158,Z3670,Z7687,Z158⟩,⟨(R Z1121 u54 54),Z4807,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z1893 u33 33),Z5824,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6816,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨(R u7 Z309 7),Z3881,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1284,Z5067,Z1284,Z1284⟩,⟨(R u112 Z2064 112),Z6053,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u122 (R Z2996 u114 114) 122),Z6970,(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨(R u75 Z594 75),Z4222,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨(R u96 Z1451 96),Z5380,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),Z6420,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3222,(R Z7242 u116 116),Z3222,Z3222⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4558,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u32 Z1632 32),Z5662,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2411 48),(R Z6608 u116 116),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3434,(R Z7555 u116 116),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z186,Z3733,(R Z7719 u116 116),Z186⟩,⟨(R u7 Z1154 7),Z4877,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u98 Z1951 98),Z5855,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u118 (R Z2786 u114 114) 118),Z6848,(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z379,Z4014,Z379,Z379⟩,⟨Z1338,Z5171,Z1338,Z1338⟩,⟨Z2112,Z6182,Z2112,Z2112⟩,⟨Z3043,Z7001,Z3043,Z3043⟩⟩,⟨⟨(R u77 Z664 77),Z4290,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u77 Z1502 77),Z5412,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u112 Z2286 112),Z6457,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7274,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z980,Z4662,Z980,Z980⟩,⟨(R u96 Z1653 96),Z5707,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2460 48),(R Z6660 u116 116),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3501,Z7584,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3564,Z7628,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1023,Z4745,Z1023,Z1023⟩,⟨Z1797,Z5748,Z1797,Z1797⟩,⟨(R u113 Z2511 113),Z6750,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z247,Z3828,Z7799,Z247⟩,⟨Z1201,Z4921,Z1201,Z1201⟩,⟨(R u7 Z1992 7),Z5973,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2838,Z6904,Z2838,Z2838⟩⟩,⟨⟨Z498,Z4094,Z498,Z498⟩,⟨Z1390,Z5289,Z1390,Z1390⟩,⟨(R u122 (R u98 Z2179 98) 122),Z6354,(R u122 (R u98 Z2179 98) 122),(R u122 (R u98 Z2179 98) 122)⟩,⟨Z3105,Z7204,Z3105,Z3105⟩⟩,⟨⟨(R u77 Z766 77),Z4398,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1549 96),Z5547,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u77 Z2340 77),Z6489,(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3335,Z7505,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3649,Z7660,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,Z4775,Z1070,Z1070⟩,⟨(R u98 Z1845 98),Z5782,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u50 Z2640 50),Z6799,(R u50 Z2640 50),(R u50 Z2640 50)⟩⟩,⟨⟨Z282,Z3869,Z282,Z282⟩,⟨(R u96 Z1242 96),Z5041,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2032 48),(R Z6008 u116 116),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u113 Z2934 113),(R Z6953 u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u75 Z558 75),Z4166,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u32 Z1419 32),Z5362,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2228 75),Z6388,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3152,Z7226,Z3152,Z3152⟩⟩,⟨⟨Z894,Z4486,Z894,Z894⟩,⟨(R u32 Z1582 32),Z5579,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2387 112),Z6572,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3388,Z7537,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z162,Z3699,Z7701,Z162⟩,⟨(R u118 Z1130 118),Z4818,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1899,Z5828,Z1899,Z1899⟩,⟨(R u113 Z2724 113),Z6821,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨(R u7 Z321 7),Z3885,(R u7 Z321 7),(R u7 Z321 7)⟩,⟨(R Z1304 u73 73),Z5072,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R u112 Z2071 112),Z6066,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3005,Z6975,Z3005,Z3005⟩⟩,⟨⟨(R u75 Z601 75),Z4238,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨(R u96 Z1458 96),Z5393,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),(R Z6426 u116 116),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3236,Z7257,Z3236,Z3236⟩⟩,⟨⟨Z941,Z4578,Z941,Z941⟩,⟨(R u32 Z1639 32),Z5679,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2431 112),Z6628,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3452,Z7566,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3741,Z7732,(R Z190 u66 66)⟩,⟨(R u7 Z1164 7),Z4882,(R u7 Z1164 7),(R u7 Z1164 7)⟩,⟨(R u118 (R u98 Z1956 98) 118),Z5861,(R u118 (R u98 Z1956 98) 118),(R u118 (R u98 Z1956 98) 118)⟩,⟨Z2797,Z6855,Z2797,Z2797⟩⟩,⟨⟨(R Z403 u71 71),Z4030,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u122 Z1343 122),Z5192,(R u122 Z1343 122),(R u122 Z1343 122)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6188,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3047,Z7007,Z3047,Z3047⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4306,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u77 Z1509 77),Z5416,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨Z2301,Z6461,Z2301,Z2301⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7281 u116 116),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z988,Z4686,Z988,Z988⟩,⟨(R u96 Z1657 96),Z5714,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2469 48),(R Z6672 u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3509,Z7598,Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3591,Z7635,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨(R Z1037 u116 116),Z4758,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1812 u97 97),Z5762,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2517 113),Z6755,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z262,Z3832,(R Z7806 u116 116),Z262⟩,⟨(R u32 Z1210 32),Z4926,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2006,Z5980,Z2006,Z2006⟩,⟨(R Z2864 u54 54),Z6909,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4110,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨Z1397,Z5312,Z1397,Z1397⟩,⟨Z2197,Z6365,Z2197,Z2197⟩,⟨Z3121,(R Z7209 u116 116),Z3121,Z3121⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4422,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1559 96),Z5558,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2350 48),Z6500,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3351,Z7511,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3654,(R Z7667 u116 116),(R u65 Z118 65)⟩,⟨Z1083,Z4782,Z1083,Z1083⟩,⟨Z1853,Z5787,Z1853,Z1853⟩,⟨(R u50 Z2644 50),Z6805,(R u50 Z2644 50),(R u50 Z2644 50)⟩⟩,⟨⟨Z289,Z3873,Z289,Z289⟩,⟨Z1250,Z5056,Z1250,Z1250⟩,⟨(R u48 Z2041 48),Z6024,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u122 Z2978 122),Z6959,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4190,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨(R u32 Z1430 32),Z5369,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,Z6401,Z2232,Z2232⟩,⟨Z3157,Z7231,Z3157,Z3157⟩⟩,⟨⟨(R u50 Z898 50),Z4502,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u96 Z1603 96),Z5585,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2402 48),(R Z6580 u116 116),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3397,Z7542,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z166,Z3706,(R Z7706 u116 116),Z166⟩,⟨(R u118 Z1137 118),Z4825,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z1912,Z5833,Z1912,Z1912⟩,⟨(R u118 Z2774 118),Z6827,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R u7 Z326 7),Z3982,(R u7 Z326 7),(R u7 Z326 7)⟩,⟨Z1310,Z5106,Z1310,Z1310⟩,⟨Z2083,Z6076,Z2083,Z2083⟩,⟨(R (R Z3021 u51 51) u57 57),Z6981,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z647 77),Z4258,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1475,Z5402,Z1475,Z1475⟩,⟨(R u112 Z2269 112),Z6436,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3251,Z7263,Z3251,Z3251⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4610,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1645 96),Z5692,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2435 112),Z6638,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3462,Z7571,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,Z7774,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1178,Z4903,Z1178,Z1178⟩,⟨(R u118 Z1960 118),Z5865,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6861,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u1 Z415 1),Z4046,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1350,Z5208,Z1350,Z1350⟩,⟨Z2143,Z6202,Z2143,Z2143⟩,⟨Z3051,Z7012,Z3051,Z3051⟩⟩,⟨⟨(R Z695 u13 13),Z4326,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1514,Z5505,Z1514,Z1514⟩,⟨(R Z2318 u13 13),Z6466,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3317,Z7489,Z3317,Z3317⟩⟩,⟨⟨Z992,Z4706,Z992,Z992⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5727,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2474 112),Z6714,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3521,Z7605,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3617,Z7641,(R u1 Z40 1)⟩,⟨(R Z1041 u116 116),Z4767,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1817 u97 97),Z5774,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2612 113),Z6760,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z268,Z3856,(R Z7821 u116 116),Z268⟩,⟨(R u32 Z1219 32),Z4934,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2020,Z5994,Z2020,Z2020⟩,⟨(R u118 Z2870 118),Z6915,(R u118 Z2870 118),(R u118 Z2870 118)⟩⟩,⟨⟨(R u75 Z544 75),Z4126,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u75 Z1402 75),Z5335,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R Z2212 u11 11),Z6370,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3134,Z7215,Z3134,Z3134⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4446,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1573 32),Z5563,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z6508,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3359,(R Z7516 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R Z7676 u116 116),Z141⟩,⟨Z1094,Z4798,Z1094,Z1094⟩,⟨Z1871,Z5813,Z1871,Z1871⟩,⟨Z2648,Z6810,Z2648,Z2648⟩⟩,⟨⟨(R Z296 u66 66),Z3877,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5061,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨(R u48 Z2048 48),Z6046,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u122 Z2988 122),Z6964,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨(R Z588 u11 11),Z4206,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1444 96),Z5374,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,Z6408,Z2236,Z2236⟩,⟨(R u122 (R u118 Z3189 118) 122),Z7237,(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩,⟨⟨(R u50 Z903 50),Z4530,(R u50 Z903 50),(R u50 Z903 50)⟩,⟨(R u96 Z1607 96),Z5651,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2407 48),Z6600,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3417,Z7548,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z174,Z3713,(R Z7712 u116 116),Z174⟩,⟨(R u118 Z1141 118),Z4867,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R Z1923 u97 97),Z5849,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u118 (R Z2781 u114 114) 118),Z6832,(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨(R u7 Z357 7),Z3998,(R u7 Z357 7),(R u7 Z357 7)⟩,⟨Z1328,Z5137,Z1328,Z1328⟩,⟨(R (R Z2107 u33 33) u57 57),Z6087,(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3031,(R Z6986 u116 116),Z3031,Z3031⟩⟩,⟨⟨(R u77 Z654 77),Z4274,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R Z1490 u13 13),Z5408,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2279 112),Z6448,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3260,Z7268,Z3260,Z3260⟩⟩,⟨⟨Z968,Z4634,Z968,Z968⟩,⟨(R u96 Z1649 96),Z5701,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2456 48),Z6648,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3488,Z7579,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3820,Z7780,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1189,Z4910,Z1189,Z1189⟩,⟨(R u118 (R u98 Z1967 98) 118),Z5869,(R u118 (R u98 Z1967 98) 118),(R u118 (R u98 Z1967 98) 118)⟩,⟨Z2827,Z6867,Z2827,Z2827⟩⟩,⟨⟨Z472,Z4062,Z472,Z472⟩,⟨Z1354,Z5225,Z1354,Z1354⟩,⟨(R u122 Z2165 122),(R Z6212 u116 116),(R u122 Z2165 122),(R u122 Z2165 122)⟩,⟨(R Z3074 u58 58),Z7018,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨(R u77 Z705 77),Z4354,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1530 32),Z5528,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u77 Z2330 77),(R Z6471 u116 116),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3322,Z7494,Z3322,Z3322⟩⟩,⟨⟨Z1005,Z4730,Z1005,Z1005⟩,⟨Z1770,Z5731,Z1770,Z1770⟩,⟨(R u112 Z2479 112),Z6720,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3528,Z7611,Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3559,(R Z7619 u116 116),(R u1 Z8 1)⟩,⟨Z1017,Z4737,Z1017,Z1017⟩,⟨(R (R Z1789 u33 33) u51 51),Z5744,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u112 Z2484 112),Z6727,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z3825,Z7792,(R u77 (R u65 Z237 65) 77)⟩,⟨(R Z1198 u71 71),Z4916,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨(R u7 Z1981 7),Z5946,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2835,Z6880,Z2835,Z2835⟩⟩,⟨⟨Z482,Z4082,Z482,Z482⟩,⟨Z1375,Z5277,Z1375,Z1375⟩,⟨(R u122 (R u98 Z2176 98) 122),Z6349,(R u122 (R u98 Z2176 98) 122),(R u122 (R u98 Z2176 98) 122)⟩,⟨(R u122 Z3082 122),Z7032,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4378,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u96 Z1546 96),Z5540,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u77 Z2336 77),Z6485,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3328,Z7501,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,Z7656,(R u1 Z91 1)⟩,⟨(R (R Z1065 u17 17) u53 53),Z4772,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R Z1840 u34 34),Z5779,(R Z1840 u34 34),(R Z1840 u34 34)⟩,⟨(R u113 Z2617 113),Z6795,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z276,Z3863,(R Z7839 u116 116),Z276⟩,⟨(R u96 Z1236 96),Z5011,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2028 u71 71),Z6002,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨(R u122 (R u113 Z2928 113) 122),Z6950,(R u122 (R u113 Z2928 113) 122),(R u122 (R u113 Z2928 113) 122)⟩⟩,⟨⟨(R u75 Z555 75),Z4150,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨Z1413,Z5353,Z1413,Z1413⟩,⟨(R u75 Z2224 75),Z6376,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3147,(R Z7221 u116 116),Z3147,Z3147⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4474,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1579 32),Z5576,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),Z6532,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3384,Z7532,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z159,Z3675,Z7697,Z159⟩,⟨(R u118 Z1125 118),Z4814,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R (R Z1894 u33 33) u53 53),Z5825,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R u113 Z2718 113),Z6817,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u7 Z310 7),Z3882,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1293,Z5068,Z1293,Z1293⟩,⟨(R u112 Z2065 112),Z6054,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u122 (R Z2997 u114 114) 122),Z6971,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨(R u75 Z595 75),Z4226,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨(R u96 Z1452 96),Z5381,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6422,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3232,Z7244,Z3232,Z3232⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4566,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u32 Z1634 32),Z5668,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2428 112),Z6614,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3436,(R Z7556 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z187,Z3735,(R Z7721 u116 116),Z187⟩,⟨Z1159,Z4878,Z1159,Z1159⟩,⟨(R u118 Z1953 118),Z5856,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z2787,Z6849,Z2787,Z2787⟩⟩,⟨⟨Z391,Z4018,Z391,Z391⟩,⟨(R u122 Z1340 122),Z5182,(R u122 Z1340 122),(R u122 Z1340 122)⟩,⟨(R Z2130 u97 97),Z6184,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3044,Z7002,Z3044,Z3044⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4294,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨Z1505,Z5413,Z1505,Z1505⟩,⟨(R u112 Z2287 112),Z6458,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7276,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z983,Z4670,Z983,Z983⟩,⟨(R u96 Z1654 96),Z5711,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2464 48),(R Z6665 u116 116),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3503,Z7586,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z7629,(R u65 Z24 65)⟩,⟨Z1027,Z4751,Z1027,Z1027⟩,⟨Z1798,Z5749,Z1798,Z1798⟩,⟨(R u113 Z2512 113),Z6751,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z259,Z3829,Z7801,Z259⟩,⟨(R u32 Z1203 32),Z4922,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u7 Z1993 7),Z5974,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2839,Z6905,Z2839,Z2839⟩⟩,⟨⟨Z501,Z4098,Z501,Z501⟩,⟨(R u75 Z1394 75),Z5290,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u98 Z2180 98),Z6356,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3108,Z7206,Z3108,Z3108⟩⟩,⟨⟨(R u75 Z769 75),Z4406,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1556 96),Z5548,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u77 Z2341 77),Z6490,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3337,(R Z7506 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R Z7661 u116 116),(R u1 Z104 1)⟩,⟨Z1071,Z4777,Z1071,Z1071⟩,⟨(R u98 Z1846 98),Z5784,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u50 Z2641 50),(R Z6800 u116 116),(R u50 Z2641 50),(R u50 Z2641 50)⟩⟩,⟨⟨Z283,Z3870,Z283,Z283⟩,⟨(R u96 Z1244 96),Z5046,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2035 48),Z6014,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),Z6955,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4174,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨(R u32 Z1420 32),Z5363,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,Z6396,Z2229,Z2229⟩,⟨Z3153,Z7227,Z3153,Z3153⟩⟩,⟨⟨Z895,Z4490,Z895,Z895⟩,⟨(R u96 Z1599 96),Z5580,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),Z6574,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3393,Z7538,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z163,Z3701,Z7703,Z163⟩,⟨(R u118 Z1131 118),Z4819,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1901,Z5830,Z1901,Z1901⟩,⟨(R u113 Z2725 113),Z6822,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u7 Z322 7),Z3886,(R u7 Z322 7),(R u7 Z322 7)⟩,⟨(R Z1305 u73 73),Z5087,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R u112 Z2073 112),Z6070,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3006,(R Z6976 u116 116),Z3006,Z3006⟩⟩,⟨⟨Z606,Z4246,Z606,Z606⟩,⟨Z1463,Z5394,Z1463,Z1463⟩,⟨(R u48 Z2259 48),(R Z6428 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3248,Z7258,Z3248,Z3248⟩⟩,⟨⟨Z944,Z4582,Z944,Z944⟩,⟨(R u32 Z1642 32),Z5681,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2432 112),(R Z6629 u116 116),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3454,Z7567,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3756,Z7769,(R Z191 u66 66)⟩,⟨(R u7 Z1165 7),Z4897,(R u7 Z1165 7),(R u7 Z1165 7)⟩,⟨(R u98 Z1957 98),Z5862,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2807,Z6856,Z2807,Z2807⟩⟩,⟨⟨(R Z404 u71 71),Z4034,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨Z1347,Z5194,Z1347,Z1347⟩,⟨(R (R Z2135 u73 73) u97 97),Z6190,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3048,Z7008,Z3048,Z3048⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4310,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨Z1510,Z5417,Z1510,Z1510⟩,⟨Z2303,Z6462,Z2303,Z2303⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7282 u116 116),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z989,Z4690,Z989,Z989⟩,⟨(R u96 Z1658 96),Z5715,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2471 48),Z6696,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3510,(R Z7599 u116 116),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3613,Z7636,(R u1 Z36 1)⟩,⟨(R Z1038 u116 116),Z4760,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1813 u97 97),Z5764,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2519 113),Z6756,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z263,Z3852,(R Z7807 u116 116),Z263⟩,⟨(R u32 Z1212 32),Z4927,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2009,Z5981,Z2009,Z2009⟩,⟨Z2865,Z6910,Z2865,Z2865⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4114,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u75 Z1398 75),Z5328,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨Z2200,Z6366,Z2200,Z2200⟩,⟨(R (R Z3126 u53 53) u57 57),Z7211,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4426,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1560 96),Z5560,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z6502,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,Z7513,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3656,Z7669,(R u75 (R u65 Z128 65) 75)⟩,⟨Z1089,Z4784,Z1089,Z1089⟩,⟨(R u98 Z1857 98),Z5788,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2645,Z6806,Z2645,Z2645⟩⟩,⟨⟨Z293,Z3874,Z293,Z293⟩,⟨Z1254,Z5057,Z1254,Z1254⟩,⟨(R u48 Z2044 48),Z6034,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u122 Z2982 122),Z6960,(R u122 Z2982 122),(R u122 Z2982 122)⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4194,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u32 Z1431 32),Z5370,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2233 75),Z6402,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3158,(R Z7232 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u50 Z899 50),Z4510,(R u50 Z899 50),(R u50 Z899 50)⟩,⟨(R u96 Z1604 96),Z5597,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2403 48),Z6586,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3412,Z7544,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z167,Z3708,Z7708,Z167⟩,⟨Z1138,Z4848,Z1138,Z1138⟩,⟨(R Z1918 u97 97),Z5834,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨(R u118 Z2775 118),Z6828,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z353,Z3986,Z353,Z353⟩,⟨Z1312,Z5107,Z1312,Z1312⟩,⟨Z2084,(R Z6080 u116 116),Z2084,Z2084⟩,⟨(R (R Z3023 u51 51) u57 57),Z6983,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R u77 Z648 77),Z4262,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1477,Z5404,Z1477,Z1477⟩,⟨(R u112 Z2273 112),Z6442,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3252,Z7264,Z3252,Z3252⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4618,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1646 96),Z5696,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z6640,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3463,(R Z7572 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3761,Z7775,(R u1 Z200 1)⟩,⟨Z1181,Z4904,Z1181,Z1181⟩,⟨(R u118 (R u98 Z1962 98) 118),Z5866,(R u118 (R u98 Z1962 98) 118),(R u118 (R u98 Z1962 98) 118)⟩,⟨Z2818,Z6862,Z2818,Z2818⟩⟩,⟨⟨(R u1 Z426 1),Z4050,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u122 Z1351 122),Z5213,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R Z2159 u58 58),Z6204,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3052,Z7014,Z3052,Z3052⟩⟩,⟨⟨Z697,Z4330,Z697,Z697⟩,⟨(R u32 Z1520 32),Z5522,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R Z2319 u13 13),Z6468,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3319,Z7490,Z3319,Z3319⟩⟩,⟨⟨Z993,Z4710,Z993,Z993⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5728,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u112 Z2475 112),Z6717,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3522,(R Z7606 u116 116),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3618,Z7642,(R u1 Z41 1)⟩,⟨Z1042,Z4768,Z1042,Z1042⟩,⟨Z1818,Z5775,Z1818,Z1818⟩,⟨(R u113 Z2613 113),Z6762,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z269,Z3859,(R Z7822 u116 116),Z269⟩,⟨(R u32 Z1221 32),Z4935,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2024,Z5996,Z2024,Z2024⟩,⟨(R Z2891 u116 116),Z6916,(R Z2891 u116 116),(R Z2891 u116 116)⟩⟩,⟨⟨(R u75 Z545 75),Z4130,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u75 Z1403 75),Z5336,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2214 u11 11),Z6372,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3135,Z7216,Z3135,Z3135⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4450,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u32 Z1575 32),Z5564,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),(R Z6510 u116 116),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3372,Z7518,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z147,Z3665,(R Z7677 u116 116),Z147⟩,⟨Z1095,Z4799,Z1095,Z1095⟩,⟨Z1873,Z5815,Z1873,Z1873⟩,⟨(R u118 (R u113 Z2708 113) 118),Z6811,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z298 u66 66),Z3878,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R (R Z1279 u17 17) u57 57),Z5062,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨(R u48 Z2050 48),Z6048,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u122 Z2991 122),(R Z6965 u116 116),(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨(R Z590 u11 11),Z4210,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1445 96),Z5376,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,Z6414,Z2242,Z2242⟩,⟨(R u122 Z3191 122),Z7239,(R u122 Z3191 122),(R u122 Z3191 122)⟩⟩,⟨⟨(R Z904 u17 17),Z4538,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u96 Z1608 96),Z5652,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2408 48),Z6602,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3418,Z7550,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z177,Z3716,Z7714,Z177⟩,⟨Z1142,Z4868,Z1142,Z1142⟩,⟨Z1924,Z5851,Z1924,Z1924⟩,⟨(R u118 (R Z2782 u114 114) 118),(R Z6833 u116 116),(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨(R u7 Z359 7),Z4002,(R u7 Z359 7),(R u7 Z359 7)⟩,⟨(R Z1333 u58 58),Z5147,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R (R Z2108 u33 33) u57 57),Z6088,(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨Z3032,Z6988,Z3032,Z3032⟩⟩,⟨⟨(R u77 Z658 77),Z4278,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u77 Z1498 77),Z5409,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u112 Z2280 112),Z6449,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3261,Z7270,Z3261,Z3261⟩⟩,⟨⟨Z971,Z4638,Z971,Z971⟩,⟨(R u96 Z1650 96),Z5702,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2457 48),Z6652,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3495,Z7580,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3821,Z7781,(R u1 Z213 1)⟩,⟨Z1192,Z4911,Z1192,Z1192⟩,⟨(R u98 Z1968 98),Z5870,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2831,(R Z6870 u116 116),Z2831,Z2831⟩⟩,⟨⟨Z475,Z4066,Z475,Z475⟩,⟨Z1360,Z5229,Z1360,Z1360⟩,⟨(R u98 Z2167 98),Z6218,(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨(R Z3075 u58 58),Z7020,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨(R u77 Z706 77),Z4358,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1532 32),Z5529,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u77 Z2331 77),(R Z6472 u116 116),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3323,(R Z7495 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z1010,Z4733,Z1010,Z1010⟩,⟨Z1783,Z5738,Z1783,Z1783⟩,⟨(R u112 Z2480 112),Z6722,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3533,(R Z7612 u116 116),Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37564 ok37564)
