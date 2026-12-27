import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s26140 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 963886881576763476) (lf 1106053) (lf 1106053)) (node (lf 95119232770189) (lf 9298140900131284402234) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695823) (lf 1126015364691345416) (lf 1695823) (lf 1695823)) (lf 69826975031351)) (node (node (lf 42334217805837) (lf 9298140877041540218896) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702859460773) (lf 909815644542287880) (lf 134702859460773) (lf 134702859460773)) (node (lf 1761367) (lf 945863683417341966) (lf 1761367) (lf 1761367)) (lf 69827243728991)) (node (node (lf 7674638256168252850312) (lf 7600842270470639566876) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819325087) (lf 17248632906) (lf 12819325087) (lf 12819325087)) (node (lf 6376087583) (lf 14094221350) (lf 6376087583) (lf 6376087583)) (lf 3244331)) (node (node (lf 810742502202318980) (lf 8855364989270316662824) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 127007486173319) (lf 141301338685514) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980517093) (lf 945866983831322666) (lf 16980517093) (lf 16980517093)) (lf 3178869))) (node (node (node (lf 13221798021) (lf 8043465042451602014224) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 9298239987019668127816) (lf 97318524510351) (lf 97318524510351)) (node (lf 13893165199) (lf 91268860657676) (lf 13893165199) (lf 13893165199)) (lf 8121147481)) (node (node (lf 6346382602072256233604) (lf 9150287705672744402968) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12416639157) (lf 1157560353560641548) (lf 12416639157) (lf 12416639157)) (node (lf 1108007568553951430) (lf 13154549828) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 2105597)) (node (node (lf 3691241497) (lf 9150341752166807830558) (lf 3691241497) (lf 3691241497)) (node (lf 1564833) (lf 882795697723179044) (lf 1564833) (lf 1564833)) (node (lf 761889) (lf 137452107808836) (lf 761889) (lf 761889)) (lf 3506497)) (node (node (lf 1035927981128999046) (lf 7527055302971760164908) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 110514274869385) (lf 666609719791681544) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175128783) (lf 9224471022924181962820) (lf 16175128783) (lf 16175128783)) (lf 3244411))) (node (node (node (lf 84122371432583) (lf 6346391609265000529936) (lf 84122371432583) (lf 84122371432583)) (node (lf 3288702993) (lf 9372062995410194464846) (lf 3288702993) (lf 3288702993)) (node (lf 16174948557) (lf 9076680866765797359628) (lf 16174948557) (lf 16174948557)) (lf 68727731871803)) (node (node (lf 96216999387275) (lf 6715371531134182948888) (lf 96216999387275) (lf 96216999387275)) (node (lf 138001394393259) (lf 1157562552718147598) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978123) (lf 1107976777731325990) (lf 67626206978123) (lf 67626206978123)) (lf 3195149)) (node (node (lf 103914386137229) (lf 9150422816960100646942) (lf 103914386137229) (lf 103914386137229)) (node (lf 1728707) (lf 1157532867514368038) (lf 1728707) (lf 1728707)) (node (lf 1777825) (lf 7231871364596804927524) (lf 1777825) (lf 1777825)) (lf 3293515)) (node (node (lf 6789194545579406164104) (lf 9371783754641110941742) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1486246157188972619) (lf 1098959682066612232) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 1974481) (lf 878294295977984016))) (node (node (node (lf 7379382255801213173892) (lf 7600833256674315042832) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1491124) (lf 1319041) (lf 1491124) (lf 1491124)) (node (lf 119311307530389) (lf 115458654191630) (lf 119311307530389) (lf 119311307530389)) (lf 138555311210682)) (node (node (lf 7600842271574581174406) (lf 9372080980121890029592) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 16980091067) (lf 17248321572) (lf 16980091067) (lf 16980091067)) (node (lf 6241820749) (lf 134154512662644) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 270361) (lf 8855256902879259574312) (lf 270361) (lf 270361)) (node (lf 7822338331541218279556) (lf 1157559256062263338) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 2023655) (lf 7231889380094826070054) (lf 2023655) (lf 2023655)) (lf 3195235)) (node (node (lf 102816082649227) (lf 9150548930943806783542) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912724082885) (lf 9002749773083725561864) (lf 114912724082885) (lf 114912724082885)) (lf 13724918087124272185396) (lf 878304192522305566)))) (node (node (node (node (lf 1597575) (lf 1144046259834699888) (lf 1597575) (lf 1597575)) (node (lf 97318390243469) (lf 9372026955618059157562) (lf 97318390243469) (lf 97318390243469)) (node (lf 12322848423588720590862) (lf 666610819571761164) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 140204444672215)) (node (node (lf 95117487743115) (lf 5829873772398985314328) (lf 95117487743115) (lf 95117487743115)) (node (lf 7986421815) (lf 1107974028146950152) (lf 7986421815) (lf 7986421815)) (node (lf 7986667591) (lf 945864782928986126) (lf 7986667591) (lf 7986667591)) (lf 17114816759)) (node (node (lf 99516071190661) (lf 9371783744745506291740) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325175) (lf 2105554) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 107763548586026) (lf 14967070935) (lf 14967070935)) (lf 3440941)) (node (node (lf 1026919682631049348) (lf 8855401018067335692328) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8486466154191170060422) (lf 1157560357721391178) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517037) (lf 1126015366973046826) (lf 16980517037) (lf 16980517037)) (lf 3211639))) (node (node (node (lf 13355786375) (lf 5829873768000938803216) (lf 13355786375) (lf 13355786375)) (node (lf 105015105904807) (lf 9372081006510169096264) (lf 105015105904807) (lf 105015105904807)) (node (lf 5436465225) (lf 14094008332) (lf 5436465225) (lf 5436465225)) (lf 9445854497302812229816)) (node (node (lf 7527046286980775231620) (lf 6346391613663047041048) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12416622761) (lf 738668406630522894) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 16375775348) (lf 8120901657) (lf 8120901657)) (lf 3252619)) (node (node (lf 712735) (lf 7379481342685233922078) (lf 712735) (lf 712735)) (node (lf 1548449) (lf 909817295487451172) (lf 1548449) (lf 1548449)) (node (lf 106390194915959185433296928) (lf 135253218738246) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227973)) (node (node (lf 2751782949) (lf 9150503889449974857772) (lf 2751782949) (lf 2751782949)) (node (lf 972891882211819716) (lf 7305541231908302716936) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16174932143) (lf 9076707920249398837318) (lf 16174932143) (lf 16174932143)) (lf 3416479))) (node (node (node (lf 110511187370119) (lf 7379409277394614468624) (lf 110511187370119) (lf 110511187370119)) (node (lf 11879702701) (lf 9150666042126304673878) (lf 11879702701) (lf 11879702701)) (node (lf 16174948497) (lf 9224263826554996965388) (lf 16174948497) (lf 16174948497)) (lf 69827243630651)) (node (node (lf 96217938927759) (lf 7527046284777389129752) (lf 96217938927759) (lf 96217938927759)) (node (lf 16845856939) (lf 91270270844966) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139091) (lf 909820593149919274) (lf 138003542139091) (lf 138003542139091)) (lf 3326223)) (node (node (lf 990879889489035404) (lf 7896107270340352737310) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459212463857270853) (lf 1098969576328445985) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 942187) (lf 9002776810074652622884) (lf 942187) (lf 942187)) (lf 3490127)) (node (node (lf 828759099802173576) (lf 9371873826633658515502) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 120410416439435) (lf 93467615510536) (lf 120410416439435) (lf 120410416439435)) (lf 8255348851) (lf 981891930814890000))) (node (node (node (lf 7379454317793767399556) (lf 7600896307069098344464) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1387172460931514421) (lf 1157503178686709768) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 134704470319301) (lf 91268994875406) (lf 134704470319301) (lf 134704470319301)) (lf 14020102025499227619420)) (node (node (lf 82209907429036952849072140) (lf 7526983236581629083676) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12684992669) (lf 17248337958) (lf 12684992669) (lf 12684992669)) (node (lf 8389369885) (lf 93469494558756) (lf 8389369885) (lf 8389369885)) (lf 3309861)) (node (node (lf 1319065) (lf 8043618178033072422952) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 1157536168062566468) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9224471006431507546150) (lf 16577781927) (lf 16577781927)) (lf 3342691)) (node (node (lf 102266125508746) (lf 9372080996614564446262) (lf 102266125508746) (lf 102266125508746)) (node (lf 13758980293) (lf 7453232278088559411208) (lf 13758980293) (lf 13758980293)) (lf 139104664330421) (lf 963877533244899358)))) (node (node (node (node (lf 10000343173) (lf 6198790635077291409424) (lf 10000343173) (lf 10000343173)) (node (lf 12684992677) (lf 9150503904843137646664) (lf 12684992677) (lf 12684992677)) (node (lf 14027448519) (lf 9933258764) (lf 14027448519) (lf 14027448519)) (lf 140204310192311)) (node (node (lf 112711552835723) (lf 6641530511643681980440) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577405111) (lf 882782497342234636) (lf 16577405111) (lf 16577405111)) (node (lf 122609976631495) (lf 1108000966584483854) (lf 122609976631495) (lf 122609976631495)) (lf 17114783967)) (node (node (lf 810733705035423876) (lf 8043708243428550230044) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 516129) (lf 17248977012) (lf 516129) (lf 516129)) (node (lf 14967038159) (lf 134151828045866) (lf 14967038159) (lf 14967038159)) (lf 3424565)) (node (node (lf 161631833538599) (lf 9298140890235679752232) (lf 161631833538599) (lf 161631833538599)) (node (lf 4899528773) (lf 141303754670198) (lf 4899528773) (lf 4899528773)) (node (lf 15369609389) (lf 945864786552864836) (lf 15369609389) (lf 15369609389)) (lf 3309943))) (node (node (node (lf 891803995215036551) (lf 7526974222785304559632) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 12819226795) (lf 9371927886321861476428) (lf 12819226795) (lf 12819226795)) (node (lf 5436448785) (lf 7231871351402665394188) (lf 5436448785) (lf 5436448785)) (lf 69827377979507)) (node (node (lf 43432789811215) (lf 7379409281792660979736) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 882783596853862414) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 765702106538917924) (lf 14564384921) (lf 14564384921)) (lf 3449251)) (node (node (lf 10330573028833030774792) (lf 7527082316872943042590) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105529) (lf 1098968479837356068) (lf 2105529) (lf 2105529)) (node (lf 2105567) (lf 135253487173706) (lf 2105567) (lf 2105567)) (lf 3211591)) (node (node (lf 89462576903014139050622984) (lf 9372026947921477763116) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 972891882211819656) (lf 9076428662987640897544) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 17114456239) (lf 1126015368852095046) (lf 17114456239) (lf 17114456239)) (lf 3359103))) (node (node (node (lf 92919001325701) (lf 8855148803294062952464) (lf 92919001325701) (lf 92919001325701)) (node (lf 11879686313) (lf 9372026973210245202010) (lf 11879686313) (lf 11879686313)) (node (lf 119860996235458) (lf 1126015364959780876) (lf 119860996235458) (lf 119860996235458)) (lf 114248139087094465260372026)) (node (node (lf 113810124955787) (lf 8043618169236979400728) (lf 113810124955787) (lf 113810124955787)) (node (lf 4094074925) (lf 14094073889) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356811) (lf 1107993270405742660) (lf 138003676356811) (lf 138003676356811)) (lf 3490065)) (node (node (lf 10551960982613844549646) (lf 9372026940224896368670) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 117111747322053) (lf 1157562554328760358) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892547) (lf 945864784405381156) (lf 1892547) (lf 1892547)) (lf 3391835)) (node (node (lf 58827026571307) (lf 9150666023434607001652) (lf 58827026571307) (lf 58827026571307)) (node (lf 981896882577490058) (lf 14093975560) (lf 981896882577490058) (lf 981896882577490058)) (lf 66528306159669) (lf 878288799225069596))) (node (node (node (lf 11476787339) (lf 7600959357463881646096) (lf 11476787339) (lf 11476787339)) (node (lf 16443187381) (lf 738678858701897736) (lf 16443187381) (lf 16443187381)) (node (lf 119311307415701) (lf 134149948997646) (lf 119311307415701) (lf 119311307415701)) (lf 14020102025498824769596)) (node (node (lf 97316511015053) (lf 9150296715071022415900) (lf 97316511015053) (lf 97316511015053)) (node (lf 4228341807) (lf 13153894433) (lf 4228341807) (lf 4228341807)) (node (lf 14832853149) (lf 14094204964) (lf 14832853149) (lf 14832853149)) (lf 3227943)) (node (node (lf 1315079681447624741) (lf 9371783751342576058408) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167279687) (lf 1157562556342026308) (lf 179226167279687) (lf 179226167279687)) (node (lf 7583899689) (lf 945863685296390186) (lf 7583899689) (lf 7583899689)) (lf 3309929)) (node (node (lf 33538124898341) (lf 9371864826031473524794) (lf 33538124898341) (lf 33538124898341)) (node (lf 13758980237) (lf 945849389363314696) (lf 13758980237) (lf 13758980237)) (lf 1117027413064843444) (lf 981891932828155950)))) (node (node (node (node (lf 11074117765) (lf 6862873421732043227152) (lf 11074117765) (lf 11074117765)) (node (lf 1433647) (lf 8855401035659521736776) (lf 1433647) (lf 1433647)) (node (lf 113813078204559) (lf 115458654175244) (lf 113813078204559) (lf 113813078204559)) (lf 1117028512710705334)) (node (node (lf 112710479126669) (lf 7600761203478323494936) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287311014) (lf 1157533965281181708) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 999917878962176198) (lf 9224480000436622770190) (lf 999917878962176198) (lf 999917878962176198)) (lf 1056893)) (node (node (lf 954862087519248516) (lf 7379454321087469649950) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 96718788214909369626001440) (lf 747687700647411745) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14966972575) (lf 111063828348996) (lf 14966972575) (lf 14966972575)) (lf 3350935)) (node (node (lf 100617059360903) (lf 9298275998224501112872) (lf 100617059360903) (lf 100617059360903)) (node (lf 5973286981) (lf 1126034055449444385) (lf 5973286981) (lf 5973286981)) (node (lf 131956697825452) (lf 1098993770953605188) (lf 131956697825452) (lf 131956697825452)) (lf 3449251))) (node (node (node (lf 40134926016521) (lf 8043483056850111528976) (lf 40134926016521) (lf 40134926016521)) (node (lf 7010555477762724118670) (lf 9298140911126400680014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027448521) (lf 945849389631750156) (lf 14027448521) (lf 14027448521)) (lf 68727732068443)) (node (node (lf 1216014782356914191) (lf 8855148807692109463576) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 67624193450027) (lf 141301338193934) (lf 67624193450027) (lf 67624193450027)) (node (lf 16711885001) (lf 1125990076729212964) (lf 16711885001) (lf 16711885001)) (lf 3178761)) (node (node (lf 7969822190145161560200) (lf 7379535385880762466334) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9445588753034933305504) (lf 1157562554194542628) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105565) (lf 16778936442) (lf 2105565) (lf 2105565)) (lf 3342663)) (node (node (lf 97318121824393) (lf 8043618181331607306286) (lf 97318121824393) (lf 97318121824393)) (node (lf 58829174317131) (lf 747678911131074568) (lf 58829174317131) (lf 58829174317131)) (node (lf 139654084542638) (lf 9224480033421971603530) (lf 139654084542638) (lf 139654084542638)) (lf 3506559))) (node (node (node (lf 110511187435657) (lf 7822176171160722800656) (lf 110511187435657) (lf 110511187435657)) (node (lf 16174686377) (lf 9298276037806919712880) (lf 16174686377) (lf 16174686377)) (node (lf 1531287651155116117) (lf 9933275150) (lf 1531287651155116117) (lf 1531287651155116117)) (lf 140204578660539)) (node (node (lf 6420178585566483398790) (lf 9150485864056349065240) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8389107741) (lf 135250735956086) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967399051466) (lf 1107994369917370438) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490073)) (node (node (lf 999903581619609742) (lf 8043564134837543878696) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125908377247941) (lf 1157536166317735978) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876133) (lf 9224281854147646013476) (lf 1876133) (lf 1876133)) (lf 3473761)) (node (node (lf 1342130966965370923) (lf 8855337975369133785142) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 51132458688581) (lf 6125057697579801018376) (lf 51132458688581) (lf 51132458688581)) (lf 66528305913909) (lf 878294296917508126))) (node (node (node (lf 1155085) (lf 7600977371862391160848) (lf 1155085) (lf 1155085)) (node (lf 12148056213) (lf 765700456466169864) (lf 12148056213) (lf 12148056213)) (node (lf 9003002018649834406084) (lf 945847190742679566) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980549853)) (node (node (lf 97316510998665) (lf 7822176177757792567324) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341871) (lf 13288874054) (lf 8523341871) (lf 8523341871)) (node (lf 16980353229) (lf 93469628776486) (lf 16980353229) (lf 16980353229)) (lf 3408169)) (node (node (lf 99517413531813) (lf 8855337967672552390696) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1157560357452955718) (lf 127008023060679) (lf 127008023060679)) (node (lf 197920146653224) (lf 7453376411968333201450) (lf 197920146653224) (lf 197920146653224)) (lf 3441009)) (node (node (lf 11068316686594672508940) (lf 9371873833230728282170) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 121509793800333) (lf 9224263824355973709832) (lf 121509793800333) (lf 121509793800333)) (lf 66528440377399) (lf 963880284506996808))))) (node (node (node (node (node (lf 1138821) (lf 1135024766928781398) (lf 1138821) (lf 1138821)) (node (lf 11611234469) (lf 9371927876426256826426) (lf 11611234469) (lf 11611234469)) (node (lf 52232104534087) (lf 9076897037348888281096) (lf 52232104534087) (lf 52232104534087)) (lf 13798732086666477846614)) (node (node (lf 1207006483456327693) (lf 9371927853336512643088) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 134702322458773) (lf 1157536164036034568) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 9002893891570336563214) (lf 65426915254343) (lf 65426915254343)) (lf 69827243728959)) (node (node (lf 7674638256168252833928) (lf 7527109337371195686940) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 17114325179) (lf 1720353) (lf 17114325179) (lf 17114325179)) (node (lf 6376054863) (lf 134151559610406) (lf 6376054863) (lf 6376054863)) (lf 3309867)) (node (node (lf 1026919682631073957) (lf 9150512894450206359592) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 8486466157489772093634) (lf 1098989367538040865) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175112397) (lf 9076707904856236048426) (lf 16175112397) (lf 16175112397)) (lf 3277173))) (node (node (node (lf 7231862348606289805445) (lf 8855121781696298680336) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11879702699) (lf 9372026963314640552008) (lf 11879702699) (lf 11879702699)) (node (lf 14966972559) (lf 107761535320076) (lf 14966972559) (lf 14966972559)) (lf 113643749955258445950812216)) (node (node (lf 7526974222789667537028) (lf 9297861658262689251352) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12416639145) (lf 1125976880844120076) (lf 12416639145) (lf 12416639145)) (node (lf 1777753) (lf 13288767558) (lf 1777753) (lf 1777753)) (lf 2105593)) (node (node (lf 5838725145) (lf 7379472335485979164702) (lf 5838725145) (lf 5838725145)) (node (lf 2105535) (lf 1157532867380150308) (lf 2105535) (lf 2105535)) (node (lf 729169) (lf 111063962566726) (lf 729169) (lf 729169)) (lf 3522881)) (node (node (lf 1035927981531652230) (lf 7822230229749414133804) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912455614601) (lf 76974940848136) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175128751) (lf 9224480030123436720196) (lf 16175128751) (lf 16175128751)) (lf 3277179))) (node (node (node (lf 92918464454791) (lf 6420178585559972954128) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288670225) (lf 9372081009808703979598) (lf 3288670225) (lf 3288670225)) (node (lf 14027432081) (lf 9224254819355742208012) (lf 14027432081) (lf 14027432081)) (lf 69827243696219)) (node (node (lf 113809185431691) (lf 7379454317788934766616) (lf 113809185431691) (lf 113809185431691)) (node (lf 12819325099) (lf 1319060) (lf 12819325099) (lf 12819325099)) (node (lf 67626341195851) (lf 1125991176240840742) (lf 67626341195851) (lf 67626341195851)) (lf 3244301)) (node (node (lf 121506572181645) (lf 9297996769550045495326) (lf 121506572181645) (lf 121506572181645)) (node (lf 1613893) (lf 909818394999078950) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 7453232293481722200100) (lf 2105553) (lf 2105553)) (lf 3342667)) (node (node (lf 828759099802173604) (lf 7600959373956556062766) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 120410416455883) (lf 1125981279830884360) (lf 120410416455883) (lf 120410416455883)) (lf 1974449) (lf 878296495001272336))) (node (node (node (lf 7379454313395251101828) (lf 7379481334988652527632) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1523892) (lf 630578716837249032) (lf 1523892) (lf 1523892)) (node (lf 121510330785989) (lf 1098959682469265422) (lf 121510330785989) (lf 121510330785989)) (lf 139654822838458)) (node (node (lf 7600842271574514024582) (lf 6198817663272125448220) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 12685058221) (lf 11140382753) (lf 12685058221) (lf 12685058221)) (node (lf 8389369941) (lf 135254024290422) (lf 8389369941) (lf 8389369941)) (lf 3178789)) (node (node (lf 270353) (lf 9150404808059149271080) (lf 270353) (lf 270353)) (node (lf 8412634141899923931268) (lf 1157560355573907498) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892551) (lf 9076563787469136674854) (lf 1892551) (lf 1892551)) (lf 3228003)) (node (node (lf 837765199746654346) (lf 9150666024534118629430) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14027432139) (lf 9076536749378697986056) (lf 14027432139) (lf 14027432139)) (lf 139104933028021) (lf 900827138461597726)))) (node (node (node (node (lf 1597579) (lf 1144052856904466556) (lf 1597579) (lf 1597579)) (node (lf 11879686309) (lf 9298276008120105762874) (lf 11879686309) (lf 11879686309)) (node (lf 114912858300615) (lf 945833996468731916) (lf 114912858300615) (lf 114912858300615)) (lf 140204444672183)) (node (node (lf 112709673787531) (lf 6198808653873847435288) (lf 112709673787531) (lf 112709673787531)) (node (lf 7986470967) (lf 9395511308) (lf 7986470967) (lf 7986470967)) (node (lf 119311441748167) (lf 9076689875064563744782) (lf 119311441748167) (lf 119311441748167)) (lf 140204578889919)) (node (node (lf 117110136316053) (lf 8855337961075482624028) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325167) (lf 16375513121) (lf 17114325167) (lf 17114325167)) (node (lf 14967070927) (lf 108863060230186) (lf 14967070927) (lf 14967070927)) (lf 3457325)) (node (node (lf 1368103) (lf 9150548923247225389096) (lf 1368103) (lf 1368103)) (node (lf 8486466157489704943750) (lf 1126010965704917025) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16174915757) (lf 9076897056040585953322) (lf 16174915757) (lf 16174915757)) (lf 3228023))) (node (node (node (lf 11208351879) (lf 6198808649475800924176) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 8043708269816829296716) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436465169) (lf 134149814779916) (lf 5436465169) (lf 5436465169)) (lf 1153058410315055288)) (node (node (lf 7527046286980976582788) (lf 6420178589958019465240) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12416622745) (lf 738678859104550926) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 16509993078) (lf 14564384981) (lf 14564384981)) (lf 3318163)) (node (node (lf 712759) (lf 7527055295275178770462) (lf 712759) (lf 712759)) (node (lf 2105533) (lf 1157536165915082788) (lf 2105533) (lf 2105533)) (node (lf 1827037) (lf 137452242026566) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 2751782921) (lf 8043708252224643252268) (lf 2751782921) (lf 2751782921)) (node (lf 7969930299079227113608) (lf 7453115184498247565320) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 17114652879) (lf 9224281872839343685702) (lf 17114652879) (lf 17114652879)) (lf 3441021))) (node (node (node (lf 110512261111943) (lf 7526983229984559317008) (lf 110512261111943) (lf 110512261111943)) (node (lf 11879702697) (lf 9372026971011221946454) (lf 11879702697) (lf 11879702697)) (node (lf 120410953392339) (lf 945866981818056716) (lf 120410953392339) (lf 120410953392339)) (lf 69827243499579)) (node (node (lf 113810124972175) (lf 7527091320773662916632) (lf 113810124972175) (lf 113810124972175)) (node (lf 1126004373065261226) (lf 141298385453094) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 138003542139083) (lf 115460130635818) (lf 138003542139083) (lf 138003542139083)) (lf 3408145)) (node (node (lf 990895282853224596) (lf 9150485867354883948574) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 178125984563269) (lf 1157559255793827878) (lf 178125984563269) (lf 178125984563269)) (node (lf 23757471850) (lf 9224137738959569895460) (lf 23757471850) (lf 23757471850)) (lf 3391829)) (node (node (lf 828759099802157192) (lf 9372026949020989390894) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 981897982156300482) (lf 107761266884616) (lf 981897982156300482) (lf 981897982156300482)) (lf 8255365235) (lf 878287699444989976))) (node (node (node (lf 9597722763) (lf 8043618164838932889616) (lf 9597722763) (lf 9597722763)) (node (lf 11363716799950966136868) (lf 88520619261960) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 117112149942421) (lf 107761669537806) (lf 117112149942421) (lf 117112149942421)) (lf 14020102025499227619388)) (node (node (lf 82209907429036952849072136) (lf 7600770212876601507868) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16980091053) (lf 11408850977) (lf 16980091053) (lf 16980091053)) (node (lf 14832853205) (lf 107763145932836) (lf 14832853205) (lf 14832853205)) (lf 3326245)) (node (node (lf 1319057) (lf 8855274917277769089064) (lf 1319057) (lf 1319057)) (node (lf 47834058006599) (lf 115461874810913) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 9224480013630762303526) (lf 15503777959) (lf 15503777959)) (lf 3178857)) (node (node (lf 102266259726474) (lf 8855337977568157040698) (lf 102266259726474) (lf 102266259726474)) (node (lf 112713566560397) (lf 9224119709167897591816) (lf 112713566560397) (lf 112713566560397)) (lf 1135043461982748884) (lf 981891931754414110)))) (node (node (node (node (lf 11074084997) (lf 6346364587667236257808) (lf 11074084997) (lf 11074084997)) (node (lf 11611185293) (lf 9371864833728054919240) (lf 11611185293) (lf 11611185293)) (node (lf 14027448463) (lf 747678911399510028) (lf 14027448463) (lf 14027448463)) (lf 135805189939383)) (node (node (lf 86321394720901) (lf 6862891440528599253016) (lf 86321394720901) (lf 86321394720901)) (node (lf 12819292327) (lf 882794047046451212) (lf 12819292327) (lf 12819292327)) (node (lf 135804653068499) (lf 1126015365093998606) (lf 135804653068499) (lf 135804653068499)) (lf 9445881521099733975230)) (node (node (lf 954848893111279748) (lf 9372026939125384740892) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 499745) (lf 16510099574) (lf 499745) (lf 499745)) (node (lf 17114587351) (lf 135251339690026) (lf 17114587351) (lf 17114587351)) (lf 3473717)) (node (node (lf 100617059377319) (lf 9371927866530652176424) (lf 100617059377319) (lf 100617059377319)) (node (lf 40136939708425) (lf 137453047332897) (lf 40136939708425) (lf 40136939708425)) (node (lf 16980222125) (lf 9076689904751377694788) (lf 16980222125) (lf 16980222125)) (lf 3342711))) (node (node (node (lf 1122313) (lf 7600761199080276983824) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 9372026965513663807564) (lf 11745452175) (lf 11745452175)) (node (lf 5436416017) (lf 9002758782482003574796) (lf 5436416017) (lf 5436416017)) (lf 69827377979499)) (node (node (lf 43433863553039) (lf 7526983234382605828120) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 891801246435426318) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 882795696850763812) (lf 14564368585) (lf 14564368585)) (lf 3482023)) (node (node (lf 101715094446217) (lf 7822230222052832739358) (lf 101715094446217) (lf 101715094446217)) (node (lf 1450145) (lf 1157559255659610148) (lf 1450145) (lf 1450145)) (node (lf 1826977) (lf 137452510462026) (lf 1826977) (lf 1826977)) (lf 3227975)) (node (node (lf 97318121824421) (lf 9298276000423524368428) (lf 97318121824421) (lf 97318121824421)) (node (lf 972891882211803272) (lf 9224002615577585745928) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139654084739278) (lf 1098993771356258378) (lf 139654084739278) (lf 139654084739278)) (lf 3383707))) (node (node (node (lf 110511187370117) (lf 9297870661063897497616) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879686289) (lf 9298276025712291807322) (lf 11879686289) (lf 11879686289)) (node (lf 119861130453186) (lf 9076897039547911536652) (lf 119861130453186) (lf 119861130453186)) (lf 140204713140443)) (node (node (lf 113811198697611) (lf 8855274908481676066840) (lf 113811198697611) (lf 113811198697611)) (node (lf 8389107765) (lf 14094180500) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855819) (lf 1126007668915257412) (lf 138003407855819) (lf 138003407855819)) (lf 3408153)) (node (node (lf 104464343359630) (lf 9372080983420424912926) (lf 104464343359630) (lf 104464343359630)) (node (lf 125907840344261) (lf 1157532867782803498) (lf 125907840344261) (lf 125907840344261)) (node (lf 15436906690) (lf 945866983428669476) (lf 15436906690) (lf 15436906690)) (lf 3318163)) (node (node (lf 1342104577880981547) (lf 9372026952319524274228) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 981897982089117834) (lf 134149546344456) (lf 981897982089117834) (lf 981897982089117834)) (lf 64329148440629) (lf 900827138327379996))) (node (node (node (lf 13624270987) (lf 7896107262643771342864) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 1157515273314795528) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771093) (lf 135249460641806) (lf 134704738771093) (lf 134704738771093)) (lf 16980599029)) (node (node (lf 114908697059469) (lf 9371657643955939688476) (lf 114908697059469) (lf 114908697059469)) (node (lf 4228341791) (lf 13154656324) (lf 4228341791) (lf 4228341791)) (node (lf 14832804045) (lf 134151425392676) (lf 14832804045) (lf 14832804045)) (lf 3260711)) (node (node (lf 160531650773029) (lf 7600959370658021179432) (lf 160531650773029) (lf 160531650773029)) (node (lf 179226167328839) (lf 909835987185123398) (lf 179226167328839) (lf 179226167328839)) (node (lf 8120770601) (lf 9002893906963499352106) (lf 8120770601) (lf 8120770601)) (lf 3342697)) (node (node (lf 24741897609229) (lf 8043708259921224646714) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432133) (lf 7305793433487435923464) (lf 14027432133) (lf 14027432133)) (lf 1135041811574325428) (lf 1144021519950659638)))) (node (node (node (node (lf 13221601413) (lf 7526956208386795044880) (lf 13221601413) (lf 13221601413)) (node (lf 25841409253391) (lf 9150548940839411433544) (lf 25841409253391) (lf 25841409253391)) (node (lf 14966972619) (lf 1098959682335047692) (lf 14966972619) (lf 14966972619)) (lf 1144050110474928310)) (node (node (lf 112711552868493) (lf 7895909108658213191704) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639543) (lf 115458116427788) (lf 8120639543) (lf 8120639543)) (node (lf 1108007568621101266) (lf 11007066148) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056889)) (node (node (lf 253977) (lf 7527028273677414498334) (lf 253977) (lf 253977)) (node (lf 1564861) (lf 747687708901818404) (lf 1564861) (lf 1564861)) (node (lf 17114587295) (lf 14094467140) (lf 17114587295) (lf 17114587295)) (lf 3375425)) (node (node (lf 127005875364007) (lf 9372062974519473537064) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899512329) (lf 1157562559563251828) (lf 4899512329) (lf 4899512329)) (node (lf 138554572898476) (lf 1108000970208362564) (lf 138554572898476) (lf 138554572898476)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 9150287701274697891856) (lf 40134926082057) (lf 40134926082057)) (node (lf 3288719377) (lf 9371927887421373104206) (lf 3288719377) (lf 3288719377)) (node (lf 16174948559) (lf 7305793435686459179020) (lf 16174948559) (lf 16174948559)) (lf 68727732068411)) (node (node (lf 1216014783430656015) (lf 9150296712871999160344) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1414197357364871227) (lf 1157559254183215118) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 14564270233) (lf 765703206050545702) (lf 14564270233) (lf 14564270233)) (lf 3211529)) (node (node (lf 1286173) (lf 7527109338470707314718) (lf 1286173) (lf 1286173)) (node (lf 1614019) (lf 765703206922960934) (lf 1614019) (lf 1614019)) (node (lf 1810593) (lf 135256305746036) (lf 1810593) (lf 1810593)) (lf 3162443)) (node (node (lf 101716168335497) (lf 8855274920576303972398) (lf 101716168335497) (lf 101716168335497)) (node (lf 1486237360290627659) (lf 765693309640589320) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139653413453998) (lf 1108019662845558900) (lf 139653413453998) (lf 139653413453998)) (lf 878285499884830736))) (node (node (node (lf 110512261177481) (lf 7895963147455695224848) (lf 110512261177481) (lf 110512261177481)) (node (lf 16174686353) (lf 9372063014101892137072) (lf 16174686353) (lf 16174686353)) (node (lf 12544308438262711230532) (lf 765693310043242510) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 139654890217690)) (node (node (lf 7600770206283894702214) (lf 9371873814539030609944) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12685107381) (lf 141303754162294) (lf 12685107381) (lf 12685107381)) (node (lf 1126020867820241098) (lf 1126008768426885190) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3391773)) (node (node (lf 1318945) (lf 7379508369780556333096) (lf 1318945) (lf 1318945)) (node (lf 117111747289221) (lf 115460129767457) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443547845) (lf 1098993768806121508) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 102816082665643) (lf 9150485880549023481910) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 7231862342004387381256) (lf 42336231399437) (lf 42336231399437)) (lf 68727329169461) (lf 878296495940796446))) (node (node (node (lf 24740957921293) (lf 9150503874056812068880) (lf 24740957921293) (lf 24740957921293)) (node (lf 16443154597) (lf 1157532865501102088) (lf 16443154597) (lf 16443154597)) (node (lf 8117540287063797563540) (lf 7231889366900686536718) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16980549821)) (node (node (lf 114908697043081) (lf 7895963154052764991516) (lf 114908697043081) (lf 114908697043081)) (node (lf 8523341855) (lf 17248600134) (lf 8523341855) (lf 8523341855)) (node (lf 14832738461) (lf 107763280150566) (lf 14832738461) (lf 14832738461)) (lf 3424553)) (node (node (lf 125905692598437) (lf 9150485872852442087464) (lf 125905692598437) (lf 125905692598437)) (node (lf 118210990497927) (lf 1126008766681628705) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255266891) (lf 945864784808034346) (lf 8255266891) (lf 8255266891)) (lf 3457393)) (node (node (lf 97318390292645) (lf 8855401027962940342330) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758931085) (lf 945866981549621256) (lf 13758931085) (lf 13758931085)) (lf 69827109511255) (lf 1080973874818842696))))) (node (node (node (node (node (lf 1597573) (lf 1144031966183538774) (lf 1597573) (lf 1597573)) (node (lf 12684992683) (lf 9150666026733141884986) (lf 12684992683) (lf 12684992683)) (node (lf 43435743043599) (lf 9224470989938833129480) (lf 43435743043599) (lf 43435743043599)) (lf 13798732086666477846582)) (node (node (lf 1207006484530069517) (lf 9372026932528314974224) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 9002857885867424645268) (lf 115457847992328) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 7986683991) (lf 9076680867865308987406) (lf 7986683991) (lf 7986683991)) (lf 14093889002893577273406)) (node (node (lf 99516339658901) (lf 7822257242551085383708) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292335) (lf 1720481) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 135251071254566) (lf 6375989279) (lf 6375989279)) (lf 3326251)) (node (node (lf 1026915284316102788) (lf 9298086847040151207976) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 7896134315035445444742) (lf 1098989370558283850) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175112365) (lf 1098993769208774698) (lf 16175112365) (lf 16175112365)) (lf 3309941))) (node (node (node (lf 9597689991) (lf 9150269686876188377104) (lf 9597689991) (lf 9597689991)) (node (lf 11879702695) (lf 9298276015816687157320) (lf 11879702695) (lf 11879702695)) (node (lf 8191291231262545068174) (lf 108861046964236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 136905641107641)) (node (node (lf 7527046280383705464964) (lf 9371648634557661675544) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416639129) (lf 1157562552583929868) (lf 12416639129) (lf 12416639129)) (node (lf 5973401685) (lf 13557203018) (lf 5973401685) (lf 5973401685)) (lf 2105585)) (node (node (lf 5838921753) (lf 7527046288075924013086) (lf 5838921753) (lf 5838921753)) (node (lf 1548473) (lf 891802896977936420) (lf 1548473) (lf 1548473)) (node (lf 729121) (lf 14094483526) (lf 729121) (lf 729121)) (lf 3178821)) (node (node (lf 1384489) (lf 9150395803058917769260) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 6124949611188743929864) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114734799) (lf 945866985710370886) (lf 17114734799) (lf 17114734799)) (lf 3375485))) (node (node (node (lf 110510650499207) (lf 6641539514444890226704) (lf 110510650499207) (lf 110510650499207)) (node (lf 7583703081) (lf 9372026969911710318676) (lf 7583703081) (lf 7583703081)) (node (lf 16174948553) (lf 945864782794768396) (lf 16174948553) (lf 16174948553)) (lf 69827243696187)) (node (node (lf 96216999387271) (lf 7895963151853741735960) (lf 96216999387271) (lf 96216999387271)) (node (lf 16845889723) (lf 2105492) (lf 16845889723) (lf 16845889723)) (node (lf 1558312547588472923) (lf 882798995385647146) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 3211535)) (node (node (lf 121508719730837) (lf 9371783745845017919518) (lf 121508719730837) (lf 121508719730837)) (node (lf 46734412161093) (lf 1157536166049300518) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 7231889378995314442276) (lf 1712289) (lf 1712289)) (lf 3457357)) (node (node (lf 792726454291169416) (lf 8855337970971087274030) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 113813212455051) (lf 90169080578056) (lf 113813212455051) (lf 113813212455051)) (lf 16174948529) (lf 878300893047848976))) (node (node (node (lf 7379454317793297612932) (lf 7527055287578597376016) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1523894) (lf 630578723279699976) (lf 1523894) (lf 1523894)) (node (lf 134705007206611) (lf 1125981280233537550) (lf 134705007206611) (lf 134705007206611)) (lf 2072701)) (node (node (lf 9346855575561) (lf 6346391615862070296604) (lf 9346855575561) (lf 9346855575561)) (node (lf 12685058205) (lf 11141390374) (lf 12685058205) (lf 12685058205)) (node (lf 6241820701) (lf 137453047545978) (lf 6241820701) (lf 6241820701)) (lf 3195173)) (node (node (lf 1319071) (lf 9371765736944066543656) (lf 1319071) (lf 1319071)) (node (lf 8412670170696942895236) (lf 1157562554597195818) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892519) (lf 9076680881059448520742) (lf 1892519) (lf 1892519)) (lf 3260771)) (node (node (lf 102266259734699) (lf 9372026953419035902006) (lf 102266259734699) (lf 102266259734699)) (node (lf 114912724082829) (lf 7231871349203642138632) (lf 114912724082829) (lf 114912724082829)) (lf 136905641205941) (lf 918841536971112478)))) (node (node (node (node (lf 106661890015364) (lf 5756068777307456864272) (lf 106661890015364) (lf 106661890015364)) (node (lf 11879686285) (lf 9372062984415078187066) (lf 11879686285) (lf 11879686285)) (node (lf 14027448523) (lf 9076437672385918910476) (lf 14027448523) (lf 14027448523)) (lf 136905775308983)) (node (node (lf 95118293049483) (lf 6346382606463792283672) (lf 95118293049483) (lf 95118293049483)) (node (lf 7986405415) (lf 10805673996) (lf 7986405415) (lf 7986405415)) (node (lf 135804250415315) (lf 9224263827654508593166) (lf 135804250415315) (lf 135804250415315)) (lf 17114816735)) (node (node (lf 117110136348821) (lf 9298059818845317169180) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325151) (lf 16375881844) (lf 17114325151) (lf 17114325151)) (node (lf 17114587355) (lf 111062083518506) (lf 17114587355) (lf 17114587355)) (lf 3457327)) (node (node (lf 161631296618535) (lf 9298122875837170237480) (lf 161631296618535) (lf 161631296618535)) (node (lf 1646665) (lf 1157562556744679498) (lf 1646665) (lf 1646665)) (node (lf 16980418765) (lf 9224471008630530801706) (lf 16980418765) (lf 16980418765)) (lf 3252619))) (node (node (node (lf 13355835527) (lf 6420169578360718196752) (lf 13355835527) (lf 13355835527)) (node (lf 11745452199) (lf 9371900864724097204300) (lf 11745452199) (lf 11745452199)) (node (lf 5436448841) (lf 135249326424076) (lf 5436448841) (lf 5436448841)) (lf 1153058410180837560)) (node (node (lf 1171471) (lf 6641539518842936737816) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 747686058359308302) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 16778428538) (lf 14564384969) (lf 14564384969)) (lf 3350935)) (node (node (lf 5838921759) (lf 7822203200455068467230) (lf 5838921759) (lf 5838921759)) (node (lf 1515697) (lf 115459727065121) (lf 1515697) (lf 1515697)) (node (lf 1827033) (lf 14094516298) (lf 1827033) (lf 1827033)) (lf 3342661)) (node (node (lf 3288670245) (lf 9150539918246993887276) (lf 3288670245) (lf 3288670245)) (node (lf 936859236700815496) (lf 945832896688652296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114652847) (lf 1098993771087822918) (lf 17114652847) (lf 17114652847)) (lf 3473789))) (node (node (node (lf 84122371432581) (lf 7822131135164449013776) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879702673) (lf 9372081014206750490710) (lf 11879702673) (lf 11879702673)) (node (lf 981902380739748034) (lf 1098993767195508748) (lf 981902380739748034) (lf 981902380739748034)) (lf 67627683373115)) (node (node (lf 113811198713999) (lf 9371765728147973521432) (lf 113811198713999) (lf 113811198713999)) (node (lf 4094124061) (lf 111060607123489) (lf 4094124061) (lf 4094124061)) (node (lf 122610245066955) (lf 1125993375264096298) (lf 122610245066955) (lf 122610245066955)) (lf 3440913)) (node (node (lf 990895282853224588) (lf 7600977379558972555294) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 178126521434181) (lf 1157560355305472038) (lf 178126521434181) (lf 178126521434181)) (node (lf 1892581) (lf 7453367401470543560740) (lf 1892581) (lf 1892581)) (lf 3424597)) (node (node (lf 1400875) (lf 9372080992216517935150) (lf 1400875) (lf 1400875)) (node (lf 8043708269824413548682) (lf 108860778528776) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2007157) (lf 878288798956634136))) (node (node (node (lf 11476770955) (lf 9297996761853464100880) (lf 11476770955) (lf 11476770955)) (node (lf 12416622757) (lf 10805641224) (lf 12416622757) (lf 12416622757)) (node (lf 134704470319253) (lf 108861181181966) (lf 134704470319253) (lf 134704470319253)) (lf 114852675792889672658288700)) (node (node (lf 82209907429036952849055752) (lf 7895918118056491204636) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16980091037) (lf 11409825834) (lf 16980091037) (lf 16980091037)) (node (lf 14832853197) (lf 108862657576996) (lf 14832853197) (lf 14832853197)) (lf 3162407)) (node (node (lf 1351717) (lf 9150422822457658785832) (lf 1351717) (lf 1351717)) (node (lf 1468220762757857351) (lf 1157559257807093828) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8121098313) (lf 7305793452179133595690) (lf 8121098313) (lf 8121098313)) (lf 3211625)) (node (node (lf 1417261) (lf 9150485882748046737466) (lf 1417261) (lf 1417261)) (node (lf 14832738507) (lf 7231889363602151653384) (lf 14832738507) (lf 14832738507)) (lf 1135043461982748852) (lf 900827139132686376)))) (node (node (node (node (lf 13221568645) (lf 6420151563962208682000) (lf 13221568645) (lf 13221568645)) (node (lf 12684992653) (lf 8855365006862502707272) (lf 12684992653) (lf 12684992653)) (node (lf 122609439695047) (lf 882786900220870668) (lf 122609439695047) (lf 122609439695047)) (lf 1144050661371723990)) (node (node (lf 95117487743109) (lf 7379400274593406222360) (lf 95117487743109) (lf 95117487743109)) (node (lf 16577454263) (lf 1157532865769537548) (lf 16577454263) (lf 16577454263)) (node (lf 135804116164807) (lf 9076897040647423164430) (lf 135804116164807) (lf 135804116164807)) (lf 2105473)) (node (node (lf 954862087519273109) (lf 9372080982320913285148) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 466977) (lf 17248993398) (lf 466977) (lf 466977)) (node (lf 14967038111) (lf 137450362978346) (lf 14967038111) (lf 14967038111)) (lf 3506485)) (node (node (lf 96218610196615) (lf 9298239969427482083368) (lf 96218610196615) (lf 96218610196615)) (node (lf 4899528713) (lf 141304023105658) (lf 4899528713) (lf 4899528713)) (node (lf 138554573095116) (lf 9224263857341322543172) (lf 138554573095116) (lf 138554573095116)) (lf 3408249))) (node (node (node (lf 22541666230281) (lf 7822122127965194256400) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819226791) (lf 9372062994310682837068) (lf 12819226791) (lf 12819226791)) (node (lf 7583965201) (lf 9076545758776975998988) (lf 7583965201) (lf 7583965201)) (lf 69827377979483)) (node (node (lf 43433863667727) (lf 7600770210677578252312) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 1157533965415399438) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 909817294615035940) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 972878685320454292) (lf 7379517371482252951582) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 2105521) (lf 1107975679092113444) (lf 2105521) (lf 2105521)) (node (lf 1810649) (lf 16376283252) (lf 1810649) (lf 1810649)) (lf 3260743)) (node (node (lf 101716168335525) (lf 9372080991117006307372) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 9933225992) (lf 1663051) (lf 1663051)) (node (lf 139654084739246) (lf 1108000970611015754) (lf 139654084739246) (lf 139654084739246)) (lf 3408255))) (node (node (node (lf 110512261111941) (lf 7379454313390888255504) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686381) (lf 9372063002007264231514) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 9224470992137856385036) (lf 1744981) (lf 1744981)) (lf 140204713140411)) (node (node (lf 113811198697607) (lf 9150422813661565763608) (lf 113811198697607) (lf 113811198697607)) (node (lf 4094009373) (lf 17248698516) (lf 4094009373) (lf 4094009373)) (node (lf 999920078253867210) (lf 115462009684038) (lf 999920078253867210) (lf 999920078253867210)) (lf 3424537)) (node (node (lf 122058542678175) (lf 8043555127638289121320) (lf 122058542678175) (lf 122058542678175)) (node (lf 112713432342661) (lf 891806195512819754) (lf 112713432342661) (lf 112713432342661)) (node (lf 2007269) (lf 9002920925262728740900) (lf 2007269) (lf 2007269)) (lf 3408225)) (node (node (lf 1342130966160048171) (lf 9372080995515052818484) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 1679437) (lf 135249057988616) (lf 1679437) (lf 1679437)) (lf 68727597867093) (lf 927848736091652124))) (node (node (node (lf 13624500363) (lf 8855337954478412857360) (lf 13624500363) (lf 13624500363)) (node (lf 12685058197) (lf 747686057956655112) (lf 12685058197) (lf 12685058197)) (node (lf 134705007206597) (lf 137448483930126) (lf 134705007206597) (lf 134705007206597)) (lf 139105067245757)) (node (node (lf 97316511015049) (lf 7379454319987958022172) (lf 97316511015049) (lf 97316511015049)) (node (lf 4228309023) (lf 17248583748) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 135250937036836) (lf 16980353237) (lf 16980353237)) (lf 3309863)) (node (node (lf 160532187643941) (lf 7896107275837910876200) (lf 160532187643941) (lf 160532187643941)) (node (lf 118211393167559) (lf 115462009045025) (lf 118211393167559) (lf 118211393167559)) (node (lf 197920146980904) (lf 9076680883258471776298) (lf 197920146980904) (lf 197920146980904)) (lf 3285391)) (node (node (lf 90671650296583557193433100) (lf 8855364999165921312826) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 945863683014688776) (lf 114912724033677) (lf 114912724033677)) (lf 2023543) (lf 1144021520219095098)))) (node (node (node (node (lf 11074183301) (lf 7600743184681767469072) (lf 11074183301) (lf 11074183301)) (node (lf 11142112670088899641358) (lf 9150566955237920948296) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 13893197967) (lf 1125981280099319820) (lf 13893197967) (lf 13893197967)) (lf 2039929)) (node (node (lf 112711552835717) (lf 8043483061248158040088) (lf 112711552835717) (lf 112711552835717)) (node (lf 8120639529) (lf 115458117214220) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068102) (lf 11141283878) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1056881)) (node (node (lf 450585) (lf 7822176178857304195102) (lf 450585) (lf 450585)) (node (lf 1564857) (lf 765702107411333156) (lf 1564857) (lf 1564857)) (node (lf 778273) (lf 134153572876356) (lf 778273) (lf 778273)) (lf 3408193)) (node (node (lf 1035927981531660455) (lf 9372080988917983051816) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912455614661) (lf 1126035157578367094) (lf 114912455614661) (lf 114912455614661)) (node (lf 138553767592108) (lf 1126015368717877316) (lf 138553767592108) (lf 138553767592108)) (lf 3187075))) (node (node (node (lf 1188989886728896521) (lf 9371648630159615164432) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7583703087) (lf 9150666037728258162766) (lf 7583703087) (lf 7583703087)) (node (lf 14027448465) (lf 945863683283124236) (lf 14027448465) (lf 14027448465)) (lf 68727732002907)) (node (node (lf 1216014783430770703) (lf 9297870665461944008728) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12685107371) (lf 1157560353694859278) (lf 12685107371) (lf 12685107371)) (node (lf 16711884953) (lf 882796796362391590) (lf 16711884953) (lf 16711884953)) (lf 3293449)) (node (node (lf 1279072875734892573) (lf 7822257243650597011486) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 1630403) (lf 1157518573862993958) (lf 1630403) (lf 1630403)) (node (lf 1777873) (lf 137455329034356) (lf 1777873) (lf 1777873)) (lf 3195211)) (node (node (lf 97318121808009) (lf 9150422825756193669166) (lf 97318121808009) (lf 97318121808009)) (node (lf 1486246156383649867) (lf 882786899952435208) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1974385) (lf 1126034061355073652) (lf 1974385) (lf 1974385)) (lf 878287698908119056))) (node (node (node (lf 110512261243017) (lf 9297915697060171284496) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550856885) (lf 9372081028500401651824) (lf 12550856885) (lf 12550856885)) (node (lf 119311307530437) (lf 882786900355088398) (lf 119311307530437) (lf 119311307530437)) (lf 139654890217658)) (node (node (lf 7600842263877932630150) (lf 9298140881439586730008) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12685107373) (lf 11006148641) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868874) (lf 1098989369685868618) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3490077)) (node (node (lf 270367) (lf 7379517376979811090472) (lf 270367) (lf 270367)) (node (lf 125908377182341) (lf 115460130480170) (lf 125908377182341) (lf 125908377182341)) (node (lf 16443547813) (lf 1108000968060878884) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 96218878664843) (lf 9371846809433940754486) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132458639373) (lf 7305649318299359805448) (lf 51132458639373) (lf 51132458639373)) (lf 13724936103172250681428) (lf 878297595452440606))) (node (node (node (lf 42333143965709) (lf 8043708236831480463376) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443154581) (lf 891801246032773128) (lf 16443154581) (lf 16443154581)) (node (lf 9003002018649834406036) (lf 7305676343195658960910) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 9445872513900345000124)) (node (node (lf 7674566190327676371080) (lf 9297915703657241051164) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325111) (lf 13556596769) (lf 12819325111) (lf 12819325111)) (node (lf 16980353181) (lf 108862791794726) (lf 16980353181) (lf 16980353181)) (lf 3162411)) (node (node (lf 99517413499013) (lf 9298059825442386935848) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023109831) (lf 1126008769299300422) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266859) (lf 9076689890457726533674) (lf 8255266859) (lf 8255266859)) (lf 3482023)) (node (node (lf 11879686315) (lf 8855419042361449857082) (lf 11879686315) (lf 11879686315)) (node (lf 14832738445) (lf 1098993766927073288) (lf 14832738445) (lf 14832738445)) (lf 66528440148023) (lf 954875284275494988))))) (node (node (node (node (node (lf 1138823) (lf 1144034165206794330) (lf 1138823) (lf 1138823)) (node (lf 11611234445) (lf 9298239979323086733370) (lf 11611234445) (lf 11611234445)) (node (lf 12322848423588720623630) (lf 9224479997138087886856) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 13798705064518622036022)) (node (node (lf 86321394720907) (lf 9372080975723843518480) (lf 86321394720907) (lf 86321394720907)) (node (lf 1499191) (lf 1098966828892192776) (lf 1499191) (lf 1499191)) (node (lf 7986733143) (lf 9224254820455253835790) (lf 7986733143) (lf 7986733143)) (lf 14093889002893308837950)) (node (node (lf 117108525703317) (lf 9297996768450533867548) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819292319) (lf 1720449) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 137450094542886) (lf 8523603999) (lf 8523603999)) (lf 3391789)) (node (node (lf 1026919682362613892) (lf 9298113868637915480104) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486430125394151096454) (lf 1157559258209747018) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980517069) (lf 1108000968463532074) (lf 16980517069) (lf 16980517069)) (lf 3162487))) (node (node (node (lf 11208302727) (lf 9297843639466133225488) (lf 11208302727) (lf 11208302727)) (node (lf 11879702671) (lf 9372062992111659581512) (lf 11879702671) (lf 11879702671)) (node (lf 5436465229) (lf 111060070252556) (lf 5436465229) (lf 5436465229)) (lf 1153058410315284696)) (node (node (lf 7527046286980976582794) (lf 6198817661073102192664) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16711622839) (lf 10805690382) (lf 16711622839) (lf 16711622839)) (node (lf 5973385289) (lf 1720468) (lf 5973385289) (lf 5973385289)) (lf 3219847)) (node (node (lf 450591) (lf 7822194193255813709854) (lf 450591) (lf 450591)) (node (lf 1548465) (lf 1157533966891794468) (lf 1548465) (lf 1548465)) (node (lf 663585) (lf 134153707094086) (lf 663585) (lf 663585)) (lf 3195205)) (node (node (lf 22542605918217) (lf 9297969755648862617644) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502109321) (lf 7231754255613330292744) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114734767) (lf 9002920943954426413126) (lf 17114734767) (lf 17114734767)) (lf 3391869))) (node (node (node (lf 92919001325703) (lf 6862900443329807499280) (lf 92919001325703) (lf 92919001325703)) (node (lf 7583703057) (lf 9372081013107238862932) (lf 7583703057) (lf 7583703057)) (node (lf 14027399313) (lf 9002902897670079692812) (lf 14027399313) (lf 14027399313)) (lf 69827243630683)) (node (node (lf 113809185431687) (lf 6715389545532692463640) (lf 113809185431687) (lf 113809185431687)) (node (lf 138001528610987) (lf 90169885884449) (lf 138001528610987) (lf 138001528610987)) (node (lf 121510733439179) (lf 891806194640404522) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)) (node (node (lf 846764701413179532) (lf 7600959365160463040542) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1459212463857270853) (lf 141301338390566) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 7453250307880231714852) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3457359)) (node (node (lf 828755251310133384) (lf 9150485876150976970798) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 120410282221707) (lf 91268592222216) (lf 120410282221707) (lf 120410282221707)) (lf 7986913395) (lf 900827137522073616))) (node (node (node (lf 7379454317793767399558) (lf 9371765723749927010320) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482805) (lf 725157614459142152) (lf 1482805) (lf 1482805)) (node (lf 121510330785941) (lf 90169483231246) (lf 121510330785941) (lf 121510330785941)) (lf 68727732084797)) (node (node (lf 82209907356971112272592904) (lf 7379409283991684235292) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16980091061) (lf 11141128230) (lf 16980091061) (lf 16980091061)) (node (lf 8389369933) (lf 91270471270436) (lf 8389369933) (lf 8389369933)) (lf 3227941)) (node (node (lf 1319069) (lf 7379535391378320605224) (lf 1319069) (lf 1319069)) (node (lf 8412670172895966150788) (lf 1157533969039278148) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 9076897053841562697766) (lf 16577781959) (lf 16577781959)) (lf 3309923)) (node (node (lf 95669055742090) (lf 9372062982216054931510) (lf 95669055742090) (lf 95669055742090)) (node (lf 121509793849541) (lf 7305658325498614562824) (lf 121509793849541) (lf 121509793849541)) (lf 136905641074869) (lf 954870333990141982)))) (node (node (node (node (lf 9463472261) (lf 5829855753602429288464) (lf 9463472261) (lf 9463472261)) (node (lf 103915460010125) (lf 9372080998813587701818) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 9224011624975863758860) (lf 114912858300559) (lf 114912858300559)) (lf 140204310323415)) (node (node (lf 112710479093899) (lf 6420169582758764707864) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639143) (lf 765700456734605324) (lf 12416639143) (lf 12416639143)) (node (lf 135804250415303) (lf 1098993767329726478) (lf 135804250415303) (lf 135804250415303)) (lf 17114816703)) (node (node (lf 117110136283269) (lf 9150503880653881835548) (lf 117110136283269) (lf 117110136283269)) (node (lf 9371806279240076607646) (lf 16375619700) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14967070879) (lf 14094254122) (lf 14967070879) (lf 14967070879)) (lf 3506479)) (node (node (lf 161631833489447) (lf 9150566937645734903848) (lf 161631833489447) (lf 161631833489447)) (node (lf 48933166964805) (lf 134154512400417) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980418733) (lf 9224480015829785559082) (lf 16980418733) (lf 16980418733)) (lf 3277175))) (node (node (node (lf 13356032135) (lf 7379400270195359711248) (lf 13356032135) (lf 13356032135)) (node (lf 105015105904783) (lf 9298140910026889052236) (lf 105015105904783) (lf 105015105904783)) (node (lf 7583965261) (lf 137448349712396) (lf 7583965261) (lf 7583965261)) (lf 2056315)) (node (node (lf 25840603766799) (lf 6862900447727854010392) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 1157516373229092878) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 747687708029403172) (lf 16711885015) (lf 16711885015)) (lf 3416479)) (node (node (lf 1253401) (lf 7379508364282998194206) (lf 1253401) (lf 1253401)) (node (lf 1515681) (lf 1098968476816801825) (lf 1515681) (lf 1515681)) (node (lf 1827025) (lf 134153975529546) (lf 1827025) (lf 1827025)) (lf 3162439)) (node (node (lf 2751766537) (lf 9298113870836938735660) (lf 2751766537) (lf 2751766537)) (node (lf 972888033719779464) (lf 9002641686692668473352) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15503843503) (lf 1108000970342580294) (lf 15503843503) (lf 15503843503)) (lf 3506557))) (node (node (node (lf 110510650499205) (lf 8043492064049366286352) (lf 110510650499205) (lf 110510650499205)) (node (lf 16174686383) (lf 9298239996915272777818) (lf 16174686383) (lf 16174686383)) (node (lf 117661972979906) (lf 1108000966450266124) (lf 117661972979906) (lf 117661972979906)) (lf 67627146502203)) (node (node (lf 96217938911371) (lf 7600896311467144855576) (lf 96217938911371) (lf 96217938911371)) (node (lf 8389107771) (lf 141300801372234) (lf 8389107771) (lf 8389107771)) (node (lf 138003676356819) (lf 1098986071150985284) (lf 138003676356819) (lf 138003676356819)) (lf 3457297)) (node (node (lf 8117414157133615890572) (lf 9298140884738121613342) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 178126521466949) (lf 1125991177113255974) (lf 178126521466949) (lf 178126521466949)) (node (lf 1876163) (lf 945863684893736996) (lf 1876163) (lf 1876163)) (lf 3490133)) (node (node (lf 32438747504683) (lf 9371864822732938641460) (lf 32438747504683) (lf 32438747504683)) (node (lf 927853687049044106) (lf 111059801817096) (lf 927853687049044106) (lf 927853687049044106)) (lf 66528306159701) (lf 900827138058944536))) (node (node (node (lf 13624254603) (lf 9371783738148436525072) (lf 13624254603) (lf 13624254603)) (node (lf 12416622741) (lf 17248092168) (lf 12416622741) (lf 12416622741)) (node (lf 134704738771141) (lf 14094024718) (lf 134704738771141) (lf 134704738771141)) (lf 14020102025499227422780)) (node (node (lf 79724190736521) (lf 8855148809891132719132) (lf 79724190736521) (lf 79724190736521)) (node (lf 9298010295745849426076) (lf 17248370730) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353243) (lf 111061680865316) (lf 16980353243) (lf 16980353243)) (lf 3211559)) (node (node (lf 29140078370853) (lf 9297996775047603634216) (lf 29140078370853) (lf 29140078370853)) (node (lf 179225630408775) (lf 1157560357318737988) (lf 179225630408775) (lf 179225630408775)) (node (lf 8121098281) (lf 7453367404769078444074) (lf 8121098281) (lf 8121098281)) (lf 3260777)) (node (node (lf 26941055131685) (lf 8043699252721969889338) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 7305676339897124077576) (lf 121509793849485) (lf 121509793849485)) (lf 1135043461982617780) (lf 981891932425502760)))) (node (node (node (node (lf 10000375941) (lf 6641512492847125954576) (lf 10000375941) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 9150512912042392404040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 909808497985142796) (lf 13893198023) (lf 13893198023)) (lf 1144050661371723958)) (node (node (lf 95118293082253) (lf 7526974227183351070744) (lf 95118293082253) (lf 95118293082253)) (node (lf 16577388711) (lf 891801246301208588) (lf 16577388711) (lf 16577388711)) (node (lf 9076798002144061571270) (lf 9224470993237368012814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056895)) (node (node (lf 954862087250813060) (lf 6715371534432717832222) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 401441) (lf 16778535034) (lf 401441) (lf 401441)) (node (lf 17114587343) (lf 108864805060676) (lf 17114587343) (lf 17114587343)) (lf 3359035)) (node (node (lf 127004935774343) (lf 9372026945722454507560) (lf 127004935774343) (lf 127004935774343)) (node (lf 5436416069) (lf 1157560360539963508) (lf 5436416069) (lf 5436416069)) (node (lf 138554573095084) (lf 9224281871739832057924) (lf 138554573095084) (lf 138554573095084)) (lf 3424633))) (node (node (node (lf 40133852274697) (lf 7895909104260166680592) (lf 40133852274697) (lf 40133852274697)) (node (lf 11745419407) (lf 9372081008709192351820) (lf 11745419407) (lf 11745419407)) (node (lf 14027448525) (lf 7231889365801174908940) (lf 14027448525) (lf 14027448525)) (lf 69827377979451)) (node (node (lf 1215997190170869775) (lf 8043492068447412797464) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 67624059232299) (lf 1157536164438687758) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368537) (lf 115459727982628) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 972878685320454280) (lf 7527091324072197799966) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 2105505) (lf 1157560355171254308) (lf 2105505) (lf 2105505)) (node (lf 1810641) (lf 16510500982) (lf 1810641) (lf 1810641)) (lf 3293511)) (node (node (lf 92919941079177) (lf 7600896323561772761134) (lf 92919941079177) (lf 92919941079177)) (node (lf 50033081294923) (lf 738671711876317192) (lf 50033081294923) (lf 50033081294923)) (node (lf 131956832059566) (lf 1126015369120530506) (lf 131956832059566) (lf 131956832059566)) (lf 3473791))) (node (node (node (lf 92919001391241) (lf 7600815242275805528080) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879653521) (lf 9372081016405773746266) (lf 11879653521) (lf 11879653521)) (node (lf 1531274456747122756) (lf 9224479999337111142412) (lf 1531274456747122756) (lf 1531274456747122756)) (lf 139105067032763)) (node (node (lf 113811198828687) (lf 9371783742546483036184) (lf 113811198828687) (lf 113811198828687)) (node (lf 8389107757) (lf 141303619944564) (lf 8389107757) (lf 8389107757)) (node (lf 1126021967399051474) (lf 1098987170662613062) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3473689)) (node (node (lf 999903581619609742) (lf 7379481348182792060968) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 125908377215173) (lf 1157533967294447658) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876165) (lf 9076707901557701165092) (lf 1876165) (lf 1876165)) (lf 3440993)) (node (node (lf 1342130966965354539) (lf 7896107283534492270646) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 44535388921925) (lf 137448081276936) (lf 44535388921925) (lf 44535388921925)) (lf 68727597867061) (lf 963877533110681628))) (node (node (node (lf 909820592747806859) (lf 9150485859658302554128) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16443220149) (lf 1157516372826439688) (lf 16443220149) (lf 16443220149)) (node (lf 134704470204565) (lf 945846091231035406) (lf 134704470204565) (lf 134704470204565)) (lf 16980598973)) (node (node (lf 114908697059465) (lf 7600815248872875294748) (lf 114908697059465) (lf 114908697059465)) (node (lf 4228243487) (lf 13288128545) (lf 4228243487) (lf 4228243487)) (node (lf 14832803997) (lf 137449960325156) (lf 14832803997) (lf 14832803997)) (lf 3326247)) (node (node (lf 160532187676709) (lf 8043681228427855724584) (lf 160532187676709) (lf 160532187676709)) (node (lf 113812943986823) (lf 141301338652742) (lf 113812943986823) (lf 113812943986823)) (node (lf 197919609782312) (lf 9224254835848416624682) (lf 197919609782312) (lf 197919609782312)) (lf 3375473)) (node (node (lf 11068316686594672508964) (lf 9150512904345811009594) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 14027432077) (lf 945864782526332936) (lf 14027432077) (lf 14027432077)) (lf 66528440377431) (lf 927851487487967304)))) (node (node (node (node (lf 13221666949) (lf 7822104113566684741648) (lf 13221666949) (lf 13221666949)) (node (lf 97318524510375) (lf 9150666034429723279432) (lf 97318524510375) (lf 97318524510375)) (node (lf 14966972615) (lf 90169349013516) (lf 14966972615) (lf 14966972615)) (lf 8121147509)) (node (node (lf 112711552966797) (lf 8855139800492854706200) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120639513) (lf 1157559254048997388) (lf 8120639513) (lf 8120639513)) (node (lf 1108007568621101254) (lf 11409719338) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 2105599)) (node (node (lf 712729) (lf 7895963155152276619294) (lf 712729) (lf 712729)) (node (lf 1564849) (lf 882795691481792545) (lf 1564849) (lf 1564849)) (node (lf 761937) (lf 135253084520516) (lf 761937) (lf 761937)) (lf 3473729)) (node (node (lf 1035923583082487942) (lf 6862972516317008347180) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 119310502125765) (lf 1157562559697469558) (lf 119310502125765) (lf 119310502125765)) (node (lf 17114734823) (lf 9076897070334237114436) (lf 17114734823) (lf 17114734823)) (lf 3219847))) (node (node (node (lf 1188989886728962057) (lf 6198817656675055681552) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 3288703017) (lf 9372026966613175435342) (lf 3288703017) (lf 3288703017)) (node (lf 14027432137) (lf 9002893890470824935436) (lf 14027432137) (lf 14027432137)) (lf 68727732002875)) (node (node (lf 87420906365067) (lf 9371657641756916432920) (lf 87420906365067) (lf 87420906365067)) (node (lf 16845873339) (lf 1125988427059118094) (lf 16845873339) (lf 16845873339)) (node (lf 1794139) (lf 115459862200358) (lf 1794139) (lf 1794139)) (lf 3326217)) (node (node (lf 10478164998020239958028) (lf 8043618172535514284062) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1663171) (lf 882796790993436705) (lf 1663171) (lf 1663171)) (node (lf 2105561) (lf 137455463252086) (lf 2105561) (lf 2105561)) (lf 3244363)) (node (node (lf 101716168319113) (lf 9297996778346138517550) (lf 101716168319113) (lf 101716168319113)) (node (lf 1486246157188956235) (lf 115458654142472) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1657395039200477232) (lf 1126035160866701430) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 878288798419763216))) (node (node (node (lf 6198790635083801870468) (lf 6420241635954756255760) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12483739828) (lf 9372081032898448162936) (lf 12483739828) (lf 12483739828)) (node (lf 134704738771155) (lf 891794099609845774) (lf 134704738771155) (lf 134704738771155)) (lf 1144052860663316666)) (node (node (lf 7600842271574581174410) (lf 9372026936926361485336) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 12685107357) (lf 11007172644) (lf 12685107357) (lf 12685107357)) (node (lf 6241869853) (lf 1126010967450140746) (lf 6241869853) (lf 6241869853)) (lf 3359007)) (node (node (lf 270365) (lf 7896026211044618059816) (lf 270365) (lf 270365)) (node (lf 8412670172896167502018) (lf 141301338423338) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369543845) (lf 1126015366570393636) (lf 15369543845) (lf 15369543845)) (lf 3162467)) (node (node (lf 102815948431499) (lf 8855401025763917086774) (lf 102815948431499) (lf 102815948431499)) (node (lf 12249052440094493458444) (lf 7453223270889304653832) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13724936103172250681396) (lf 878300893987373086))) (node (node (node (lf 42334217707533) (lf 9371873810140984098832) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915996881045) (lf 1157533965012746248) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002018649834291348) (lf 945849389765967886) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 2089087)) (node (node (lf 7674638256168252850316) (lf 7527055294175667142684) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12819325103) (lf 13557309514) (lf 12819325103) (lf 12819325103)) (node (lf 8523604059) (lf 111061815083046) (lf 8523604059) (lf 8523604059)) (lf 3195179)) (node (node (lf 125906229502117) (lf 9371846801737359360040) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151111) (lf 1157562556476244038) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 9224263843047671382058) (lf 7181262891) (lf 7181262891)) (lf 3506545)) (node (node (lf 103915460059301) (lf 9150566947541339553850) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 1108000966181830664) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69826975260759) (lf 963882483530252364))))))
set_option maxRecDepth 524288 in
private def p26140 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b7a747ce8f0e993b0e061800c9d7b0cec75e4ec180ea003275fc08d00193af62ab8ebb803e0d9a3bdc1310ef604fa3c4c79f0f111c4638882689d731a8c34f85670c2d3ade1cd8a7a9d6b099c2f64eb380de0032752c27d1d49219e433834c9d6315cc4cb4eaf8aba061a4bfc56f12fd3ab6350869f0d46297c3528a5d0a8614fc1d98eab8ada28a2734c29904c1379e35286a30d3e296c4cb85731445373e1a58b6d90ce05d251ac0711bcd28ce007800c946337842a54a2d8a8614fc19a8331009639a2509c6a10d3e2776164865c939f152c6e783bc82ff28c44e782670d421a942cd81ed0d3e1a8c51a8a371466150c29f853916da1754516817f1cf615342ab84790c3e15b450983a91bde2dbc4ee8b3682ff1a844e786a50b3605fc73d4b6d939e1a84352859b0d3e1a8c51a8a3316da05fc2ca49cf8d421a9434f86a3146a28dc51989cf1d4a175c5b685591cf52db635086a50b3607b45998e7b0aae2db42b6856f1d530d2c753c86702e53a9635186a11d4715542f64a318aaa39ea3bdc6db0f521b4a359c6b30ef527c64f88641146129fe35286a10b2d29ee53d8a7e9d431a8c35085550bd53a7e109859694f70e4453d4e9d80860032063c3350662070c0e480131bcd031606280c70b713a6e00b800c9d330dc474bc34d1d2b37c43974e9387fe166a4f3c2d30ce11e9e3d487a68f2b11643a5879493cb25941a749dd868e259639686eb02ed233670a818e90cf1ba4395c7530e551fce2b5855280ab1a7c35289e50d46279c2b689dd0ade25943f986950a8614fc132826100aa155c1d9803300b6017443388cd02c6091c21a8e91853e12a43bcc1310daa1ac43bc85be80ab1a9435083350662165c2ca81790396012c02a800d03be024473147118e223a3e3cc87aa9d1b012c02a800c95b7187c56d4e8b86961c962a587251d131e743af4e878ab2165a742c55d1c0d3a0e2b085b29d03158c1c54e0387b6380a73fc5430a7e006c00783b29c5f00f437686b98f3a1ae237bc6f71c5e0dc273ec335064600bc01682389cf71a9435085949cf313c40a6438b867a0e2a73bc69f0b6939d6191853102ad1ec629487b108b52a560b382df05fa0ce24e1c33b0872142c73889c30a8e0f0c259836695272a4c54a83389ce70d4427983fe9ce313ac27683669cdb0f0c2124dd18a9637440ea49c3887239b42a34947928e02cc0588928928f251c05789c29cdf0cec1b2471b8e360c62736c39f08491d7619e837700191ade35b875c9cd7059c27d809f02991ec63aa874b8f521d2a38dc71b0f661ec2734c1c9005e0ec2591c4b90c552c865918b210671399e162829304c9399645e85d71175398e12882e302f2085a730c35108f1397e0b48e4f0a7e0ce272ec7990e21396e17182510671054e0b28152967b12cc21f835107652b2e5648acb06712cee59d8b3d06713966017800c9c27044472b8e129c770cec71d4e57896e393a72ac279022138061de8e0103ad394e2ab85529ca305a425d81369c9f05a409b4e4d82ca0c040a94e1b8a96386c0c64e4b8ac6154a724c5610aa51bc637886c78f1a1b1a723c55f0aa50f4e19f83d29c8b1a242b0861a8e2f1ecc38b4e43859207aa1c1c33d07051a1e34b86868e3f0c643bd877d0e3d38ee23584509bbf01b410080a095c3158430c496b8a860cdc19a809b01fd259e35286a312da259c2b6896a94df29bc501863d8c7a283a537c6470c662802353c18b0d4a1a8434f83350646196c32e84bf056a0b2435385b30b6a100410c8239083a29ba39bc7530e6d29be5778e3916011a9e350869f0cba0b2415a854d0ac22bbc58a8e3b0d4e06940d581a914de2b840098e07030a2c440f68de50ec61aa63548dde9c771a8434f865d05922bbc32d857f1c751a9e350869f0cb61a9c71dcb0109a62c223a0c21b03b11a9e350869f0cba0b24577854d056a196c25f86a50d4d1aae6f28b108d4f38ec352869f0dfe1c0c35386ab0dde1d040c683c1043210042dc4e41804a036a71fc2671c7b06340ba8e159c1e1bb2508c3db142129260358e148e0b1a943518a488d5b1ab43824e3b83ae07b42cb4e398afe38de1e08e0103b138d66fb836e9c671ab437b4e318dee0dcc717c6ad0e711b163cf86c49c5b004c0c24e2b803a00324f1c6a50d4615c42b989e2949315c42b98a489c5300546f34e059c0a152a713c78d0e7d1bae35686ea9c4b1a943508e189c4705dc710ce0f0df9387e35286a11c3d043e087800c9c3f080c2cb4e1d8a96386e377879f0ec138661f485949c2f06a40ba4e1580360032709c01d0231384623485ea9c1f1e743714e0d9bf60efa6e7cdcf0e7d382e02281009c1303bc012806b01b9381e35186a104f617b2702c7671bfe0f02701c3bf1be737cc1a54e018e0637fe3a987409bfb06a45914dfb8e82152c35587669bf301ac016800c9bef1cc439e4df5877e0d3c6f9c73b1be31e743924def8d461a7c24a86149bdb1bfc35386ef031937ae146818e9bd301ac6f3c025001937962e3854a9bc7152c1b98de18ec21cc63cf87309bbf1c040eb4ddd8a9637440ec4ddb8f1a1c026ecc6a91baf1d8c2a54dd5893218526e9c54b1ba31c046e7c78d0ec537360c88dcb8dfe37263cf86ee9b8f1a9434f822d0b69274635286a30ae615c44e84dc5852e370e2b486169b830cd419881930385) (q (ReplayFast.packedGroup 6 0x150c16a851f8d46297c022853f0ada0ec451442d58d3e1a8402286a314be15b4514856f133a016c443805d0df200cc14ec045086a1a8434f86a314be2384254829f02c21a543bc419980661a8434f86a314be011419b8543066a148c28f8435085e221c51b80ff00b6016404d809900f2267447089b5122a0a7416a81988df30114350869f048a091c4ce805b110d1b6636986a10d3e1a8c52f853f0a720cc4195828508fe27542ec8a4680971a8434f86a314be011475585430a7e1b641bb804b07611b7634f86a50b711b66350869f1486012c36c8887066e14fc2988331064604dc0ac88e112a602c45348035145a267236dc77f0da31d6c36846d9866e150c19a8e0a80971a8434f86a314be011402586cc8da71b4c34f86a10d46297c02285430a7e15b4514862307511b5651480450d421a7c351856d14bd1b4e0628ea515a91b362b7899c8d631ac44f446cb8022003235ac109001903162ad80c48d631a8434f8125149904f627482d902791abe2aa85528c470cf42aa8e4a8c271a8434f865c88631a8434f85390a62197426c442b8d4a1a841f5c5550b2d0bce02286a30d3e28342b7897085af1a9434f81c18ac616ca022c6a50d3e14e419b832b008a07040a68912847f0e8403041c18d421a7c3528a5d05b213a40af86950a7e0cdc19881c111be04d4179813d827a1b7435a87af0ce1070634f86a5064614c419b81550236254209fc6a50d42166a073c0710019022e039800c80ab077400640458d4a1a7c07386a100aa022c0228809001a08fc09d811115890156045869f0d4a01143518a5b01ce237c14f84a900f21a8452e88090a720cdc195813f00aa3a14006806b0382052c48984e905b2066202acb1100aa065434f86a50d46296c30f8b1484832b6c56b41958d461a7c6e2417f852e185a09fc08b008a1a7c35186a514b6039c46f829f0952058403c86a114ba202413c8195001a01ac0e081310da61b5435786b10db61b3409f8913011a021c04789b1110a05fc120843101d90706352869f0a860cdc19a83310066072c0808997006a22120ccc1610ef50656350869f0d4a297427484e31226043452240c58d461a84708408b80320cd4198800f1cfe072c6f3408988f617ba02ac0450d4a1a7c40480c5001a1a94350869f066e0cd4191806d00d6015411c8e75139625440578885011602242cd40c5866a0cc400c800f038239fc6f340558d421a7c3528a5d0a7214c4195832300da01ac0378aaf0d4e0b2c26c8ac11412190452840458d3e1a9402a80c50d3e1a8c3528a5b0a860cdc19a8101008a010c3bb40558d3e1a940ca80270052039c46f81990ac201520ccc6a50d3e065401383350646009444280330332012c51184330662070c16b823906f50b5e0b6869f0d4a039c46f816100f21a8452e81cd040226c416b824103ea03b438387a90d950dee3528e76832b0664352833506620652121c69f0b65066634f86a5110a039c46f89970332379c01a85430a7e0ec400380010d4a1a7c298833706461d740168a3f14d20564058895083331a7c3528885132e090c07388df006a066400380010d46296c14f84a902c201e43508a5d0d2a150c29f8539066e0cac0128029004e01a41bd80ed0d9a1ac43cb80550bea188c2ea83a9148a0d440a580a286f71a7c35285430a7e14c4218842b02fe28fc21283eb0751066634f86a30d4a296c07388df053e12a403c86a114ba066428f84e909ce244c0bf809f013226c4442824106f600dc01a8a23145a265a1bdc161026203b436a87990d9906660cc802d004a00ac2a1853f066a0cc40e483b11bcd0156352869f0a7e14c41988323093e0a64525812500a9066634f86a50a620c8c19b815912a2039c46f81990246292a0ccc69f0d4a14c4191833702b225443518a5b01ce237c14f84a90d2a14fc1bd8499093e17d40cc85cd08da188c3ca8a4485eb1ad43a741998a6214fc34f86a501ce237c191833702b225441bd849f0bea12643518a5b053e12a40b080790d42297440486950242015417a861308a239dc0cc8031006604c436c86d30bae1be21bdc6a50d3e150c19b833506fe00a41bd8a3f0202288c4428037016229a237cc9d30d5e043436d813f12250bd634f86a50a621a8452e86a314b614fc24c844b148a175458842f38d421a7c3528a5d0d46296c2ea85d7148a042c4e940e7866a0cc419583231cbe003c352869f10121a8c52d80e7001a011c024877681cf0cdc350869f0d4a14c4191806b02b22544073823f9226023c046859a81cf0574035806d006601e4350869f0d4a29743518a5b0d2a0cd419184e905b204fc36d86af0df21c7407389b10f36265c14e823f06320bdc17a82f3139601545048239031609740d8816f13a51e6e34f86a500ba015c511888504821e6a073c6a10d3e1a9452e84e902ba01e409f86dd0d6a1ebc36d86af0d960b64037806b00da00cc3518a5b0d2a150c298833506460224048888502fe10c407680e70476090c05889cb132e28fc11c8425032619c430f8eb916291e6e352869f0866057c365853f066203b401980371c9e237a36cc29f0c4604c43cd875b0db1279e352869f0aca08dc2da413f85b204fa4bfc5d713cd1ece75b8a7b072a2d9a0cac1c9032e065473b47778d4a1a7c3bb856d1d611dde352869f12fe288a36fc7770f66) (ReplayFast.packedGroup 6 0x5c635388df015a244c2b089cb173e158c5bc85af04320f142a886a30d420cdc4e387770e0a10145c483cf1cea1e5c0f681db12d60994131895d050e099c0c886ef0f3e1b940b8887710e215bc31b897c82e315c40b849cb8d4e244c2b185610b5e18064e3860090f3187c3034877929602c443b47058d4a21e438285730ade2852382c6a50d4628f42b88a168c031ddc29f853106620c8c24f82990c021c124e3cb090ac615841e285510a8614fc29c85310752127c229844f09b20d441e749138ac6244a4dac1ab031d244e352869f0a7e14c42b085b9093e244a0b8c1710ef22cda489cb0911be02b42a8854d0a62244a4c7cb0913071a8434f84d30cb525de1b986070e6a1e3e3ba878e9227114c36a8e7a8f471dd43d146018c02244a4b3c1ab01d5258e013800c90f31a94351887890e31a8c4b189669013263c2b689768e0b1a8c4c186a310e21c1440449b19296271c057887691bf159446f498390e2286c2b7897492ab05dc371c54b1d121b8a46fc56311bd0116351869f008a29542b7899292a31a943508045149e18dc4fe48df92a21a8434f89dd12a2237c2b08b090aa225544c18452932f372439349838d4a1a7c29c8531046616e420e84d892e31c941a748df8ac2237a3d0c6511bb21e8246fcaaf06620c8c14c88de92c715bc4f6496196ee12245c849518aca2542438c6a510e125464a886a715d125763bb86a50d461ebc31b8967140a15cc4f547af8d4a1a8c35087ae90e326243828a188eef1a8c34f80450eee21c42b88a2692ab14fc298849e8ecb1d942a549138d4a1a8c48989e313b215bc4ed49518aca1584198832b06462456165870092271a94351896112c615b44ae48df956a2af435286a30a7e14c424f828d091227844ef856f0ada03aa442ce1d031d21e64c089830ada25ca438c6a30d3e1ddc4cd48659c620642404c56d131503165cb8b91018a2dba3b4c7690a951d863b0854a8f5f29644ca857314411dfe32586410069191600c81848c77191431d80348ec70e445b8473f87aa0efa380c29904c91b760d489548d5715fc70043c58d5602b43bf854d0d4a1a8438383c50db91aae39f80730e021aac580473f8e021aac2a686a50d420f1455b46ab88021dfc1da870700d6153435286a10b2e15843bf8aef0afe153435286a1066a0cac10b859507aa0ef439f878d0ec6381c3558b148e031c043d7807316011ebe3bf86dc8f370e441a547018e021e5e2a68a7e8e0307b43bf8aef0afe0ed42a686a50d421a7c2a185390ac21c1c2dc806b043207542ca870107fe1e343b18b151bca2c240628b108f2b219443c80b510951dfe038854300ea153435286a10d3e14c42b184250b7207742cb477b8a9637841b747078a8614c436e856308490f161e285948df3251c43846dd8d4a1a7c19a83230b7216cc034c5650471019e034800100cd1b6612980fe8daf04cc08b43af8892096c08043ad875a14f41d746d5886e39b2369c00f00220522367c43f09da151a366c44701fd08f611e85be8bd317a427a867c829f059c0a7469585b219ba291c2a5006d147e2ab83628483155c1b3413f895a144421c8546826f1a6427185db0ce104c61a0846d08a100de2588134806b00d409f8025006e01c4350869f10161b2c1204037806e00d4350869f0a8614fc0988025005a148a098c131026e00d4035851e827f00dc7564137806e006400b8136826300dc36986a10d3e0cd41958131027e004c00882170db226d45998a9f03e62d8209fc5390a8600dc09f83ff006a01cc09880250a3f1a8434f880b001904fe35086a5066a0cac09f41318d421a9419a832b026204fe09f821705af15642ca41318a8600dc01a853907fe04c420c82d682631a7c35085430a3d03ae37b818e806f1a8434f86a314be202c02285430a7e00dc075856d0ade28a44ce8e8d076103ae01b8035015a1a8434f86a314be011419b85430a7e14e4195806b029a24540af856d0ade28a44ce83b100b600cc37c805d110e238421a829f095203ac367877d0dae04c21b2c55706c900de350869f0d46297c02280371d550b5611581ea806f0e8434f86a10d46297c022856f133a00d401680370042202c19b8539065629240a68707066209e470940378d421a7c3518a5f008a0cd419881cb0d9900d601a82d50da61a8434f86a314be1a5438e80368d633a9c1a64695806a2ae214ec017033301b40064159802e045a09bc6d30db22b5a01ac6d5006a0b54350869f0d46297c02283370a620cd419883230ade26740e5805b00ba221c470815912a602bc05889cd148637041ba86b08097085c74940379576187c55e4035853a1a7c3508543066a0cdc0cc8101110e090400e82d50096202c29f853106620c8c09b815911c2254c01b80351452267434a83750dba04844f4819304f208e4006874f83c2098a34ac6a10d3e048c526429d83321a8434f83370a7e0cc409b88e1008a1a7c3508543066a0cdc0cc8101110e091c097829c83331a8434f86a314be011436a874f0daa066437c80330d421a7c3518a5f008a1a5444381630ade267402e8e9111c11de62ac8e1e8e9f016c366424185aa1a8434f86a314be1b4c120471d8ace37ba120c2410ace37bc56a47078da61a8434f86a314be0cd41988241032a072236ac69f0d421b52291c3ab0f6628a216ac6a10d3e))) (q (q (ReplayFast.packedGroup 6 0x3b860be82629dbf07b47654edd8f4e1c8276dc4550e4b1c941a64e0b9c1615e2710c54b1bfe1da435686a50d42273c1e083d50efe38842cd4ed98c0a3b5e3c787649dab15fc4e74ed3919a05ca768c7610ece15e271ace3507793b3e5b28b610b921dea766c1ed03a93b2e1ea859a964f1acc3db4763836e3b12321c1d9056a197231cc76316fd00d631c86430069012e35286a10a8614e419a832b00952a6619a833106560c8c5908391164d2a4e19a833106560c8c54c839115253b261c88ea89d8f01bc1f883ce9d8b009c0cf4ebb8c02375c2a58ddb0e5607545a983c506953ae60f986e29c4b155c712470787221c1c1b74eb78ab2154a53bc1af035229da758c2a70c5503f6003800301fe03f412b80649d5b05240a682e5022d3aae27b8ea785be0532752c4eb09b13a5e01781a29d2b12cc25583828aeb187c2ba4de788aa379a749c27904c53a462408e8d88aa113a744c45508993a1632c82649cff0b8c12483389cf3158c1c34b0996122c1419c4e778c3e15e273ac4bf13c5177e30f85de9ce707b46e84e7184e6296a736c4b7026939ae00285529cb71e3c3794e2183da075a70fc5650aa5384e15481c89c2309ec1304e0b871a12041c44afb95f61d0a703c54d070d31e6017802d18f102ae1438260814f02ac00180a69c031144227848b1b8d37ee15386289bdf0f046f3c4bf08a1119623284509bcb0e340d28ea88f0710143c146a98d521b9a3c1c78306dd120e10c8190871f0e3c24183709bc7375c2a58e270e560efc6f0c4bf08a211541a74a478432291a6efc46708a11e361c6878c9bb3075c15a82629bab12042294b3389022cca6e3c4c9099e151a6e2c4ad089d2de600d836296cf0a344e94b5789922d362318450968f383c56b4b3788d2113a599c4bf08a52c8e1c68386962b1cdc1b84afb8d5a0752574c29f0d6d2b6e1ce838695af069c0b94ac58dc20c6255ec21b032128c65188370957700440324ab99bae086c55bcddb03a92ad615a828704c92abe10d81d4953f0e541b84a7f850e06940d04a7b87362f32534c1b70301297630f85e094b70afc13146758cc61984347867506712966221810094a312f408b427f84fe0622526c68d0b65292e2b282250366067a1fcc3f906cd021607280849493099c2f84a478cfe16ea3c6c78d070d29160d78172948708dc0cf4a3d84321c8a516c1a3034208640d281d5145338840b94a23843216f42db4a218d5a05cc4bfc1d5034a08640cf47a9867600323cfc61f0f3b1d843c486068f33157c1b3478d88020ef23c1c3bd071a0f541b1476d83ae0ad43b6478183ae25543bac2b50ee91df615082988eeb099c131476d84c61d6e13381768ea710141b947498b7e1acc294436586760d9209ec15f02790f1630083c4847b1a7411e46d780221b5a34ac6990d291a6e34d897e8d2f0aa472d46858d2e1a12335c6990cd503b60b180ec81d3058c074466d8d3219b2338c6990ce119a634c86688cdf1a6433745bf8d3a16fa38cc75b0e911b863ad86e08d7f1c6435f46bd8ea61af23a3c77d0e8d1d163be87448e1b1df4386470b8efa1c2a3a6c7990e991d463d487508ed71dd43c146c38f1a1b0a3b3c79f0ed91aee3cf86ba8eb31e743c047578f3a1daa2a5c7670a9514a63ac85288eab1d5c29447218eaa14a218cc7210631090e3528171048505460ae81508da7059c36946d58a161b522f4c6a10bd128763518b228db305ac36c46cd82d61b3201bc169006d147e19d851e826f0b4c09b42418676090250cc33b1d750dee0b8837a942f0cec7384a1582ce39e24fec43f1ce527a600c8dde820705ac08140fd82d603f2080c16b0201052e0b3814a86c70cec1b140ff82d603fa0a4c1670291051e0b38146829b059c0a643cf867e0f3a0aac16502a90d8619d836086cf0cec1b3444f8682113a226c3410899278e2bf83be86bf0cec1af4389867a0e221c2c33d07090e1e19e838688a30d0422843cb867e0f2a09cc169027104d60b48134879b0cfc1e643d1867e0f42316c6a30c5918ae351862a8c531a8c31446278d46189a0abc16502ad1a4e34f86928cfb1a8433e491380da244a1d7c16b075d148e0b4852293c30ba473549df80ea0f4a4eec60116ad276e2b28dc68df71e6437d47238b7a10042db46b7863214a435b872293b3158c210802d0715275603580ef0149274e0d4818e939711541a649c7868214fc29c853108fe1364228498f8d421a7c32d496b8e621b9248ac5cb17211b8e37181728ebf1d7c2a542d580e20b5246fcdfb078212fc46f84538682114a489c20703d1237e2408de290ef3a541b848719bee0f023cbce9706dd1c1e74a834a8e0b01c407146ef87220d1a300c69f02e21a942d985b5043210046e386a30c02185c30a828709022ba44328afa8d931c64364460182e2150c34f86a50b6614c42da8233084a0cfc3008dc70d4214fc1988323093e0a6422982650daa076c2cd460182e21a8c34f853f0a62375434f81710d4a16cc2da82190802371c5c8896115f62d1c1468864878b2d5c1c88b5282e305c42a686a50d420cd419883230aca15840e1829904c205e42cb41718aca05c446f80ad0ac21c1c4c783c48b5f1a8c3508a250c6a28721e2c32302e20cc41958914866f0cdc2a183350202003c07f41718aca244c0b88561169a158c2d78a130c01) (ReplayFast.packedGroup 6 0x12c19d80c68c870dec10c81710d461a7c0ca8b51048a185430b824316fe1204143840110c910c605d843100890bce2bf82f28c7707b41bd82190ef2276c59c8b510c7306a40b983539c2a0632062ce330ee501561bd82190d4a1a842bf8769139e1ab476f4035806a190c5ca80550c762e6a02ac0350c862e7c062837b04321a9435085c700aa2d942bf8dd71bb607540f6859b07aa18e44e74055806a190c5cf861f0b9a2e541a080c5017605c4352869f0a7214c430085530aae271c02a835300da005c00684d908a60dfc2d9435396e21a8c2a18539154a0ffc50840558c020dec2a1853f0e7e0ecc4898029002201541a94643818a1a143ae864314262d7a321c37b04321a8434f857f1bae376c321475d818a1a7c350865d056a1a9c1a0837b04321d74577857f1bb91d7634f86a10cb612fc0b88eeb0aa60f542ab81710d4a1a7c2d989db08022d046f983ba8d0b0dec10c86a10d3e197432d82b5097e1d74509868516c51d7634f86a10cb602ec29c853109aa171c34f86a10cb612fc32e82b506f6086431d8a1316c21a1631c8e388c770d0431d40c5817605c45c480c50b8e2e045c385af86821aba062c0bb0b5e2da401a8b8d17120dec10c81710d4a1a8434f8b8106821a9c32e8eb7168a0ad459585530aaa2e1c567861f018a1cac1a5834d07aa11542cd8eeb089e07b45ac848103a61bfc37e87891c1e181c0bb8355850e07761338260818b187c15a834101760dec10c81710e061dc43c287910af206940d78a83004e00440d0800d050e07843038b590902074c227816f08aa297201ac1dd006a15f42ab8343018a0dec10c86a50d4239cc2cb42f395f60ef201ac1dd05e600d2022c68500890bce29f8543075215f431780bb02e21a9434f85390a6213642d9840106ea114c48a8e21160109161bd81710d4a1a7c19a8323047210842d941dd806a0dec2a1853f048a18043bc873f12260d4c0ee82f306aa0ecc00883310656188c142826286ab155c1aa8e7a85e71d74121404585e61dfc022435381761a9435085430a72166c2cb835307fd1cfe300833d01760dec35286a10a8614fc29c81e103b6166c2cb835307660ffc363c02914651a1635286a30d421a143bf8635140e282c2b7896e8d0b1a844a886850ade264431b89688d0b1a8c350837794a618dc4ff40c58b920312122c03516c609145b085cb0aaa39ec1ea869f02e21a942d9840101762d642bd89ce848b172c05d8b590af60dec0b886a50d3e150c298861f048a16cc2008377046e10941ba80bb16b215ec6eb87651c4e1dac1e084bf0c6a17747448b5e86ef100419a8323047210842a58b9713b9091630f837b02e21a9434f833506461d942a587610f1e1cdc3b386050af20a1c0d285b30802091411c842106de2772122c69f02e21a942d980bb06f6150c298823703420ddc21240358d8e1a142e480bb06f61a9435186a10d3e00d41228b6917122d6430f8a25144e18dc31989ed0a96076c3958eed0b35091601a86c70d0a17242bd824516a62dbc3bc861f0ec21d9c2bc89db1bfa2d02122c0350d0a18bc05d86a30d3e14e4298873f048a2d8a39fc57b0d0a172431780bb0d461a7c29c8531048a1a94350854b0e560d2c1ea83db0b36081c55040358d0a172401a837b02e207342be8e7d070e1004710873e85af1a9435085591d3d012e05d86a50d42150c29c83ff05ae012a39fc6850c5e02ec351869f0a7214c41228b888d8f00d42ab833d1ddd1a165888035067a18ee0b886ae806b00d42d7c55706763bba062c5cb018900d605d86010b5e00d42e5863b16b22d4c5b0857b0aaa1a8c3508edb0bd518ee2be80bb06f608643af854b0ed237c46ff86ad0c762da45c38ecd0d4a1a842cd8ea107aa11541a3463b8afa0dec10c86a50d4207540ec81ed0efe1cfc2cd40358c0202ec1bd821917122d8c2bd86391c4218ec01a8e368c7305c4352869f0c7116be30080bb02e21a9434f85c90b5e2e245b1857b1c4218e620085b28b5f02ec31786a30d3e14e429882458c3e289c26c85ae81771a8c350869f0a8614fc7128ef11de618041d48a99017618bc5498b910afa2d8c30f8a250c66289a05dce251de23bcc54c863915ea090c200853f0a860ea41bd82190d4a1a8c34f896113062e7c30f841d143e289c560836f0e5e1ccc3ab86c70af202f405d824505f6141c21a8685164e16fa4b0c531153214fc77984971c4a3bc431c854307521a8c4b04af596fe260c5bb46399de6389431c898316ee0e4457a4a9986f63bcc300819515312e461e2857d0c712a660b886a50d3e0cd41918239083a16ca4b0cb910c3e258450d4a939de217247128ef306f6086435286a1152615642ca859707aa07b475d4a939de2172457a8e251de60dec10c86a50d4237442cd83d507e23a2c3af8df106962a4c54c81f31d753a2e1e28e8a9ba33bc42e4862f1c4a3bcc30085cd06f60cd419582171d8e10046e889dd078a3b3a6e8c1ed043237423bdc3910ef5180e30f860295eb389457a496592ca0d2a779c1710d4a1a7c20b85b2972f1cdc1b7417f82e21a8c34f85cb02fe2e5a778cb110aaa0cfc777c1710aa53bb61ea834a9dd70dec35286a10d3e166c0ed865c90f3171c43c4ee980520e22773c0290d953b96103806d03cd3b8e5cd85c7173e1c745ca4a299452075a76fcedf03a9)) (q (ReplayFast.packedGroup 6 0x37ce5468dd1802e2b0a6e3c1a11b83150429985690ad6127a5cfc6bb023a00fa5cdc39b072229f25cbc2bf0cb9033621e80cc972b0aa415081a096db0e6c30f834d16da15e2070c0190426062206fc0df000e0382223c05f00ca111c36c4b9184c22e3616d826497130a845c3c559030d1286004800b04ae092c06e449d894214b424e4b8187ae0f643aa4b7f8546092c0c981c896f32de4726826496f30c1c4f381570a1e114a5bbc1a30342098413282ff04960aa413b833896e312cc255838896df15ac01784db09b2142c248838a8423186c30b848f0c59083e108820b06710826104820f06712db63958770948700ac2b28a4296d315a42a94b65883a0f3a313c4af0c4d2d8e35c803c96c300641f8821301492d7e2af818696b30ecc1c44b53861a146c0ab4b5183ce000c003819f0a9a06125a5c1e903d607fc0fd82290671033612680cd01fd2d1e18282fd02fd1a7e284869e968b0f6c1a54b418432079a593c007000207a40f3818503122c4416d8b269673158c2db4b2b832a079c593c2ff04960ce2590c4fb029d2c460c482a903092c0600981bf030d2bee1cd834a95eb114c22884ab093d263e017898e95df039401e4ac1802606dc5604ad58056159411b81a2959f13cc2a34ac1830a0b8c0c34aa5805e0e2a550c075079d2a66172818894d3004c5344a958c2e186c549c4af0c590ac615881ca942715ac74b4991932215e2115c071045600ac2b28a1305a92a0e269845294ff07ac16e81e694ef087c12c8255033e001c0f34a73845a079a513c5650b7528963c7876e8d3f12b434f4a1f854e1abc3164a19840a0b040f44a13833e079c17e8a118546276a4f6c1eb13b6079a4f3c3070a2a055a4eec3070a32055a4edc25105ba0ce24eac16b02d2009c00981b700bd273e0b58165139d274600e816702d239524e7c22b01b1271e1c6806693872d1c37649b9803e044a3ccc02105ce161c2f4879889f3165c2cc82e709f219f24ccc3910aee0dbc4c8c7370ee1263e2b58386930700442ab846b143239bc2278451074e142434f496f895614442a3496d8ac21a2430a496989a60f424b0c30112bb143c0aa45fd9b921cc41b885fd031d254613d825e922b18346fd4865895e18aa05dc4ab01751ece17182dd04c51dfe289877e8f5f03843c2c515060e05523bfc3090c221a4a3bcc3e9079d04e625e82b302711dde12d8102818b06ac2bc80c5031d1d7625e81348e7f0044007814e8e3b050400b81108dc7134c22846cf845a3b9235ac3fb16f11a9e03681e705fe07a2352c4ed09e6114201ac0351cfd19d601a86748d4700d470046a1806a371a34fc0350d9d04fe01a813e8d2f00d44e14685806a1a5a322c0351529151e01a8546867300d419c464383fa079a31dc6eb02e918c61ea861388020f3a300c9bf138218d44dc456d834a1b8a2a1c6a902ed14fe5b6834c8a7310041b745318ece1e242bc8a7f0c0d10c60d5818c885700840c243bb880238121bdc489051a03aa19bc5cb0a950cd60d48e1a866301b4052432b801e2752191c75f1c1e05d216bc72b069909161a783d50151090e0d282191d89065603a81e882ff01d40f5417188d6113a084c02f07110406100864481a70d042a940c780260b5a05dc44b093501563dc868680971d643af4035806a02ec5804035806a0154577403580960cf40b88e5301a61de419a833100960cf401a80bb0a8614e4195832307fe01b40638b2107361b1c53940c781a60f5406340d3806a1de419a833113b6070c069838d0eee0dec35286a30d42166c77581db0c76257431b85710ada25b2063c0c702fe276c1218401139e15ec0ca810902022d043538b708213031c5a586a7173504066f8834f1c1e00d43bc83350662276c0e180d30096090c210833d071a150c19583230212176c07f8101066e05d4036802900ca06a44e886b5159506564ed824308020dec10c86ed0e760eec25f898f078a2d42084c0350ef20cd419889db0386034c025838d06560c8c7078df1069e176c0ba81a914ee2744565802900c60424033417f806a1de419a833113b6070c069838d0eee10ac025405582fe090c200805482ff012c0e682450afe0dec1218401067a08640b886a10d3e154c2aa817f032a3b8a0bfc5c902fd10ae3188a131dc50f160d4818c832b196c32e84bf056a38da069c38d0d461a843d785710ada2662025c0350c02034c2ac85570f66012c0078243006a0e3405d837b0a8614c419a8331084a03340ca80d50386018a069c0d3032a090a16bc1b70309065605d85430a62279c21240d38c0200d41bd82190d4a1a8419a832b064608e41218e7b01aa165c20080d307aa07b417983c506760fec10b80210019031e05d86a50d42150c29c855508561654022c20707fd00d605d837b02e21a8c34f8035018e18043bc871d032a263c16b86171b8201145ca42d7818e02ec01a86010e3a0dec0b886a50d461a8434f85430a7e14e40ed81e10b3610ac2cb85570c2e0ffc23c825d15aa180419e833506620cac1918017022e00340148e5e832b180438e85390a621352063c03506560c8c06382cb056a02ec1bd82190d421a7c19a833106560c8c32d84bf032a1a9c1218b451676100471c40c7806a031c0ca8244818f090c01a86130c8610c405d837b0a8614c419a8331084a08dc06981c305ae) (ReplayFast.packedGroup 6 0x8ec57f857b02a22c4c2e58334847705445898b170b9614cc190869300aa2bb44ef807502fe06541e884010432080c2c9841715be2be414f823b14de18fc3248a568477193c323863c82a301545768b1702a20864116856115ca17a411d85610bd21abc58685c90af60be675b833515bd0ade0b5816710fa28ec4f989110c6e01ec03e8a391356164c515429f82d605a43b08e1b0e6206940d3836f138e29b211dcaff00ea06541e885910aa5054602a8aed03ca07ac00585610bc616d42c2855280ab3bec02a8151053e2c5c2a08533065e0ca429d83210cfa2c3411d8b130d2618a430f837714a90a7e0b58165001600243f587f10f92036415b423b8ac217d458683290a7619f40a88b1700aa29842a0832f06660be42f1886b0b6a08ec316829f039e3bcc75b855315ca070c56f85850db90a7e0b2815b02d224fc4688a01140627fc17d85070cce1a1c14f871a85f3158419783331de63adc5728adf038606a44ac4151865214ec17c867d02a10be62f485330642125c34982b98ac21aba0a8c533064205442fd886a82a3015458b8533064217ec0a842b7815e2a9a0a8c2f9161a29842a0832f0c4218b411d816502b605a436f82b9056e1904470895314be140405784ff02a11b7e11d816502b605a44a288d7141e283428080af05ee054433384ff853e2b1217cc165161a1504197867f0c9613fc31a860112860be405781510dc21ee434385f50c521b7a38fc49508a51886300864113990156194853b0c423bec33e8881162e201c32586370a820cbc02a862d14a50156194853b0c423bec33e8881162e21ac403864b02d218dc46e82b7057229840ad829f00aa293c12384350e3e137a02ac165065214ec3108efb0cfa220458b886b100e192c31b894f161a16a451c80b10c3e01545894807961a15041978807162618a440586410c3e2952405cb130c3e297a403c8071de6202c197833315ca158475b899c900f0cbc1998641100e099414b8ae50ac23adc0e18adf0352264a440cb171df62c342e482190afa37723fac41d07a51b7e30f8a0a8d07039453646218a660c842fdc6930bc70c841978329066616fe2f18b0880ab17d40b28b17065214ec77d867d0b7e0ae431b8055129d16fe0b285f5127e0bec02ac50702a21b8402a406986660c8403444df848e16fa24bc55510d62c5c4818eff0fea13fc31a85e909be22042a98541065e1584315849689bf059c197832906660c8426f8a93120d125e2b08b1310d629840ad8169092e235446986210e91125e43581cd137e125a2f4c32f06520ccc190899e892f059458b8a610a820cbc0ad83330642158c2b08b130c561a0c4848239015a125c4a08a0502a2091c21a86df0b7d125e2a0853302b60ca425485fb0e9227ec50385e9092d24264dd8909137926fe4358a610a820cbc0ad832906660c8410c85b50ac218ac58485e91416281c484c4a90e91220657281cd065e05ac0b2832906660c84484888104362a9c06f85a10aa6267e1a08b08921305ac0b283330642168c11c85a90aa6002c00480da910326fc2c485871102267a3faca610a820cbc0b2815b02ce05a44a2890911ae1fd428084df0aa615843158a0d09521d2450485a10b4627e477a89c08e93091c21a87489dff0cbc194833306422c2458b86410c96240c572832f06520ccc13185e904f6267656f81c303522672574c4a915d1240e2aa832f06520ccc190890316113bf619f8e1e92070d042a98dc108a5220e03783f107a122060f6816b02ce029c546807f00f6240a435c329162e05ac435886d065e0ccc1908a9290d72c5c0b583290a7621ac4418637110219f477dc26304fa2b0a549cb090bd3098c2f48450910f11a4228486f88a22c22436c86d0c8218d4437486d90da192c4434a37952617b2517cadf13e3274456149ef93de28bc3258a3693df27c431a863713dd3be65cd8e209d9306a47644ef7880a086c1794ef5843205ac0b2840101be02cc5534a938a820cbc305862a8bc70994308845284bf0a5c13082970d12097c2b286171c8a0ab42f18ef30cb60b142848a930bca154c19f8009068213540d1853b044a0ce22f1c5650d120a5c7228617095e178c3164a938aca0a5c344861715263912779c29704c9097e15f8b9705ce097a778c4f102953bbe15e82629ddb07cc0b94b599dbe2d62473c15f02c60574414805911cd2c8628484988bcf0e44518409f813e2c8223ac2ad0bce18b2081c253020511be23784750a8d3bae1f483d09dd308cc0f54ee39d021a7c73c4edf871210e41c545438a92150a76dc6730cc13b3e13982629d9b0e6c0d78a450aee3aee3b386e49d5f084c2ac80e107f616643cc859c9d430d0475b4e9f87423ba274bc27b0be53a2e117822106710fe600d83f89d13098c73fc2a104c92c9e2ac8b2694230bf40c48a111d5d25be21b86a508a625bc22843b986960ee41b74e7d858a0a541324de9801e37a273dc7790a160f4270ac1771c2a0642739c6891d05397e13d8eae9cab00a400880609c9b159411685b69c8305ac0b4800f1c4a018271cc16b02ca390271bc54102d615140b4805f00ce00541d4441982d60594016841901b53896014854102d615140b483a91bf6019a1a9c1a706a62b5a710c1a71d51380600b80a29bfb00247244b5596aa0e4c53c4dfb865e0ccc0e580270385)))) (q (q (ReplayFast.packedGroup 6 0x1b34032497f83e625fc7764b099be21e6a309c3d50c260dba574c3910e721cb4318c36f0c621e6a562c61d0af12a960b9887d07892a4e12b8a6e94ff069402f4a6f833e068c15181ca8fd706bc3f54a61835e3aa252fc0611bca017a52ec1a51485296611681a294af12ac23d40a18142029427d814a94ab0ff42a34a538a163a92084c38d09020422527c0e90aed0fbe03783ef0a8e102c1e746c78a9e1b1a520c2bd05c607a251fc3d3079e142427684d6882b10541f74a3b814229640544a39855a18b2515c59b075e0292513c1af02e9284e1558a118962393a507c39b035e14fa506c16702d60282505c45108a62826255847e940f0f3c28584d6940b0a5c0ce4a03845a0672500c2bd05c606524ffc2c903d127ee2bd85e693f3383c70b49f7850a0b2473f432383520c8a4fac223067127ce182803493df153420885c10b66194c2cd40fb81f602924e7c2fd06710fbe1f283ee939b0e4c1b849c985fa27224e0c54d1381272617f8a12938f0b7c0a549bf8cae26fa4e0c48b16e2113a4dfc2e10cf926f60d78b6c937714ac296847e936f14dc29e847e93571a2432d49a98a9a16cc2c0865a933f15342e182250b6d1a462a7854d0a5a1a4430d8a1f0c2926762a685c30b65264e00b8467028604624acc4110b822ce24a9c16902ce04424a7c437070d2516227845309d611fa4a1c22d14fd085610a820d067125060378908927f16a42cd491594fe0ce2488ce0f1be21d640ba834d0ae61782487c22d033d242620b83d31dc60f3a483c29704c1240e1c9834c91c313ac27983d091af06a446b48dd835239da46dc57f0781235e146818f1cb621e246ac48b089d234e3b48e3313a521be43783d091a30e441b848cf80de10341f283ce91030e4c74c487f8592098a43ec1ed168121ee269896910df25bc1e9486b943e21a625a844e901713ac2a348078c3a25b23fec7291c4e39d422947f38232098413182910c891dde3bb875c8fe31cdc39583b88fd705d42ec85788f9338cc3dcc261050e274a3ccc99706991dde22a844f0902179a3aec3910e491d260d483910a7d0fbe1f785468e37134c44147019c9e3944370c4b107051b7e0888e5702311b761488260866b171c19a46db82c22ba235ac1630e9108462b382108d2b00b457a41838ab2060a341c55d142119d603a8b2a8bbf171c2ef46718b8e2972333c0550ce9130e21b84c281d3091c074464f85462e22325c3e91cf504f634c813c838f157474b41c5838e0cb40e2464984062c9a323c06f16c118fe1528134845708ac56a40bb8a1202ea31ec071139d18a61168a26877b15fc1de462189d21a5217cc55905f1027e174809e88eb12d423a441980e61062300c56b154903862ac80e0821315ac08445fb895e24522f4c4490eed178e2ab86b48b7f0acc3ae458d867e154a2b6c5fd0af1060e10181830312000c00981e716fe0982298c39b069913fe21e80fe89bf01d41e844dd867a1fca140c55d0502060a26dcb9504c1130e29b853d08720d8c1b0855b08f9130615e8e8a87bf13841ef40e9886a03a436d84de892f137429584da877712241b8437789de19f217dc24904710be600c82130309064e1258305032608e216ac43509bd08ee274867082a3080c0f2405580aa08fc11d8a8d12262bb402a888315fe15fc0a88edb161a2c4c15b86630cfe114c2408ed70c050ade197832906660c84584423b80aa01e411d82f9056e151429d83ff06760b5215bc2f915fe015476d82b705f50cd630f8530856f150429d833b06822bcc23c83db056e1ff217dc0550cc2059c17c8aff04763b6c5868541065e05ac17d8b130c5215942a985570b1e187c57983db135221ec03d890e85f708fc02a42f98476015417c83d10796000c0038663067e1504197816b0a8a0ccc0b485b10aca105c2a98eb7033e155c0e583a900c10be619f823b00aa0b5633085650b1a154a15bc32f06520ccc190845510dd08ee02a823b047f1a24331423b865e0c84380415180aa3b6c586832f06520ccc19085c70cc616fc589405580aa2b942f4823a80ab2c5c0a88b130b960154576823f043205fc0f281eb15fe07b410180070af62b7c2b2856d033d08fe02a8aed05aa14cc19081510d26244c5468b17065e05ac2a2833302d208b42b28a2702fe07940f585b5084a2bfc1018003000e16242c5819f0c0227bc0e583db047e2bca11dc05515da08ec553829f80e23ba211dc53306420544349805515da244c5468b170a8a02b411d8aff053e0bec17c856315f2109420282b685f72bfc056818b12262a34299832f02d61514199821903ca07ac10180070ac62b7c0e18e3715f210940d48a6d080a039442b42f995fe130426180ad14c21504299832f02d6056c2a281690ac618ac57c8425080a0be432589b713ee233c43485a309521d244fa42f982d6056c0b489c910fe236c52085a309521d2451f429f962e08ec57f857b02a22c4c2e5853306421a4c02a8aed053e0be4056818b12262a34197816b066605a410c81e503d6080c00180070b6a070c2c484470d0621b214fcb1704762bfc2bd81511626172c29983210d260a7c10c83bb0b750a7e58b823b15fe15ec02a8aed12262a340a8853306421a4c14f8adf040615640f48003031206140d2818d0dea37fc1e083bf08020f541ed85b30b3a1e64579429f962e) (q (ReplayFast.packedGroup 6 0x1b342c48a43113a3aac2f78b4883f305840ae88bb02be22242b788b90b12227475585ef165d06c60b0815f02ba222416f8521062e0c4c0b781f70e161eb434d8f2b117902de0b0804902be057444482df02c6203c5758317062a0c4c0ad8287006601e407780f9012e3b9432289cf1152086415188ad01c207e4453870902de1bec55481b103221bc405b41f58e26058c024815d02c2203c0ad8aeb02be222427f81eb03ea0a9c15188a702ba058445d856f0b4e22e2389c163009205740b0880f02b62bac0af888909fe22bc45f891303d207d415382a31176229c3a7871302ba058415382a1117a227431b8ea317311d3e0b0815f02ba2224174874f142a197a3a7c16102ba1c4e2c4856f117113fe18282fd03d50126575815b1cda2454024831b063e2d1c18282fd061207ac03680710e26087c27f85b88e271494290831302be058c0ae8829020a041c50a814d108a213442784fb09fa21b442588530cbe2e2c2ed8aa307b6116c747866c8093056c5758e6d122a057c0b1815d00921c4c41481051e9239b40b1815b122a05740af8713105204140368011054a1d3c48e8181037a284248ec16302ba056c73689151082057c4148105108a0a9448e81e505be19140a68259125f13ec72d491d82ba058c38a883e923720fc428c1810e2b05bc56e47138e26056c73682a504c609d419c8253049a0792389c06d00e2087c02c805702b639b448a801102be05740ef871311ce238c2b888ee8e270574082810705be060450a814d09f60d84228871315ba2144497816f123a1c5448d492f92661c544984851924e249438ac3451a351c4e49789231e962462024c15b15d639b448a82a502be058c0ae80490fa21efc0fa864505eb094c134c24d03cd07d60f581e9049a0ba419c40499cda00444b18aeb02b639b448a8011054a14942908317062a0c4c0af816302ba0a640068049008e010441f8829109204140838263108a1fcc42682df10a23c9c42985db04d21c4c38a870b05ea116c1a2884b13c213ec420814d02de01e40fa485182c60574127857110a12d060828262922b0c1c0a98307054a0094038891516823a2c260827504c5245603880c901ea2452736c2a51cda3d3210fc449043d2dae0b1815d09f6212c1a28b6a9e9f148c0a484f108993d36291844f15a13d2e0b78cf09e93077c1314f47868a2bc20f1c06d0402078a341c27b0d052666174833904a22662732c2530309284632282629333094c02f48a58ad6031a046c2e9011a051a44ec16102ba3994456442f82c2057c0b1815d1112013441442d1854a284214dc16102be22744518635114908f60d483910e0e26641b78797085e1cbc39c8e0f0eae38cc0ba8579031e0634168829b0bb209a438986b304793d160d5839506f5273e15089ce96ef15440048b769c87170c27c49f3854227fc4f98e429db719cc76d865d0a1a13ac26a4a4180da29047774f43852209bc1304f418d7a1cac01f834d025e3cfe22a81169e7b044408b84f702993cee275850d0a8d38f60d38e3c93eb08c44fa422980ea0b0c11481ea96bf00845af4f3980ea079a79bc26d0db93cd627684d89e670a5c2b4861a8efb09943be82629e63127424d84ad070d07ee0d981fa9e5f03645a0cb4101b93cb628d81549e5713f40a64f2989ee052a793c4fd1dca0532792c2e504c53c8e27d814c96a304140a5421f84b603fa0fdc1fb043e2d42341c68304c53c8622780010ab61a7a78fc305049e0ce278ec5f30bd612e4156862a949b158c20f8a4c9e3716642ca82eb09ea19f20d6c1ad02e93c6627584ab0a12151a34fc69f1cdd294652885f0877f0f6c1df4f17888a165234fc3670d3e1142567ce6f06c612ac5674a9387220ee243ec1a715ae21f40c64a598ac62a4a35ac69d0d69031e01380c68c07171c30141ff803a07fa31ec56514b108ae115802b0c792b260b4816702262b22370c4bb0dc13b0619f8ec09bf30cf46fc4f15845a15940cf4f138a5a1352788c6730cb53c3e4cb85309e1b0e6c0d78aee9e1706a47694f09882e3a02773c33d1dcd3c1e727853502993c1603881e89e0719cc2ce4f018b2a167c32d4eff87223bee55286318e6e1cac3184dab872206a40754619895618626bfc39105ae2a9637486f5154935e66bc8dab0afe35fa6bcc57d0af635e277ace3315492b062f985ed11c22b02779c20707e21662774c6730be52d66299854109362d626dbc20314e536266a9857b1abd36066db8d810af636226dbc57d0afe36da562c267158a17c2560c4b508f5292675885f093b3053408a427f8c3a29220ffc1ff04fd031e4ea80c68ec708040c441b789022762063cac10ec606dc06381a1030e09241828b9506713b5e2f985eb1d2f0ab44324e7f9a6e172c69c4e7b8c3a11542f84e5b89fa166a52aca390c310fde1fb8a548f1b1cac6ff878d06952a960d48aa4882b155469343ef882a134426583ee95272764210823715aa290c72d8a930f5d396e4ec8421046e2b5452187af00b60e1a05ec219080202f220ac3d3082a0f4272bc3d31cae0f3a382c9610e09395e1e1898f0d3e1802728c2a70c593796180815490e3101443887528e8b0b1c0f545298e8a14a26eec5590aaa35225c4c74d08b12d862ac855719d52d0628c8154965706a47764b0996121d7a593c14705be0ba40f4406580be) (ReplayFast.packedGroup 6 0x2de27d84f700b6011c02080250092058c0ae8f4f01261efc426800d002a014c5b58848812707b40ae804d00ae01640c0836101ae024c05b83450fca003205bc7e70019024e3f1800c80b7011c0208025009205840b1815d101e03d404988af039e22ac18280cd00b6030427d80b711650306023804102ba05843e68025029d02de0ae81610f9a053c1ea815d02c222d40a284f1079a22dc1db8acc80b705740b088b502c6203c0ad805b142a053419c88b3079a22dc27b84fd054e0edc2f7889d1705024e16f8098808f0104024816102b6058c0ae806b008e024c40780f5018222ac0e788af05be273c04c4093808e07b4020807300d6000c024815d054a024c07a80f70182015c02c8645011e02dc07c814702920b9427b818106c2030c06b83451272073c49440f98082024c15280f50c8a2d0206bca9103e62c7a061c93d039e24b205bc92b039e24ea049c041008e01ac04682df1e4902362928521062a0c4c0b1815d028e0534082810709f613f4422884d1096214c2ed81370f5639743a6826b08b605bc1a2883f00ba2122023c04100d601240b0816302ba011c407884105d203f2023c04100e601ac0018049039a05840ad815d01ea030c02382e913c2023410b8a15029a193c2ac84fd0c8a0ce4184865f012622d445988b7117a22bc32080d68127015c0828186808f010407b807300d6000c0b0815d11520164023808f89f605241ff810706c9011e0ae804100e601ac00180471249021e2af8184808f2a2c57e83db0a3e2bc2020c04902ba024c05b8047009a015c02c808f020a041c0c08041010e03e4491892703ea0d847a3892483eb110c02d832701fd03e656e81f31515010605b8093008e015c026808f020a0604020815d032603e43ec87150fbd03e6049804700820296026800c811f024c023804d008202dc024808f010e03e405282a50c8a05740fa81cf0fc200320fac15d03271f6c00640a5808e023c0498041009a021c07c80a502870a940ad815d06720c140a140a58126011c026808f01f2021c020815d063602940a1c7dd0019029602481cd04722b441a08962811f051c0a483270a6e03fa023c093054a058c0ae8047011e051c0a4832705be0bb417284f709e2211c4298845109a3d3c42785db0c822e4c3338b8e811f011c0b1815d016e210404982a5009207340088105020e023c0c98843039e211c16f8645029a07e427d884a811f05740b1884512362102023c16302ba02dc42087bf0126003c052884b011e050c0828845001a011c48d414382c60574052884b011e13ec00780b710821efc02481cd0142271c18d8327108e073c421896304710296007816302ba02dc4208093054a0124052884705be191412e884503ea148c4e3814309ee13c4421844d03f220fc0c0821f82de2cb20fac15d02c602944238049039a09744228093054a191405b800f1082041c0fa8843123607e60b1815d109a0f5402e81b910920d841a28ab104362cfa0fac15d02c6211442081931235029605b800f07aa0294003816302ba21040498049039a073c4218193107e018c25d863f020a2144422414387aa056c78f8e5b029502de04982a500920ba405b80fd03ea07e429a8143026907e65a8826283eb012404982e9016e03f4152815b05fa085207ec1cd0a420c54189816302ba051c50a814d020a041c42784fd108a213442985db03ea211c17e82cb0c5e03f20fac5db0a420c54189864101fb1c44336409382c2058c0ae880f012602de1748097016e14dc0a6409382c605740b0880f009207340ad88a9012622bc0e788ab03260c141268239114e0a3c19c82e5115a05bc5348adc812705740b088a902c6203c3e68049039a0bf416f825d115a0264049808701f200344b180430472229c0c088ab02de2aa410d8b18816f025c36c40998662051a02dc0991e4501265758049016e01b403881f503f205740b08163101e087c003800300b603f429b8443029a0ba4176859a80b705740b08163101e087c02d86cd088e0c9c497814c83f307d457580b700e201b403a8007000601240b08163060e2d4c0ab852b0a5e143c28c8ead029a3aac19382ed01fe209c32f80611042207440c864113fa2e2c1db881a83eb2bac05b807100da01240b0815f02c60574444880d060e2d4c0ab821f0a5e146407f81b1849a16e20a7c6d30019035e1db8b8a816f02dc183804915d6056c0d8891303d607a4124820506720a9c15081f903ea035c0088f3c81af28540b081631042209440b809f029e206c26f852b09ee13f40ab85ef103e035c2ec881d076e2e0a0fcc30702c2057c0b1880d03eb03240fa41b195d601240b0815f02b6058c0d88205040e07f44e784ff03f2203227fcb2706633aac17ac011022d07e605b830715d606c40fe815b040a0ce415182a7009205840af87cb1142222c0fb8025001a057c0b0804f0ae622520fac6d90a5e055a0d8caeb016e0c1c0f381b103ea03240fbc30702a507d60248aeb0a420c5c189816102be056c0b1880d10260b7c32289cf054e0a8c40b8825102205bc0fb870b0f5a1a6c2b78827104613f42c3873f066205320d8c22102a502de0248aeb02c2058c0ae880f03ea0bd405b81610092057c0ae888905be058c4078aeb02b619144e782a7054622b445d88a7036222a410181f90ae615bc0d488b11172))) (q (q (ReplayFast.packedGroup 6 0x11e207bc94515a502764a3809d10c602d4424409d82d6059437c40918122027407c83d507e203da07cc34303da0f5429985450a760ed41ff8213040e16442c5809d0122041407e80f9163a2c940838aab084a101417982190aca16da083c16b02ca00ac0a140f981fa01e40b581651c3e002407c8107028708dc06c41078a8a0d0c2a083ab076a14cc0b58165084a2e6c3f187c70ff61fdc05880e8820b14ec2a28343076a0ffc2c58591040e084c0f683d50a660c8408282fb020e109409bc33d1c95041e1a185410a8a16dc2b183a91c8204dc083857f028a075c15a8055097e278c39d8df102850516381872b02872e6c1a5413796362c745558ef71649041629d854506860ed41ff8091013a081c10981ed07aa05ac0b281051c72037c06d8219005a04dc58d8b1d14e22c942bf81d507261bfc3988dc906e204ac0c8413782ce05a4083857f03aa1c0c37e872b1c1e0d3c0b9845502262b240d38a6a820b0f542a2853b06860ed41ff8213040e0274048859103da1004210813704320bcc58e8105020d04de210840107aa05ac0b280d90012009409b8b1d14e22c942bf83931c6904de20083d50642041c35582b51c921df2083c32f06520ccc1908a7916762d547104105868607b408240f7868607b459480f7020b389407cc16b02d2297a07bcb2901ee03e407ec33d1cb103e65408b730726298207bca8116522d0c1cd8e208117009404540f586060b2a071c26d04c1035e27b89c681a3157c01081bd1cca019a067c3911d31033602e813481970a5c5c68906819315a450240c388a611442558511093d02fe4a2847f017e03062848450817f06740cf8297005e127a05bc07301c502960d0824b034502660178225033e096459c40978b6a107c34940938556098202ec4b1096e113a02ccdc31e66015e2578a3880a70ae43164051895613d42a3404d80de1362024c2e70cf901060b1815f0082012404c8025014a01343de805300a20174006882f019e03443d788330126025c41b40538082012404c80a5009a057c0b1882b00ae004402985bf0181015e052830700920a9404c805702c601040af804d0f7a37a414c85f5004a02b429385250a420c4428e800d00c60344039883302aa14ac297850f0a3620e441e86870f6a1edc3a58747080e0edc41889fd07fe20d41a18456809b00940af804d00b2032c05f800d067a0d043e987d516ea0dac3eb85150962126202bc16302be01040248099014a015c0c58025016e0034008805100a601342df882b018320bc2b9883a816f0c1c0568527062e0c4428e815f02c6033c06880bf105a1e140aa88371066146c41e821d0e1e1c3438c87b7081212243434057804a15443de80570192067a052c15d02be01040248099004a10bc47381631052015c47180c111d602dc05288f30c1615cc47840c182be05743e881631d8620a205bc04102be057402481631052015c471809911ce02b415285270622147405285f50d0e1edc3a3840906d602dc47640a58ae623c425e8eb0813302644ee8099009201040af816302ba20a43e888e700ae238c2b8857311de23c42d084bd143d0266024804103ee239c04c815f02ba01040248163014a07dc476805711c60a9405bc57311e2183443240a59052279c41b40998902024c024804102be05740fb88e711d6025e1b58af681270124152804100520e141c58601071a159c4738307053101260b0804102be0574444804903ed023e2ac8184809301040af816102ba22240b1880d01962264064888f017e03d401283070f9601240ad808f111a073c449896101260ce417082bf001a1e14796804f11360a6c44a838506d62dea049c15f02c201041508891011e2234151888b02de058c406815d111202fc01287cb01860032047c15f02c2058c020880d01de01240e6808f064a02da047c04102be05840ae888902c6203407a830702b61ecc19c404181260104183815b012e0a841728339011e03d40ab852b0299023e04c80a500820b940b0816300920974183815b05420ce4047824b1e3e017c013802502ae2d4c14c85191d05023e060808f1331026604982e50022051a04bc0a50126025c04c82628187004c0088ac68183205440981cf103102de19682170026193a052c041060e024c0aa852b029204140a6809785be098a049c041060e024c07781528127010418381550082024c152800f060e056c0b1852d0a1e146428a863f020a041c0a08153089a0ce46f48e090a9e12843e2824903121f0410f87c28127024c007816102c6025c077806b0f76003204bc1f70081024e0208307011f00940a9408d8886166a02dc253042d011e17e82988083058c0ae8041004a011c02d808d011e003c07780d91082086412482e90285023e02481cd00820094023805b011a023c0b1815d028e0ba442087db0149023e0ae8011020a064c05b82e904a6025c02b8b87042d023602d80470082009402481cd02c2058c0ae87cd101e22a404b80f505d2051c715821680b7011c020802502c2058c0ae81ed00b60b9404687cd101e03bc3658146811b0b940828b51028e13ec195405b808e0104012805b001e03bc05b405b808e0104012804900b602343698149020e02dc07b80590126023c19f800c816f058c0ae87bf0019023602d80470082009402484f709f602dc0a280930119) (ReplayFast.packedGroup 6 0x65e19483331d6e085a0c9c5330a763b0426c417d80d2029a0bcc16702d211ac4dc416187d2147a05ac35b08a102c62e38dd6813b05ac0b2809d016205840408841016a217a0b0c16b02ca059c41680b5105102c60b2816700fe02c403e88e4813b058403e809c82c305ac0b38861010220ca0adc15b13ae048c49a415b824a04844a4414f8682051e2b28eb6828b15fc0ea40f98c3e0312074cdcb157901a64f88068813b05940b38901015e23aa044c33d0ac63ada034c3290666085c04480690676155c2f18553013a158c2a08545076102760b581670036028c19d85570aa6001c197833302d2017c2b281c280d32bcc04483330652085c03c81ed0a820cbc0b581670a8a05a407c81450146001c005806b0aa601a4030805f075215ac0e1406980d21504299832f02d6151419981cb0766158c5cd8425013a2aac5338ecd035e03a442a414586660ca46e8821681f302241998329042e01e40b5816701f237cc05140f995da07b4199832915e61554001800715be15342a0832f02d6059c2a2816901f211540898285028a0e341d983a900be06940e181730dca1b9c6ed814715a6113c2408495066a2b620a3cb850afe37620a2c32f06520a142a0862d02d60ccc0b4806103962c3453581af0736256c2ec897a81f307b41998329042e2bcc001800700d62b7c0b58169029e018407c8a67035e0e6c35840f9800605ac003816903da2bcc1998329042e01ac56f814f00c203542c7854d0a6614ec0a280f916b213544d540f98a9a0e240b5816900c203542aa858f03da0c840a3849505f603e41cd8a7502af086c31c40f98d6206bc07c414f8a8205ac2a28169071a0ecc53f86b0828f0cbc0b58167066605a403083870712072c5378dc70b62197412e86df158505162a0816b0a8a05a41d4806117361ac41a681af0e4e29f45408731020f10141b740fd8a9a120424a8b350b8e0cd43b040d58a6614ec26c80fc811301141998329042e0fec579408595862b7c008816702d20212022c1ed07aa059c0b48145008a2b0c042c9530226099c22a89e4808b0214044804501aa080c0008591067e154c19783330ac6041a0a2c08904062b7a083c1c31c6d0356022833f0b22387a042c089008a080c1ea80d5078602442c88adf14da0cfc54681ed02d605942a9810701be2a9c04286c10d763c32083c1ed0642076c132819b029e041a087c5ad0cb9041e5728a6d1df22b7a022c0890686151429d804481ab022410380d4820b14cc19080c90d25035604489df00aa077c0ed820303da16442c9858b083a03544ef840106860f542a0832f0a8a0ccc07b858d07020eac5cd81cb0c560514082810f020e1c1c559410782d6059408389b0821f1c1c53e410782d603942b78874820b1c1c54b40f7867e392206ac9df067e05941a183d502d6036476080230b1a03dc72480d481ef0d0c7608023067e043c22882b681ab1504197862b068615141d9840102ce14ec0b481150bda115423c845309020df45cd8df301f20d2439387290e621b0c1b68085156502261a183290a8a14ec190809107fe16442c9815701120ca419980910b26164429d854506860ffc10b80d5020a000c1e9817d01ee0d0c19483211582134c1658ee0820b0cfc1948321001a0f1c02a82cb0cb609ec51b826081ef007408340d586660ca404882170a7615141a183ff01aa036e2b2815281ab02240b5816501ee000c06d832105f6022408280910b16164c29d854506860ffc2a0832f076618b406a40f78112041429d8545068602441ff833f0b16164c2c88541065e0034039858d00d20ecc316856501ab035473c8b9a81ab0cbc19981c9028e0512044c10506660ca404882170b26164429d854506860ffc04480d502a6370407b4153867e3ada06ac091020a054c06a415787860154165858d02ab16ac32d415386660ca410b8a6d065e0ca4199832103562744565414786420bec04e8aad0356299a04ec16b02ca027207cc541065e18b40b5816514ce2a24543861f136103de1a1854113a203da06ac329066602442c88001042e0cbc082853b0a8a0d0c1ff85930b1602242a0862d01aa051c07c40d5865e0ccc0e483430a8215141d9816b02ca059c0b48419173625e4461891911ea25f44bd8855028a12a427480d512e6141435a414786520ccc0488591065e04140e4853b0a8a0d0c1ff85930b1602242a0862d0766001c19f832105f605145cd814707a6134c165814f8efa05262b38552828f0f0c1bf8452828b05ac0b2816702d225e4461891911ea25f44bd885512ae1a7412384e905b210d417b86db0a02141440483c312e50226000833f06660ca410b83431cbe00042a0832f0a760ccc0e48179032e2da44a98ea10c560222082c53b0a8a0d0c04883ff06520ccc10b8105028e004c19f854102d6151429d8169029201840068145078e11ec1d48ea106f2114a0a4c9d50b2200a46fe8ad30a8214cc19783290642127c14c8a83059625420a3c0910a7615141a183ff06660ca410b81050a8205ac0b4847f028a051c033817915a6150429d847f06520c8422884d30596098a0a3c0290a8215141d4414580260cfc00683c708a22b4a045c33f0115050e10d818c820f0a0c4a9410586660ca44e882168123084c04840fd80aa0ca419082ca81f32b4c2a081670a7605a44a981130506)) (q (ReplayFast.packedGroup 6 0xd1e23483468933194452381d888f7144c2d9446f835632ba22bc1a917ca0e445f3444d83522ee2223cbdd07222f6a21ac5110a2616ea217c4b31b8910ae208811a884b219c0bb441997121d52204c01f08d60db2203c72d0dd61ca46ed800712fd0fde2b586011dbe142c08d43ef8016392a0ddc50f0a2a114a0dcc1b9037604121adc51106c610dc1ad43cd889e294c22943c988d20db21dbc32505523cf21b6c36d089d0eae718818c871310e42228e728703099413089c905b604121bfc1ab16d90116022868286fb01145bb436d808a1a7a1b2c04513e90d6e0228ace80a301140284349808a3c7a1a3c0451e410ce6022886e866701144f94331808a3cea197c0451e310cb602289ce865301141fb4321808a395a18ac04507dd0c46022887a860f01144a042fb808a242210ac04504290bde022846e854f01147714269808a1302104c045041109360228b4a841f0114107421d808a19220fac04512dd065e022898282fb01144f6417b808a19d20bcc04513b500d6022803482d701143514169808a1a8209fc045027d059e022869682cb0114342411b808a151a082c045067103fe022854d0716142c76f844f1382202a07ec287090221e2057c3e1015e000c1e74091808a024405783cf07a60d4478c8382815f0e741f083cf06c6001c703409b808a0fa4120800300022422048c00306b60f3a043c0730fe9021604d81028103082c12c808680ff01cc325407d81fe1b64134407b8abe10aa034c55707d21de4001836280c30054045404d800e0182022cb05008a05e45614045808a01341f8806908322bcc1ea8aa7151a2b0c4e88adf00f60d2c39386bb1e1a29b40148085002207cc7608aec80f705ac0b4838d07363954536406995e601341ea854102ca15140b48af907521e6c1c887270e620dc4094811f116101165618aff008a14ec2a2804d07fe2bcc00b809100d605a40b3811308aa01b400383d50a820d3c3948e27154e2bb41de8401080a2be41d98e78808b2b0c2a2854102d614ec02683ff001e05a45798045000e018403683a900be06941c683d5065e059c19989d112a6044c0e1826704fa115426e824d0a7e2c745948b31068e15fc07e87fc80ab11b413e85f2809b2bcc03d807f00f201340348329066605a45768b0512d2134c0018055158601f44e8895315be085c12e81f30102046c46340a79e660a5c742407f809a01a426f84d3160901ee153806982d6059c03d8a8d014e0414034407b809a02bc11b8ac315fe2a9c1ed82f701ca2744536808503da01ec03f40af80d202040bd807b823601ea040c07f015d01ee0b38169112e05ac0b488c900f6206a03fc16b02ca059c03f88e900f6212a03fc16b02ca059c040807f1051035625f8192817f1554781404d817e0a9c05f8af3009a0354546810580da07d206ac16b02ce05f454740bf8a6614ec05f84d900aa03545798079065205a4082807115fe0f6c561830704ba3cf4000821c820b04140bdc3db15fd0416299853b09b201545538079065205a4561830705ee09740728f3d002229b203ec16b02ca059c0b48127023a01f417d40bf809a2bb45508417009a2bb4299853b09be135c03a833f0a820cbc19481970aca08b42c681e70aaa041405f894502f6127c1428906820b1594197833313a20bcc2c281cb020a16d20cbc04d15da2be4550807515ca2b0c4e88adf0802065c1b987371549065e0b5816502ce05a4094811f116601f6407807d111102be0b5816502ce2494472807d1081013657981cd009a035204ec1f30d523bb2026c311009a027405781d90dfa383c56189d1062902be2be8b16813b0c5c18881cd04320cb42be8abf04362d3c2b2809d082e27c41908b7d0a8214cc2a2849f173a12241d48391015d02762b2833f00f2065c04e432d8622013456189d115be07cc35483148643032414b8dfb03450c5e0398b64862b0734194832105962b7c13181f30eb50c4654681cd02d6059c0538069054f0a9c54642f782d605940b4884b0236206a0c9c3db13c5013615a805505ee000c00381930a6614ec02684d900e60f2457682b504c6099c58b8a8d154e15f45178329066605b40f9821702ee02743738219156d0bde15a826304ce099402a85330a76136456182f713a20c4456f8315052e2bb458b8a8d162615f40f985cb12a90c5615a85330a76015426c83cf056a2b0c1888ae513a22b7c131853b0a66015426c82f704ce10745768b17151a2a9c2be81f30627388c557431193a214cc29d805509b2098c132828704ce06540bf81ed04320c445728e1515bd0c46299853b00aa1364116817e860f05940b482fb126e046c46542fb82ca05a4093811d11650bde0b5816700de3802179c01112c50b9622a8df4856f01c411981e6854f05ac0b3806f1ba2028a0facdd101210116007804503e90a6e2b286ae850701b44ff426b856a150a022c045141909362a0853b1cc1023e101808e848f159c357423785920a7a10fc2c904c908760b58165046603620fcce2f031d02be0b5816510e602bc4a441f7834e05d20c8c6f7032107d60b58167001e028a0efc6f5031d07560f98f0a81d31cd43c78878816703a43a0409d82d605940b3809d0f2a02cc4d0807b11fd02ce05780b31299073e39e87431b920686356819b957a2ad43a0409182d6059c50680910145) (ReplayFast.packedGroup 6 0x155433985eb00be07f474b865d1e223c74159825b063e082c128825300ce113c12e827d12ba048c65b81af177d096e339865d0de2017c17185550bd60ab416281048493113c26a41fd8ce61554378805f05c617ac15681fd020a1a2c32e84bb09fd07f602f824909fd057621681af08dd056e271866882731a6427182c680731bc402f82e30aaa19cc2f582ad0aa20cfc19e833b068204e40ad80390902057412a820d0b2a0d140fe89ab0c5507f629a853d07fd05761568105065a0c0c788861b0c5614d4789415b8cc2197428684d50a6a1a24315413982b610fc78b40398ce61bc42aa85eb055a017c1a0833f05c600e4180810504aa16547968276807319cc37885550bd60ab402f82e30f6a00e42ca8255020a0c0c2aa86730bd6173412d815c807319cc156800b03fa0c34731834100120cec002833f0aa20b8c1a28f1106160c0c0cf820f04ba016c031813904b600e21a2c4ed09aa14bc1ff430d858a0852163c7210f4e19a20aec7e90ffe200c40087f9100a05742838699068907f617181fd020a0b1c32e81eb06170c2c01a42779e2213b428784d480bf017c33982770cba25847884277861a017e2aa86730b2e1bc402f825d0cba0c242e1827680bf155433985eb0df6017c12dc341067a12742578b210c123c420adc4b90751017e37d85550ce6165c37885eb04fa071c13282c506fa16fc13b825904b600e619e833b000a002402f83ad0246056c01c87ce82b70cf419d83ad02b600ee01d8457088d116e271845b1d1e19a237dc5550aa619cc37d87b30cb91bee37882db0aaa19cc2f58597055a0b1437d47b78a0610a434c815e8f6b09f437847b38aaa19cc2cf85968f6312f40d48be48f5f159c24a83828f57241c14b856905ed1e56130844f08ea2b823c2c68901e91d6e284849f0a6a13623aac21f06670ccc43f44b18962113a13bc27104ee04123a7c27d04c611b4098811502b213c4753474b89a60f2a3a3c3e90aae058425983668e8301cc01682fa85af0e4416b464780de006417c8e9d0c8d1cfe0828209037a060236ec2710db91cf616381048e3308cc03881e7010a037238ac02d1cf11c4e012806b01de3cba388c72d0dd61c9c6e4870f831e1c361aa81748e17086c6f68aae895300bc2b5819e825f1ae47078df1007e04bc25443eb8ce60faa384c3411c911c1e00183c98ab60f2237fc4d707950136001804c80730cec19e844708ae00e401d87ba8df7170c08240c1895e127c060849c888f12f41cd8446897b2f6c0d58d40889b0eec39b8336885b11345db42b3897a0acc3154345885a13841a246f98a263c4237bc3e102351bc62aa8ee88d3f1a7c74946db835215ca36cc4b508ea3ac413046d3868225b415c8e490bf639121c5c67b0bd50cbe1e5832f0715103e13082f783460992057c40b015d01fe03f807305ee103c3bc46cd87220eea2fdc54f0a9a17ec43541a3814a068c5ca84ba8d8309d452d46b180e60c42355c45308a21aa624886a388c6046a025c5c7009619c2350c01f0abe1a7e13c8187830e098234ec4430be11a6e234801b0ab60db234bc68f0cb91a1e2a685f08a7f0e4429f40b58ab611a41af80b51cdd107e20f842a8d0b09f4130468384f23a4c00682610a9e061a33ac27d0167098c13082b5050e02ca336c27904c609842ac81868ccf09f448346638a121362328c3f10b390ebe2ac8ec707e2084c323841d075e1662325cdbd0b9636ea2d3c0e30616192c2d38225020a0b741708e868c970c2c07182251d9e0412071c28f01c518fe0008567092a114c227850b87163b7c28584eb16e2046a18ac06f06290cb616d832c8c33194c30a418785fa06240c382a302f112de25a8618819b033425b863f0125192618d8327047119162e3854a89ff158427f464185920656131819504c916a67728ef30b523b1a31dc451089e131c246811a8a0b156c2f9801f04c6130e28281188483220c763850b07e2006c0b08557098609042598a17023518b62e3861f1da105160f98144808301045424195854205fc0ca8b47006907fe00e81ff030e062412881048c43153c0f481e703122c4412584ba8c27007c0b3860d87d20c5a305c1af0c7517be27d81128893348c0378c24811b11240464593872229ea2c8c7eb178d163e03a83108ae723340ba456f8b6e137c0e045478a82152a2a2c40511bd150e1cd81af02ea3aec2bc45418e6e1cac29fc37109023a341a6453b8902148a172c44f097e0b9229bc4050e0d14ce2c7865c8a4f0e6c0d78dce8a4b0e4429242d78ec22c243988612818b26d406286f50bb20b5a292c39b17ed03ce7488878814703cc05140ff81fe114a291c39110ee1e6a290cead022514762a5851b872a2c5228ac15913b10c361868f2c8a0b0b84795450184b20a8c08244ff8d1216d227ec2c50cc60c2413244df86161a4a1f7c41707a60f2c00383ef07da0f8c2c18e811cf22934256811a894f0bf40bc4045808a384216cc46d089d08ee16c823a82bf057c2748edd0c410d1625383450f6106c612d81b088870acc25e8e4e825b13cc21f811a810b110c0424125801e01ac19582e90145048e0928123118a04b446041238242048c4af4125923e229c09289168983124c22944bb85b60bfc08244b19426044a254c00102ea0d341338f3e82cf1de42ab8eeb02ce0582250c45d0235))))) (q (q (q (ReplayFast.packedGroup 6 0x30ac2ab811d0a9a187c2e383df005e03f43c887870e56383c3ab87590bba199421584e1182a06bc5228ddf0aea15e40f6811b0b7a0e344a7859a88571534298834d17420e346ef842b070d0f7e1ef8c30825f04742ab855501fe113c229802f0052115436c812f186630c461a83df937a2e92097c11d0052155c2aa812f03c331046298bb1073602ac507412f835205b408e802f005207142aa81e105522ebc6f5839b183604bc37641e18352187c4c581e109c20a34178826704c604a44b0892083c3171c30f81a906fe2994531828d1bd6121c24286f50dda1bcc6e4872b0f1e1d841a781e10c090e5e0d4821b1c350476060811d0b550bce51381d392d62a7a08ec0c10aaa31340e9811d0182141c54e8a9b189e0a5c2538261004e099c5d68a0f144e150c70786eb0b9e0f7c3af41d38182311208ec0c1188a03042d580c10a0e155462685c70c3e0e4424483bb0b7e1cd45d6878f004e047430340c18a0e15cc0e985550182311c6298391091215042918e990dd21dc41ea8455089e1144284849f00ba12b412181a5035e0a840138abb1835090e0ba81730aee099c0f685bd04c604e42cd40c18ae6030461641e19be21d642ee834d09ce18cc1cb87210f4e090a060cc2503a615cc060411d850e129a060c4890722187c74c854108aa1e44227845110f21424060811d093e017425688d883a715cc28382a90aae310461d84890c3e16fc5d38027094e0a1c43c87910e6e0eec1c687870eb21d5c707878b1bb6171c4bb8277052617540d2816f0ce2115422784510a12127c02e8abb182905be2a68027034a067c10c854f04ce05bc1318c15056a0bcc0f081d3186d1756200855702ea15d413385bd1c9a267c61b84570afa310a2dfc1af072a264454f411f804e1eaa01fc11f007d15ce28389070196097c283829704ca15540be80f500b1029e065844b1e66029c0be80f48a0f141c61040f38ee21dbc395878f01e60d32283c507184914fe15e80710a1f190c08243318aaa153422784530c2a1154230813906620d3c2e08eca8a0f143c4e986f50e6e1cac2b9853f0a0d15ce28785730b57155c61e457393a61bb43ab8e0f0dea1cac0d48555072205d41a685790bb231322b8c075067112c625887388a1f3084283828704c206a413381750dca143c61245298b9215f43af450f9b92063410c87670e6215341c8836f0e4615da283c557184513862ab8ba687bf1cb439c839106de0dc43cd83b9069a140c21383df09c2129429445058b9227ea274c1a909621c44272c7390a7d0c6e0d4828d0ae50aa62aa8557187d0a862aa8bae84930c6c19382bf0541026613e8248812f15340828099044a067c280809682fb08b414b80c90c7a098413282a9000e0b0c0be44e3890212fc43844db892a03fa26ac40105a71b4c3448e73091a26a42e08168848717842ee82d30cdd05162a686e90e063bb41218144897307cc3b644b38dd21bd443e400f801e11ca258ce330dd61c3a253c54d081d03f62a6802f014a03f407f40c585460aa413040ab84ce02ac06244a387e20c5a042c075010e0c5c20e829f046625840f3808501bd12760dc8ec481270a94049447b9c3a2af2239c33f1d6511be1cd8aee88b707940b2826285ef153417b43818c3e171c76c40a5805e029426d838088af296c130828f02090a86132866104c60b9c1508104888f0fb408d40b9880202e2219c41b023510b62168433135a176c4d944338bb2175c4d7442d934e26942ea89a2885315342dd84350c223cc21ffc57d0afe365a1fbc6eb1de90ea625881188717131c08d437d84ea3bba1a2c5ed0be612d4758430d8c3e382c43c42f7805e241c14b82f686170e540d583018ece15b2178c1a70ae50b56259833080a70c940298a1c859f302c0f98c76847713ac5b8823a830f061c13142cd87221bbc7488370858f179402b42bb9db600e2156c47314a109de2e3879e80b30a5c02c40e7805a039a12dc5550715095600e868284a715542fd425180161882124c4770a0908ee01783f68133159404c402b80562962105c33f0c8d07f600988a4838f087476041638aae3862040c0210101057e15e8ece818f004c063415b8546129a09ec4210e2904b6259812c827313bc4df4123843a003205bc51108f5027e1c881a90afe18b202fc16908a5016e2d0855280731bc402f803904aa155433985eb055a0b8c08282c50ce61a5a01dc025016d00e610586f10aaa19cc2f582ad00be048c0fe862b09463c7474b82b30b2a00e417185cd0c5e09f40e38553013e00ec18182c9061a059402d856500ce057409c403b8ce615542ca805f0de209f404f80390aa6071c2f581fd1d2e082c1568123061618ac251852d0a6a3c7415982e30b9a18bc330824907e238640bf8e6300b615942b1803a827304e409e885512fa25d44bc897309d2094a09ec13d04ee10cc34c823b02be1eb435982d51312140c4c0413d90b6215c3db885c8077019c01d815d027a21542c9825a8077019c09c8163007619ac0ad82cf120900ee451803b1219058e3d287ad0e2e1acc0b182d50ae220ba0b1c89f0076094209cc8f711ea20ac47c88fb11fa140c2148163027104f609e8277930e26344c2899509ca094a12dc85908b62172128c9eb138a094448542538a061ad2128c2f1059a0aea105c123007216ac35741238de2) (q (ReplayFast.packedGroup 6 0xf1c03a8741027616745c8877f0b76192417b849a827704b40418091000e3c2428484d709d613c420b856300ea13ec3a0833f03da0b8c08c85530b0a16dc0e086490efe33c46658a2d0afa34e2029c091010604b40038f090a12135c27784eb082e158c1c384ad078e01d4037833f0aaa16542ce85c3042e014c12d4083825a020c17d8029082e0f3c0488563167a28fc1c140838ac6105c1e7809b06860bec01483e307160c541a8848f07060e3419f82b90dc23b1c27683d5025a02440418c0117fa0d2c6f8852908222fc2041c09b082e0f3c1ea82fb064204b427d856315f61c9c6e487670276020c63c83ef8862288c153413b823a03da041cafb0e521b0c39386bb01ca11bc04181ab197e04ec089438b8a5a14241d9838286a3105c1e7833f06a2160c7254389932e2bea1a8c091082e158c2db81c10a2e137a197c451060f13341c5409b825a026c1f48d1a813704b40488417079e0f2c0038f090a121bfc275809b1a3504b604884170ac604b41c38f09095a125424883150796131c183811a862b0fb418a412d825a105c00383d3079e133426383e311aa046a096c4170ac63a54096800707a60f3c47084cd062b0f8c08d412d882e158c1c38f090922112c09683ca860f11142b74091860e02440038311194d0c1e20b8563070e3c2425683ef09a6134426583070235024620b80910ac60f3c00383870796132c2688f09095a046c3a583078712126a048c4171d8e0242153c1ab0aed02462b18417062a0a9c15584fb060e001c04883d309961482155c2ab0e010c1e1538315082e13ec784832f142617bc29042a7862a105c27d856300520c1c1c38f09054e12b421f832f088e158c2958a4d086a144c29085c30b0e197c15584ba862b296c18a432f8ac60e1c1a885728123158c20b8e9501210c5627d84170ac60c5474a832f0123001c188809111c2188c23c432f8ac613ec18a8417070e15d40578351065d15d62b184fb062a105c78483870ae61d2c1e5832f09a20e2479845738ac60e1c74a82a7025a13cc24885131e2211e227dc00300020bea18ac417022e04643708315029a285427d83ca8a2f105c05b850d1e12001c1e941b3836606d408244e783e61bac510412581de049223ec3910c6101fe03983e90e8e3bac1b38a1700fe11f2084c62d021209da270c34f13ca1ca41338ddb1bb112de13e826288b705dc4f286e908aa37fc73a8450887b171c32544118c82135a110c221045e00d425d8f0486630af419843df8a9a16d42db85170d250cc617181e485e300a426d42a9857a116a150c5c90b96314a11dc01d0cd907863c480fc82df153413282610cb2015e02b861682b700bc11d41218a12120430f83690722234424f873500ba12b43c788d910f20484143894b12c20992097c28d091203a607488d0823b153c2a68eb7006f307c08e8555006e04bc15482f71866042c62684db092a00a422782a108aa14c2097c12f0b5604bc2ab811d0aaa00dc17b8c310a9a136c31f84950052113c270815b02de0bc20adc26704c2098c60a82911d561b7a097c11d006e04bc055815b0052136c61440ab81261dcc08581a9073614c405587eb05e22e7c372415b825e042c0d485550a9a2eb424a844f02b61b946e489d302df0a1c13084b714a9056e0b9817503da099c5d0826104c6094c19840938dd638cc049412f85ee3082085c7270e5a3724375809383521c3a046c6810d6d00de01b8c2880c71d5c707839b035e1fac5b6404d873602ac2a140478a9a25547028e0d03da10041ea859b088a0e1a01bc11d025e013461684510a9a011c0d281af035200dc14380a5184100de248848b0902155401b811b02d2131c08540379746153401483a3070e10f40338063012600da023c12f009a30b422884810aaa011c26484c7011a042e6138c2f0af609dc615408d823a153414380a5051a3082023c11d025e30b4248848b0aae15542a6811b0216011c143826104ce023430f828d1862150c5d2802907460f7a046c28d1865011e085811d025e1244245811b009a30b422884810aae155402382a9186637ac18d8ed30dea1bb413381ed0e56383c3ab826104c60bf409c8299011a024c151815b06960f54121415b85520e341cd80670541011e30f88790f0e1e4c70787571c6615e40c78c1318620e6c0ba8ba504ce098413186d7008d042e08e812f0922122c08d8411023a30b42aa898f071a30ac30f80fd144a15e2079c61f01e615e205dc75f0ed2383c719870e809b30b408e81e1005204bc05d84550922122c24085570a9a139c30f85c7009a235c61880a501fa1e2c3c38ddb0eae1d6433885dd04ce05bc3328263182a15e42ba80111bbe0e342de811b070e10f421b815a809b187c01480bb08aa1244245854d0ae601341c3838d07460d3408d872708ce1d9c2bc81a9182501362458491017615cc2ab855502da01342338c10809b0dd401484910916282408d80111dce10f4031804d018a070c085831f1cd115ce2e3861f005211542a680a501fa1e443c3872b0eb224441a7834d0bba099c1ea838d0cca098c1c38c110022377c08d843d0876056e031815b0b3500de008803689cf1554615442b8b9615ec3b443df88220e1a0f0c455025e12042ab855507be06a40f088d705522ebc7878dea87bf30b4097811d01761154248848b0aaa) (ReplayFast.packedGroup 6 0x3a4227845508a62f3c05b8795014e0a1c67f83ed042d02de0748d2d08a6113c1798d310db2101c697861f01f233fc2b280b71a462f3c1ca8d2d01d2113c1a0848914360eb41ab855281f302dc6918bcf072a0a3407c44078aba09ec7088263068a0bf432b867b03060b2a1fcc01d0d3d0bce0cb8cef01d202dc6918d2d089e114c22a80a719fe1e5414381a9194a11ac1a88d1885cb26ec4db8ea505ca25b2053c297014e09920cbc0e91a5a113c0cb8217842e34620cbcd311a5a03a42278455016e348c088c39109123a62074c0e9032e0a5c088427f80260112074c0e91a32065c69683410aca394a0d1c5bf04fe0bca074cd310346120405b8d2307f203a469743f9890202dc69183911a5a3a6422a845100721d6a1f7ce771d7605d20d1c287022309840888cef04ca09841338197090202dc0d18d2287a713c426c41a385e62f3c01385650345065e1e98cff0902065c67780b71a460fbc3368ca4832f34b42408cff07a602dc69181a91b5603ac68c8395179e065c65243ef802600845e78d190736259a1e9c0b71a4633fc2408d2d050e09841f78d1907a6157c1fc87091a610fe61468cfe87a70fe469885611a5a0a1c67f8261090202dc69183ef07a634621fcc481050e33fc05b8d2304c20fbc68c8cef03520fe446b8d2e87f334b41308267016e348c2ad846906da00540ba81d3179d0fbe13388d10e5e383c70b8cef022309e465240b7822202dc68c8d2d0ad60f4e1a08e52822333fc69680b71a320444227821788d63292088c1110a9a102465241118682044469783d31c8e33ba088c4950922122c2ad8469049e085c08d40b7822202dc696856b1d410f9e7388104822334b467f81110ac60f9a1f6cf0f13690f9e227845308aa142c2758029179e0e6c2988ca50e4e11846e48767083e0fba088c0b71a5a12546988111008a00746524111822234ba1bfc6730689042e2e88578816f158c6968cef0216044c01780b70902122c248840f1a620a1c149828f0b5e34bc13b88790f0e13740318bcf07160dfc69980970afa343411683311ddd0dfe2648ddf1949042e696834119fe154c085837f1a5e0f4c22780ff08aa00a42988bce87a7120424a88d71a610dfe2d78d2c822f26ec7524111994a33fc2fa833d003a09e4749826105fa0a6419282a3054a060408b81111e7a115475f837f00522f3a1e5ccf719e20e442bd855519e617242a343c796c2152c1c8854119e105be5b0855519e60dd42e48cf119ee05bc36943a788be05c21d1c481019d0e7e2648464871700a408d841f074639e21c2c4950e3e0e141c5805319dd0e2e22783b5073a1a4475241fd874e07f20b7c48d09021c241538bc5029233b473e854911a21ccc7138c9b1e861b0408280cf08a21b8c25f816f02d233bc1e086110b8a100474140cf88aa033a178c19b18cd05261a082f102910a9e67882a719ce0e0c12f8cf70b9233cc3338c9a854f0e2c6768395070606ac1cf8481153e03ac3978739050e1d5c7198261054e10c464d85bd043209f467985c909fe33da1cfc385089e0e0c67985c919ee0e762b0868912da12d4176438b8706152405b8567092a1c7c673844f0a16001c0168c67070a33cc2e48cf70eaa33a4059847512d90e1616c8c9a87070dd467a8cf10b9633dc01c846d19350de639c8e330e5e1d5c0d589b50bf215e21baccf50b8e33ca1b0cde91795068e0d1826086a3063c1c887988693112c52b432f9c62063a190cc73080a34c2176c6151ca2186a175c2ed1e550b8617082fd059505c631d84cd08a1058e1e5840d086501a621d844500d104fe2ad8469166e04fc1af40a9803602a2041c55702c63bac2cc82eb06ed000600f846b02e20d841d0801f000211ac2488361073a0dd41bc86ab023613c40414309803601bc0b34305898e2d320d0c463060e046c0d0845285f70f3c1e8840d060d000622e839f06be0d8400089c08203157c08042f789e61282172c11b095e21a2171c02907090aae00a87a8838312ac35140af891612440e080af0916102c354832e815f02bc18383ca82f305e40ca417b8236238431d4179818a0af4161817902f5093e2ad8ed709de221a11cc46307f1085e1ce8e6f06be000421b8ada83fb0e9408d41c187ce1bda0d0c5090a220f2a02dc05b0b29056e1f983a5002a147a0a6c38d0bc504ee2348038826b16641078305061216e2096c49505ca1c7a089c56b089e056c22940b78ad21c7c24a815b089d026e71981a081231ec40d784bc81070464155811280cb0cfc3574053882e158c19f809b068604b402983d30796001c1c38f09095a019427986af08f1019620b805313be04b4687833f0ac63adc04184170ac6014c1e98007070e3c2425683cb087e0e341ea806f13be026c096834309f61d041d983ed062a10d405b824f0c9208e40a6831d0386019409a811904ce33c44b281f31851020e20b856300a60f4c00383871e1212b41e5843f071a0f54037809b025a0d0c04883b3010615640fe4083869630a469c8cf10afa101a029c12d082e158c0418007070e3c2428484ad0936014c2ac80f680a7014c0968083000e3c24284807502763c240488417067e158c1c384ad1e62154c12d877f042e070212dc26504c21e1451c8616842f0a441a4842882770244041812d000e3c2428484d7082e158c1c384ad09de))) (q (q (ReplayFast.packedGroup 6 0x10ec0b4865a815706a405584b111a102ae6938d0b0afe024c3a183bd11b60f6c25f80ab047e09a415f80b304ba096a186c23d0c710bce02384950da505be67583410aa60e14676816f19d21d54172c07100da319c1918c1e82df15fc0b783c683bb155c0ee4137993a0006000813685c715ec066413788d604dc71d4001800211ac71d86a5089e124426c40b588d202d459b835f0a123cd2127c469166e221c127866285ab102464d41f79e160a1c0fb41dd802a00a474f83a106b60e1a07ac2e3043d011e02380b98676394a023c0b91a3e33ec0238d210b96029c2bd8ceb035210ac44286eb0e1903062bd82ba8173011c05c8cf51a6e0d040538d3f0af634140d480bb0b921abc69d40b9808e029c05c80c11a0e34042bd85cb0ec21cc407a85cb19ce15ec3af83410aa6027c2aa8c211a0601b43638063178d06de5e38c6901ff0d046f4809f1841030605c8047014e030414380ff19e239fc69c857b11a503fe02380a701fe0a1c05381b703ba15ec4e98d2b0dea0e443f841dd814e0d0407982870ec237241a0809f0aa604742418ee4836f0a1c0db857b03520d043578b671a7a1bb437980630eae1e3c5eb8029061906de143834101e6234a0d6c45502ef114409bc75b089d03fe67b857b0b961d8439880ff024f1b3467640ff885638cc14389b5178a15ec1a080290aa603462aa80ff01a233ca060c047014e03046788d3901db06a42158e331bd5030616a80a719ee15ec1a0826104ce154c2aa8cf3051a09dc748804a8173011c053804d0182339c6838d010b961d8439880b901ea0a1c2e587690dd6152c1a0809f1842327400b80ed0736289c0d782671e8102e60268d070b961d843988ce7017203d63668cfc8173013468385cb01721da4375834104c2099c51380ed978e00a472586af01fe340c068c48104ed02e60268d070b9633e43b486eb0ec21b142a5834115ce2b8c145828904c209945c88267013e03d41658177144e06b461082ff03e22f1c18c8de900521b44634878d07ae049c07680b90b75030602680c1050e034409b8e7f11a504de1a0804d01e60aea068c0c1050e01346788cf719d20d042e5842b08f61d7c7198c671be226d45e28de9004a307c1ed8ed516120d2c2008b2319d9030602680c101a239fc0d487611b9237aa068c04d06820344079c6af016103463b486eb01a103060268cf119ee33a41a085cb0ec21d7c6f880c119da1dec202830b18ce2f146f48c1f01ab0f6c3cd40c18b9604dc0db855519e502c62e385cb1a7901362bd857f1a29011e0268d1b009a33ec6758d1f008e0a1c05880c11a3a035468b89d30de61e3c2448878816333ac0d48d1f050e029c684857f03ba0b9468e404d808e0a1c053804d19ea341469b80b101e6344a058cd0506820a1c2bf86af1a7606a436d8f0b110a099c2e981f301660fb46168c731bd22f52026c047014e02c40ee804d05e6340406982c906660354489807119fa141c634832387b614da179c047014e02c40ee804d05c70a1c079c2c904c6099c36d409f87b6378a026c0b1050e01346808d0319f2171c2bf875f0a9609dc0318dff09022f1c229844f097e115446d875d0e4a100467e838d05c50136143804d013e03cc2bf88d30b8e349c1c889d30a821bd2079cd111a1606a41c880f284d331b45e68de918490136134804c85cb171c442404d8aa601342bf82bb0b8e0c6c785826703e602cc08e8c7100d600b474d8ca8809b344404981a90c3e1dcc3c9804d061a00a45e442bb835202ea134c33d0682027e6878d25013e34d2060c5550181077633986af0aaa0d141a0825d057502c6678828719ce02c467482c90eaa244c0388c1f18ce0f6c06a853719d903563aa80070592034c4e0877d046213f44ac8168816316bc6798375068215fc23d827701621d8463384811c4e37244da8bc51bd2114c06a8c1e8183154c0058332808f011c0608d2919ea341468f8d370722098413382f28183011c05380c11a020d0467e8cfb0722087c67c857f0d5e340c32287370775030605381dd19d6346c1a086af0aa634742e380c1043e3422060c3410352345c2bf8eb9072e1d840608c6b06160d820eec0a703ba09a2135c1a90e221e6a0eec1dd043e098413382e50afe0c8c692826b1a690c8e19185c71a4e0e44179ce170a821ba2172cd0b1a2209ae0d4839107dd077635780390682115469281dd0e9109a66788ced06821abc0978cf283ef0984132826704d5011e053804719ea34140d4821f04c209946898267056a15fc70b809d0dca1b9c6168dc91bb6066c65581f718e5011e0238ceb05aa33ea068c0d104c1011e19e80a704d21abc1728d011a06154c2e3861f043e09841328cf904ce15fc2a1804b178e1154014845102d612fc32b804685cb029c13482d583ba0c6a134c33d19ce154c2aa837519e609a40dbc28d0afe11ec13b81b718cd09a610f8ce88443129c2a941758ed21d7c39286eb0eae11545628174842f16f42cc41f7802e37e20cbc6a11d2503e611081ea81d309a4161853e81a3099c70b40cd834e1d843af8dc91c1e02de0c7835503ed029e17980e91a5a113c22980a7002601140cb8f370f2a0a5405b80cd01f2157c22e818704e6041406883a505aa158417640f9816e065c69680e905e6029c0098045089e114c27582e4816f08ec17940a79a5a) (ReplayFast.packedGroup 6 0xde69b80371a4a015c2bf8d0f04561b3c63783231851015e1c884891d32179c22a85c7007234d201bcd37006e343c017833d04420b24149891304c630a4133822d07b6149c25482a903722f4201bc33d0d5e34d42e3802f0afe152c3c683d707b20cf43578d350b8e00bc3178b071606088414382770902121c24286010e4210043a884c51c0900ae014802b006e347c02b80971a7e0d042e4829b1a75025e0538d291a7e15ec0d6875c80af347c69f8029014e025c2e48d3b00ae32aa04bc02f081e0d0404b81451a25025e67a802f1a7e15ec07f8c2d081e0a4c1478113091612441a08cab1c96034404b40578aaa015a01bc02b0052029c01b8d210af6172c2a58737014a345c079c34109121d4c635829b15aa34741438276814b15ec01783410226103c240828704ee0a6c68e408d8f120a1c095828b051228b419a860303e207bc1cc808c806f029c014802b014a0d04093817708aa048407986af0aa604442bd809f0e4a0d8401b859300da28ca090c0290682029c02681110b9610ac2a587650e4a1d7435687370ed61e8c2c98d0b004e103c14d828702420dd430f8381090217741e686350c6e1262088c1111a55049e014802b068200bc2078127028b154c149828f005e08b448782a9012d049e014802f081e0a4c14782870226122c2488481014e00ac052804d04ee049c2aa80b11a2203fc08e809701a232a2093c3411c95034600b82750282264c1c586de814b33ac67b857b0b96152c39b8127068200bc207828701a2392a015c029005633d468f8341014e1abc0b28d3b0aa6344c2bf80a51a520e442a082910a960c840858bd51bd2051461640a59a3e0d0405280a702ca344c2bf85530d5e34ec121816b185a0f6c0f9845b0ba61382085c1af0dd21dc40858a26848715fc04f816b185907862648dde833f171c68e402b805200ac0b2c755059221fc7338007045a067c07ec16503c900ae1a086af0052029c0158d1d1a1215fc1a0855301fa345c2e387610e62122454f827717960a1c013822081fb171c0f0402b8052029c01580fc82431b3469340fd86821abc07e857f1a1634441c884891d321154228844f0c4e048207ec3410d5e03f4124836b0b8e349c1c884891d321504148852308aa1ba43b8840507aa11446388a5d04850dae1a086af01fa154c1b0836b050e08821b5ce6706ea1204229844f097e1154702872508020dac4cf8d2708ae099c02543758ec21cc43ce861f11a2349a1b0c0270b261d843b4854b0a821c943b386eb1a4e1fac5e642499a1634441c885410c8903f61ba8ced0912179a015c3410aa61abc01480a706c209242bf802b06821abc688802f0aa6088407e816b0f0e01dc031800d1792004464f424986821abc2a9811309020d840178221050e0e140b5811d07b607cc07f878d0b8e1ba40a28a4517a505ae1478e670226124401789c1042a0ca40b5822508ae041412e86770cc227bc0b4416b82261244194828f1cce0854254895902d605a402882490a02166a1c2c2771a210d861ba8cf319d215fc0f0c1e10ec104b6143840e81ff0f6c0f98dd303ae1dd422d4057826201542778b6e808f0d0414d40298052015c680855708123272014c057025a339c0238cfb014e341c2bd8d0106b6340c2e4802919fa0e443b08731020e03fc6344029805234021adc5550e1104b602b8d010172015c02380a719f604b41ad80d281ff0e443b0875f0eba03fc3b38e0f0b210d6e3aa800700e201b426d8c6918420c8c67e412d99f20d042a980a70afe04b467e84d505230e442bf814986de1e5c39984551c4e37ba096ce7d0682154c0538149092a18fc38f812d09b61e541ea83db000e00b414882531842186410a8a2a86af0cec2ad8e48813311dc04c834b87f63af21a3c33b0667155c7244319803e11ac71d844f0752124c1e942ab868e1c1c15542f18b9231c2176c50d05d90b4e1ce844e839f10140e783c0853b0fd41b1424796661d4a0acce330d5a0bc202bc0b902b2015c67581a9014e34842bd8d1b068202ec2e486af1a39085e6358de9184505be14e8ca682b3015c02380a702b205bc6788d390af6091c692834b047e15541c881a90d5e1c44005879b07ee0f541ed8773185215dc1038216848f0cf412382d282df015c02380a706821abc2a9802902de029c179857b06310bce2748d2a82df0f2c676415980ae011c053804d02de0bcc1998d0f1a4a06a41c8834b047e15543888e6b0f360d341ed84551852329c13e86850cea05642f887f3052a31bc22182270e250d56200823c869706a42f3834582562212199c341014e01343578319857613a412d42f3867a029c02680290d5e0b4e11f82ba84b734ac2e48d26847f34e4108c5c91a6905be0538cf1005233b41e5870880531254229844f079a3a9428587af1d2a14bc01483b28157385c1aa888480af011c05380ab1a3633c40b78d25042215fc3448391035208fc69a825b050e098402b8e4484b706a41a886db0ba6221211fc0390e22272a0b7c0a7067a1abc2a9816f042303d4687416f8afe329c3448f430d82084414382950db60414133899d0166108463740ab808e029c0b782f301a602ac0d48d170d121b4c1698481091a10041d5823f043213fa055c0a7008e05bc17980a701a60d0435786d309021234169840101ea0d04055423f8b02)) (q (ReplayFast.packedGroup 6 0x1cac0ec89cc8243069c09041f184ce3d0437a40ff81fe379c0f841f7867638a20f8c57f077e1cec3a18e0f0d5a12e20f7c61f0b7d07662408e8d1205074e24488d6839f155c20441cb8afe07620dcccd7036f0ae466c4163835218b205fc0bf02c506be1b28745020906b62ab835e8347086c0d48e3f0165058e2bf8156815f058c26980af08a6114425581a3037233aa0d1c163015e014c0878cec817b134c05e416399e202be05786b1015e058c3068d1a82c702bc3a08d25062e0f5413540af815e1c6c0578c6f02c60c2468d41638346014c692821b1d8e100418640af835e06dc0d684d3015e31ac05ec45308a2118c1f484ab02c502be26983b5043602f4611845306220fa424080af08921d2c20081a9075506e623183e902c506de0d781a309a619042288d0908d6327a0d7c1af036e043c0d641b7836e014c63641b7817a014c61241af835e043c0d141af8346163c0cf41ad985202f463741a38c82343a0cfc0531a15066e04d876882ef07cc0d389c3028505be5b1872e82cf06ac2374165872618c20abc6f50e06066a0aac28d09120cba0a2c8070af104de1628264825311f43744127872618c4090c6e90dea02da088cb2b1815043e54183a30dc5042e00b847280ff01cc309807e821300540b340f9804a1b2a07ac4d308a21a9427a81550e9503ce18a8162817b07cc0ab40a5805600a405285611a6e171c69a854d017a329a05fcdff11b502f6342827d06fd0296014802b014a02ee2b28d00814b00ac05380a501ea0aec2bf8d0e814b00ac678409f99521724656402b8056025e2b08028805700a4015809f012e159468285cb1a0d025e05380290056027c04b857b0aca341a04bc09f005600a40538097036e159409b409782ca025a04fc09f005600a42a680a7014a102465580ed1959029601580bb014a34842e58d1e814b05ac04f81a90056029469483910e2206b41a640a582d6027c0d4802b0b96029469540bb82d6027c0d4802b014e0aec2bd8d3f1a563484052c39106f5027e014812902d633b40158cf719ea029c01485510a9a04842e5857b0ef60cdc3b084050e6e1cac1858c6701f22f146f48c1e805700a4053802b013e02ec2b280a519f502ee2b2809705921d5414f806d18d20c8c610409f814e00a404f802a807311b401c409f90fe099c10f82870db6027a052c54d08121d5443f870713ee0cc417385ad172d027e2a682c90eaa21fc2b18ced05ca33ac204870713ee0cc4173810e812f15942b18cfc805700a42b0809f024e00a42a680a7017a02fc0b7809701760294204802a817705bc2bf81450a96375c39b8dff1bb602ec07981f30f0103ce2a684090aa203cc00a878318b237a460840f38a9a10245da40bb8afe152c39b8cfb01e6347a04bc57f0aa206a40d780bb014a044408580971bd206e4084410b8a9a10240d48395021618b465440bb835215fc05d416f8a9a34242048c9e817f02fc0bb819f02de15340db8469166e12040d141b78aca33ea0cfc5510352067c0d781b7037307cc0fb41b7836e0f2400a801b174506de10b8bca835f15fc20281cf043612fc6ea83aa833f06a40c5803303ee07140f6813b072a347c1bc803907d62a7c36c859f0bee17fc4cd4177817e15fc15d814502df159467d82ab178d05162bf854b0e6e1d7c3ab86b9035e0e5401e8eb9020e293a05fc54d1a1211a41e48b37002a12040d18bc8817b027c0938029014e02fc05e857f028a05942b28d050b8e340a0b2c3910a961d7439b8455020e113c2408a9f0aca06da0a2c57f072215440d482910176100c2028111028a025c6f4810903e60f6c75441458afe0e440a2810b9a7600fc085414583520e44316830b06f22c2c5878727071e1e6c1a68b8107b22e2205ecd131a2202f430f8145072206a405d85790fe21dc205fc127013e00a42a68391073e19cc01c84550db2117c2f68267084a07b405f83eb088205a408d86f900bd05162b28cf881ff15fc0f983db09c1027e0148561024e00a4053816b013e159467e409f9a1615fc2a881a9013e345c09d80d1072e033475c8268813f342c2bf85510a9a03fc0688397019a027a07fcd0b0afe0d0c3398039028a1b6407f85ed0436099c0b283c482d7158c014416593f21bb20a2c6730072115436c8eb5141d049e01481270253159467341278052158405380290ac633b467a838319d215fc2a8854d0ebe152c3b087691be21cdc185809b178a319c6f48c1f01f2048616a8cea81f30f6c16640e980e203a407c82628227015409882d90cf2198a04fc551013e09a2088cc730b8e31c2084cc2b0b8e30b207fcd171a1609a41ed81f30072115427040d19a52171c69340bd9a26171c68840a5833e347a04bcbd50b8e2f4a046ca7707bd015e0588d3b0b9234fa01fc6bd0e6e0e540d7803f153d00de2ab833b1c9500be0e98a44805732ac2e38ca8805302e4017802b00520a5c3d580cb04ca009c01b817d059500de18e831f05fe072c064402f8056097c014402b8052029c0158d371a3633c401b8e7f1a7215ec2a587371a3600bc3668d24805f00bc19e857b0a96346c02b8d0f0f1a0f6c0b78c2880af346c2bd842b005e1d842a584e70f1a30a41eb83d9011a015c637408d805e0cf4364857b160e2c0c3578d35011a09dc08484810252069430080bd0951015e6fc8017194d) (ReplayFast.packedGroup 6 0x4b60078cf08253172c1ce411f811233b207ecc8b0b963232065c5cb06c102c607e808d00c703f4147400f801e0a5c1328225039a047c12f80cb0aca1e141658617063e08d415880c8801f04a41128063070a0de4061800f090212242278455008e347c69f8d3b0afa17243ae400f9dfa030c2b28047025a0b1c058876903de009c007811d06c20d22163cd1f1a7e34ec2e485e683df0224058854b0e6e0dcc1b884010b263b1c6908361023904b62be8d211a7e34f40f7839117ae1504013879102590896112822982fa08a41bc428f8aca0224116828f0eb6113c1e68ea50a1a18a2147c08908a610d457a422586f20894031808d051e1224689428f8252089404680631a26159402383851a22342446881ef0e6a2f243c78027025b04b443c4225844a04a20cec5c70a89018e0948063033a0a3c0e6802b04530a5c13280cb120e3bf43c28f33058e370a0cec06302520224114819d00550a3e0448d28845303f412f8d7c833b06740be808c80c704a4114828f0056022477e82d71a56172c2be84150ebe0d84031839a85af17d4046819c851f04a404483851a2d02362b28179011a280a114c5f5044b00ac061c3810112134c57a80c30d1a26a20cec0891a1504a61bf819d0252047c69b4129873204a41cf819d0aca0cfc35782250aca08a414b840f04c2001c13382e70afa0b5c147838885cf0a3c60042299b7e2ffc073857d05cd089612f8d36833b0e64094839f091206742fa8565067e1abc073839d1a7106762448565067e06740138225194d06762b28bd103de1abc69a412987320e7c0ce82290252361c14b87ab023e09840038bf104ce0a3e3058ae8825305f4094422984be03f46c3419d87320e7c2fa83a1025217d41c8838a8253159403a822d14e607b4046819d034a04a40b9408d845a01d44a182290aca0a3c082808d1df90e8607e8d0e873f014c692439d8afa179a1cdcbcd001e30921ccc3851a350e2e6878d390afa113469b4389980217245fe42e7807e152a148c2e70522360a112ce670d82103c147822481fb1d540038e67045a0b2478a80fd10fd05261c8814885cb1cb4272429385260b942be8d5882630b642718130870f233c153c2a7067109261f48248870b159405c40bf867602fa1c1c5a90aaa0682078c45301e211421c0c56501a503c624084551d31028607880a086ff062c1af402f83e600ba1bcc56500510dd657d8bee86d72bec5fc43618afa087a1afc0bb00510d262738c2e866f30042e58bfe81cf039c32585c91b7d0c6662785cb18a10c162ac820f0b310b4e7948450801f009c007400186320002123c4b50c2906662e48270817f006c0cc409b813602fc39c824684e30e4c2a3424180de184c120424988d63af209fc3e90e0e0c1409f411382260992030cced00c2029a0c8c45d00bd0186673819100c1068619b8912832333c405781a119ee15f40c88075032a15c416182bd099a1554185827704e2189422f85f0832317346ee80f7032232c20d0c1a1015e33da0d0c1a105a6092219ec05d08c209bc28a430b86ca143a169c0750ae2133413b853d19d633cc64d846102e204bc67a4277862a0bea124c57d19d106860578cf7015e15f405c8557081232c41f480751542020e2d08082802b0fa42ab801502b606841b3406180c233b20c8c46d049201743a7406180c2354c13b8d4d0722151c6a683911a860c2c6ab8561196a3d0c1ad8d550b92356473e868905a61b040828a950902170c14384ff04320642185c5cb014a356213bc3491a860cf41858bdf0556355465a846b089e12041468276867b0cf41a4c3471aad0cf62e38d5505562cdc5ef8481072a0de454f43379d8e0fc47728883040e0ca609c893e859b01bc4678339074e0c1a030c06119cd0a9e183815988c205c209fc13f0ef101860308cf1054e33ac3bd82cd0ed210041ea8aa1062e056467442a7815e33dc2e485cb19e60a9c67a42cd8a961cdc39582cc854f155407b4061854e0cdc674832900c205643b443378652042603a806102110ca61538343067e2f145b08e49061633d2153c0af06520a9c1558cf30b9233da194c3291abd0a9e0578cf70b92172c1538be106ae2f8a194c5c90b96356c1ab8d5c86170c2c3b041d783e6075a092c329024901de2ac80e10312080c03b433584763272198c9b708a10cbe0b484fc8647172c06643218b963682186ceb9019a2e9a184c38913690bfe00c876285cf15fc2be8db885cb0a4c6a34285837a38b2044c089050909d60718274850b014c015411384c22e44142831d059500e601c8112822f114c08b844e85ab012c639426984d232642e48c94855f367c2e48da28553080c047800303cd0a6e2bf857b1aed09a62e38268852715fc2bd8d4a852315ec6c7428b876a00aa144c2891b1a171c6c742898b9617246c5427594960f9a134c5cb192d089608282250939094608e870884931554342827d1491090e1218d670b9635a2121c5c90b8e35aa105c5590e11068622e81a0826b156409a41138aaa044a05ac55b0169020e1f48082827b0abc1db407f8aae01fa081c4eb0691039e2fa843c81bb0014128409584160eba02ac55500a9013e0b68220805b158c19e80e7084204f40388233005a16dc06e81e7088a013c04a8102844302bc052421f9bae1d7c6ed8e0f0971085e09081d98e6e)))) (q (q (q (ReplayFast.packedGroup 6 0x22c021c0190042011403480bd014e02fc688809b008631c205fc0190042157c03480bd014e061c133836d08aa0d0411d8e490086327c2bf809b05a901a600c8021008a01a400c823b017e00840228ca8817f029c02680190042157c0c3826706da11541a0823b1c92012c65540b1828a1302050c2c9020d010e010855f030e09b4139836d08ba118c02185c107e6104c1828099826a04da021c11b02d206ec211868d09fa010c08240698042157c044801500d1022e010855f030e09b413980450682080c75b84f90102168c08282c302a10066044823b1946022c05f808b00320d0411d8099002628d413f80a1038e04041c880e08153172405840a19a4231ac05080b1038e029a04cc09901820314045857100320d0404280a90aba03aa054cbd3185602a463840c58ab2022c060815f0ae217341bb858d0406031479c40c1811202642c980190476022c07080c10203029c615811707b614ea070c0a70b9a045c24083710e5e37c45a28c108133022c5e583950132030468e40999a42022c11d816d0b9a172404c80a70ae205e40af837716c2163410182a9018b168c7434099876a15ec04c8116818309ec0c140bf9ce20b2443f826d020d02ae0bc815f03060304154408b8156034405f827f011608ec654408b817e09fc1a0823b018a022c08080e1014d040600c823b0afe048c608408b817e031413f8013003208ec08080a7011632b404f81ef18b104061da8117090204041ed85228203141461740f5820a083c14240bf817e0342075ce49080d02fe11d80bf018a2ed47a281ab01d632aa070c4d3141603d475b40bf815602fc068c0890476328a05fc0c501a208ec0c580bf1951034611d8bb5195a15f40cc40c58476328205fce1104f6098c17e82cb064e0c9416e81c9050102a617286bf02cd028669085c91a39010e11381b101bd006600c823b0152157c0c3827304da08a4050820100da040405f89e90086095c0828a3b058608bc0f140a9803202a4050815504023ce450080c184da0d92054c0a90142080414140a1814202ae11d8c9e8153082c00c804504760822050c095068202846f480ab039a006402280890476082c17c80e1034a06f40df826704e6041410482c504ca1a3c143865d0cca02a46368abd0dda37243ac80c50afe03042ef8da6818b03443b040a996f202a43768e330eb2031404d80a6818b0b9464185df190902860cb8e71051e02240558019008a08ec0c5855905f2038410980c51c26096412580a10b32165c1fe8a0b0daa194c2dc428f832e062c18f82c504c6384c17c4279977a3d146684247978617245e0423999a6172466742299de20b4a104c20901121d6c08b420988a226ec11441fd8b8e0aba081c103048e11fa0cbc559003201140c3827304da065c1048e430209065e00c818704da062c18f81c905f1028603580190412028408240ab8032157c1b6818708ba09cc1368eaf0156065c27e8239099e05a40fe829c8157062c00c80aa8483144c2dc4211980a172c60141dd8b8e17246034197820a082414241619c2601ea034c3e90e8e05841b383b100d23c6a0c9c0030621063e666857b1991060664385c9190505be6bb85c91ae503ee03783e501f5058e14d83ff1add04be053857b17ad007600e827902aa098c13082bd1e7a0a940974155840201b452081810d4e079c13082a30e7e2dfa097c12f1e790516296850905d903766bd80dd1b0904f60298d7a825f3c1c36f412387b60e442918b331c0504463958dff07b637840c940dd825e361a047c203011e037409140eb8722158434480eb050e391430b84810c3a264446840eb831e03ac37684810eae0512083c36502a103066be857f1b5102ae2af83fb04260be458885990102072200fc01f032e0882051c06b07ea028a054c18f031a0a1c10c830e81331204518401f839e007a03fcc490b92311a00fc01f027a01fa04bc0311d81007e03f801f00ea184a00fc0a70132007c0618211018100de0d480aa803f030c0d4803700fe007c19d80a9180228d4649840502aa025c6df40a9835201fc1ca80a918a2041c6498071007f00fc5524037813200dc692856303b900de06180371b5a36c45fb85c905c5041e072816f020d01fe0cb8d0f0186058c00f80990aae0584029838d06763924073807f0afa06a40ff407f803e01fc120811082c7058c04c80c30aae0cec72480e71b021da4719821f13a60a34627411182220e5c1674163869611c42f1838d07f602640618557003e0cec7248f1b0b820a3c6c080e7072e323c0b18c90851f37e46f483b081ef156c07b4111822206a4385828a82231d7c55c8e0f02210a2e64785c9192507fe6d8837b1b7d04f62af801f04f22d7c17f813d03fe0b0c131425f864a0cf203bc00300ed08d6015835e8453022457a42258d1214cc72440c3818633c2054c557003601b41fd8913040e0d9c054859d09ee0b7c33e41ef8afa066a0bec3410ac2154c0be81710a7a0f8417d417d88ba0d6417d412d8836277a094c08900c1047e1da80608187003c044828b00c102c62bd8544813715fc202809a811b05f4058400f870a003a031c6450912146a007c00f19e2018c007811e80c7003c675800f045204b409481ef00c6030c0468ce880c7018c6a341298aca04a40618028825333d467b8489025107be2b283b50051) (ReplayFast.packedGroup 6 0x6411080e7013e35446d780ed1b61027e00c82210722027c39b872b018623440d48a930689027e1da80190ee2152c2bd8d8911ba36fa04dc5650136027600c8cbe8137158c04d809d1b21026e04f809a815f15f4021409f99c2158c2b08cb719c633540d4861f072215e41f7877304ce1f2204ec09b0ac232cc66881d3199d026e2b28cbe812305c40ac846702360c1c260407f940e0f42035c34101f100d60f481eb04c608c401a4069891a05ea02ac5c91a91010e021801900a605aa00bc2fd002e01a408c404380860aec02a406982820b2a02bc1110a950156002801919d9010e0028d25000a03dc027804300aa015c03482cd01fa19d46514069809e010c01c80690682010c01c81b680af01ac065804f00ae01a62e58cda80af17341a081b880ab010c0208ca28087013c12d400580fe0aec03f8019000a02bc03481cd0122010c34284b705fa0b2c1928685096e0bf419f818b05720a62021c043003202bc11f4043803202bc0e680430d0a12dc17080548087010c04e8019015e015c0ab809a80af006405780570e56010c04e8017021601bc00c80af031600c404d80b304ce0c4c0f680fb02e211540868244813b01bc00c80af067e03e4065809f0242027204fc1d90139010e021809f00831a14020874f05b20044168409f803202bc04d8019015e0cfc0598267062607cc068409d97a617245eb4043803202bc03980cb013a027c0af8042813b01cc065833f01f2006405781d902be05a2048c06900fe001404884e9016e02740608157003202bc19f8c930b960ae464840c180de11f205bc069000a01fc04884e9067e37a406086e90dea2f440d380b6818313a419f8de900de05945e8409d803202bc060409b85e231d2048c06900fe001404884e903463182048c091013a1ba43b8809f03521c4408e809a813f1c0c37484b8813b01cc23e4091803202bc04f407f80320514002c005014d010625b827d00aa11b4261400580d203dc048812d0d0a0a1c469812d0cea001401c8c6e800b15543428287096e0ad403f821905fa09f402781cd0072001400b806b026a0ab40208337004a03bc70480d90596146409240418aaa09f400b82ad096e1a1417e8122800b1a1414384b7056a09f400280410b9a06a41358f0b047a36ac1a8809d07b2100c2528459153a1d345c04005809e069c09a809d000a0ae418c4135834e0e4c7a081de825b0aec02784e9047d03fe1ed8ec881a3010c08e8e48812303dc15d806901ee06a41c88091009e13a42aa83430032062c67285cb19c6034413581a30dba0f541ed8c61183203fc24b832b03da08340e187ef0c9a28a207fc019031607141d687ec81370e440d48e170af20d341338e7a8123024409682ba81231ddc04d804f01fe024463240ff81fe0d0402781351bd2085c123412d809e0302091cf430e260b2c727871c822f006411040f78032030a03fcdcd039501a6034807f18d600640d180c2819b01bc1c3407f80fe006403480c30346033408b80190186013c64980190186013c2e5828b01ee3242066c01f0032030c02781cd019a04fc09640cd8032030c027813f0aae1c24134407f80d201fc00c80c30346320462e80cd022f006415d80c2819b0064061804f0072060203fc069022e0334091819b0032030c02780b304ce01fc34d825a80ff086c71e804f062607cc5d482ab00fd048e00f8c5e822f01a408b80190186068c00f8c60822f045c091869b039a007c00c80c3009e04b6089828711a5048e08b812303360064061804f043e303a091c1170336045c00c80c3003e0d846044117803e0064061804f022e1a6c0488c650136337a048c5c90121045e09180190186068c00c80c3009e045c60741238aae0cec2e58019018639240d180190186045c606409199ba026c631406980d2024468d411783e6045c15a81d70dfa383c595409180d20d1c0488123067637a400f8cd5177e338c0d3814d06f5048e027801f19ca338c60c85cb043d02460348090819b007c66a40918032007c65b408b803e329a034c069019a022c04880731942032e1a08122812302440278341019637a40968d951b260c8c5f9412d8682032c6f4803904f1032e01c8091009e305466880cb19a5024600c818b023e00e4096408b811604fc027824e811704ec0aa824e80d303341a08019011602bc039818300d2065c0488de901f205f2048c4a3003202bc0348091032f00641da818b0251060e306808a82fb087c60a40918032062c048830c80d30abc03483208117006401540438086022a0b4c1dd0421048e236827d0aaa1d3c07c869c819b0d6c09180cd02aa006403983411bd203e405781cd0e12044c14381d50239033609180cd02bf01cc18b83e3054d055600c8145876a062c03040cd8246051400c80af019a04b20a2c07302f904de1a08332826b306c2e48c1c819b08e40668bbc825b006465941238ac20064014411784ca0a1c785406580ca134c788860f1505041e266812c811f004c04741018b46165a078c4bf01e103d608285c3060903862ac80e1017e083c15f82730cee0bba075c26d0c9e0982070c26d160103467248ce280330064062c23b194d030667285c919c102fe2ac80f4814335d47a28bec81170a8462a40698b9a07f2021c5c90b8e315a00cc0d1003200842af818704da09cc02180a10032)) (q (ReplayFast.packedGroup 6 0x1f400880f7005a01d401f8006805b014c0168ca3003e345a016c011000e00cc042838300ea03dc25986bd00a6069c636846f1849004602980f7009e00b401e857d00221cac0398cdb191a0c5c00f83d500b63652039c03d002215f407b804f000e32b403b8165000601cc0464011800e03dc0d3801080ef03dc027803d0afa32b400f80931b3900f6016805300ee316c6638073083a00f43bc8cc480ef00b40298007003e01dc6b68c7d062e0f540458d7d051a0c22045c31707c6024409e4077803e00b400380f700ee31ec10b8c7e80ef007c01e80a1062e0f8c0488d70807b001c07b81a700e6049a016c18b000e00cc02980ad006203dc027803d0afa086c656802d0216007c0f9808f18a2085c03b403d993e062c003803300a602b4018810b003e014c07b804f015e022c61c8d71000e039407b81a7072607e401e812b0d721cbc4e640af80a6342c00f8d09000e085c07b40838682155c3bc813f0106154a050c0070066028204fc22d02a1023e003857d190e05dc621408d8afa001c0d3839318ea086c0a181f11c79022e6bd857d1b61016e003803306ea15f41b5402d86a6001a00ac05b0aa5004637486f515ae07440c64007802a00b4003808f002200aa03ec019005500d604f8034800f0044003812e805b0044016802b8056016c014407798920224628402d802a01c400180110406156403b8b11005a02ec0a8402d80220064016801500e201dc16d85590006080c58882c3017d00b603e8011000e00b45f4407d80220054007821d045608b46db863d02a2097403b40139b6e003a008c01107060052008c07d00260044680407d802a01e600780751b6d004e00a8011011a004c0338bc6802301e400c8011002a022c084807d1a35022e00a8019018601d477f8015003201e4008839f00fb0e0c033c075020e09dc29e807d02f210bc02e806680f3006402980c3002a01d403c805b17ee3bfc05c8bf480f3006400a80c300ea01e477f810700ea09dc29a8195085e0b0c15e830b04be2ef4043c3e908ba06b203cc053179900460088013804a0052008c0150466004c03c80870116004460b408b800e00542bd8011183901e6003801500f215ec7728bb280f300547728baa8027001c009812e805b15ec5f54013802a01c40fb8079056e07b4016800f000e0044009857b014d004e66f8cc31972334c07f8cda8023004407483250025021e14f82c304661c4a009c26f010d001e00386410029001e00380a5002a080c2ac8b1100061d52003c007014a005405780130116080c2ac81510006061411181c88027004c101855902a2062405dc27306c902be1648014800f029400a81fb000e02ec057824c8177038c0524007802a029400380bb036a3c5205dc015014a07ec0578151045a0052057c2c10e79022e50c830b063e06ba03fc33108a2114c4dd8050802b022c08b808b0032005403f8089015e0a4c6bc80c10522158405d40c18722006414981a906f502ee0d4839105ca15043758e330ee205cc1e28577147a08f2057c07f002a02bc045801903160ed409484e9033d005600a807f815e343a00ac0af011601fc057808b002a2fb400f8bba802b005468440af811615f469c80190afa030c049ccad003e348404482f28117022c007809301b6022a049c08b015e024c2bf8bc88167399c13a8009028d02be04580af01271594049800e815f022c00785651d422fea049c559018d022e67c808b0125026e0c8844e812715fc053408b99f215f46838bc7011633ec00a8d008117014c67e810f1a01021e0998f3c80ff063c00f8162800b006465a8cb10afe0012036c54d1e01016e05d808b1a36016c2b080bb0196013c73f405b819602ec2b085630136016c036804f0a9a01fc0578093010d02be6d8857b1b49021e3b9872d03520e4406a834d0af236d422a85fd0dca02ca03fc1a902ea0e44692405b80b615842b1809b0176032c03681a9009e01fc1c88087015e07fa043c3910352361c0438e1706021b92043cb5d16b6173413380870dea1ee2043c3910e6e1cac468838f06de1e6c1a68503084e0f7420c407f809e021c6d8405b8ac2158c04d80bb0aa2032c036804f0a9a02dc03a83f7154a00946d7872d0d7a32240b38bf7063603041a783d5079e016c33c807e8183099c22a868701823352036c04f01a236bc6d88c45015e35ec03683f708560e0c6d240d18352013c2a6839102ea034462880af0af630e405b8c4a81a30e440d480d100de18c43748ec706aa05ca068c3910352013c6c0806d1afe0fdc22a87390e5a1dcc1dc8579016636d42fe86e4819703dc05d40c185660bd2059ce170352099c2bc861d0d0d027e15e82c30615021e057813c8077107401d402584660a7c042841d010e0094382409b8176158c2b0809b003236446a78d9b03a6366204dc0190ac6158404d8dad1b76356c1c8804f0352192c6de80af1b0a02dc6d9857b0ebe1d843ab856c8137026c00c85630ac2159404f80b300c2013c0d4839103fe02bc06e80b703a636d205bc39100ea3bea059c0190ac615842b28d511b5e369402781a91b6202cc1f7862d1cee099c2be87710ee635ec39586eb1c6609841318075069a0bf415e887d08aa0c2c36b8bf6816700646a8804f1b6236bc29280110636099c057826104c635ec17e8299057a0a941c18f3c813f) (ReplayFast.packedGroup 6 0x54681803f17c900ce0018043002a3592018c00d010a029a016c043002a33ea014c00300860e14014402b804e0d0401580030086027a013c0070019000e016800d0066004c0018d61003a35d4008803b0062009c2b28047081e35cc30f8287091201da018c03300060034009802d1ac22fb400e80471aea00fc6b9402d800600340088013068200e468380070062172c0164039801a0e440238031010500ce1c281cf0006004c65d4031800600440098289003a00e468340038062014470780030026006401981cf196100ce018800d000e00c400c818b0026024c01a4031803200340088013006200cc0b784e900aa352a019c011002600c409b8288806300640c5800d00260224018803300c213a4684403b9aee172c6ba40178022004c25b827d0d0a11b400b400d801a022400980431a1500de00880490272098a015c147001d003600a800c803b0a5c483801d001d00460088037017a00aa002c005195d00de0088b570aae1024010836d006e117401d80e102b60cba01dc011004203ac738855706da117401d805f07e617041b180f50872026201dc011007600840758e710aae0db422584fd041e03d4082807b07e60bdc04081f50496090201dc38500230d040088147002208ec00c8c9c8023030c01d800f0022013c0448cfd005634143718489019d004601584d31506019400884c1091a0784079403b801e013c67d4033876a00ca01cc5c91a0500de0a582e9153100d66a080431a89008e0118c9c806700e4012c023008e3272011c0130086327a009c01b020e01d41c1803504ee10bc04e808700020064012818b01120134009401b80fa0002009c023012d0006009800f1a0202240008cfc801b022467e40018002016467d4001800200cc01d80a7008a00f400d845108a600342098423038100362288233056e0d1c14f8071068200dc34686550d2a003438c835d00da034a01bc65b0b1216e200dc233053e12fc32c801b090200dc200805a806f00dc1b9405b84660adc14f820700b5006e32c844f013611ac06b801b0826016a01ec0311a06341c2e4803d0e6e00ec0538001008a0adc14f82b5046600cc1ca80910902114c25f8073040e19fc29c805b8b7217a44b080de800300ec0538001008a00046348059068200ec0538cbd011e340c02d8d07011635947a1837d05920d9411281e480b70004634803b014e016465e808f0152340a000c07100b200ec02d8be517721d54000405b80b201c40fb834101f232f202cc05b0016017402c8c69046e00ec0318d0680b70164634805d0076016c03380638b9200e4681405b80b231a4038805d00d60adc01d80a700c60f6c02d4067846e341a02ec03b014e016463482b7072201741038c1280bb03c403f405b840e2e9202cc03b014e1014046404d804a019a01dc0791a0201e401d85550b52010464e403b80ba01e403a83111a0e340c2e480ab014201643758173009a06840838277032a00d42c6809d00b605746f281db0076019a050c089023d01760f6804d0b1a016e03a81e903ce0ce409c8100809b01e468180750622341c2e48029015606842a6805b020e028429a805d01460294230844f0c4e030c02681ed03ce02b426f8583078616ca026c04d04ce045428a82eb040a10b2056caa100ea079c19481e8814b01e464e40a38a6a114422984611411028603a827680b701e468180a1005201d41888d070b9201d419c84c7097e153405882770a7a05640b884550206016c33f83d500e62a8415a85b102fd028603c809f805233ea002c3690009027629a825e8037006c05140818042155c040858b02c20622025c09d1982099c0188d030abe00841b68455009502762af8708808b00c46818c690aae073c384808b198100de6fb8044806304ec1ab84690112113c2288509093e10bc0184003800600da021c0030085015e00180568127000c15d409180061472047c0030261023600181488117000c0ce408580061512041c0030a8d01fe0018e0280ef000c3ce404b8006012a039c0030f41018e0018b0880b7000c4b8405980061da2028c0030ebd01360018954808b000c1e0402984923272005c00304e100266f4800b0052002412a8341008a0274014c33f0aa200a2022c54f0aa2031c007401d84e609ec02c801d04c900fe0018062807b000c2a54031827e02d2017c01518d200bc00f8c58805f00bc00a8c68805f02246368c6b003213a4061401d8b4e0c0c0d980c8802b053c007401189a601fc4d540078eee000e0038003009a004400383b501660292008c0070afe004467c40038006001c1da80110469004e0098334800f029c00a800f00a6004467e8015001e00446808007014e00c43718a8308aa120444080a700622a0c240871b017a0054029800f00c2007400880071ac200bc6184031802a003c01e801d814e19040538053000e00cc00a800f010a00c41c18075006a3b0400e8571020e09dc04184c704be008a00ec015001e00446804015802a000e00e80030022327200ac0150ab2029c00883f902a61594661857d197500560538559047600fc0538559067e005201fc0bd09a6064c3718a8309fa011407589b7137612ac028820f062a167200ec0070066007201ec0111a0e15f467c402d8572358a009c00f0007080c2ac80130006062404f800f043a07ec196863c8023))) (q (q (ReplayFast.packedGroup 3 0x34042800b005e00241058bd8800f00440018043000a00746838d030b92004c00380a7002a009c38485570046015c01a4023800a009c00e80030086340c00880231a0d009e1288004804717241b04007800a00740088003008600540508d071a0617241b080290006010c002801d0022341c68185c9001a001c61840158416001600880030086001400a8242800b009c00180050059008618e832505963a22002c3850aae001401081870006010c0e7804a800b073c01580030086008c6098003008600340088d07039e004c1b08004804700440188eaf001e073c01140318056009c0018043001a00c401780090066) (ReplayFast.packedGroup 2 0xc00b8040800700440098005000e000c053806f11060fc476380950042133426380370012044c14a82150ca2166c2a682530876169403486148013001400180a7019a001a001c00300860ed4004816d046900260028137001200140018043003a082c6a040098006010c002801d1a06001c0088d070b92)) (q (ReplayFast.packedGroup 1 0x400380031a3500060058001003e0022003c00b0036000400c80c300a602dc003400b8006343a004c003194d001e0018d24800b3404001c003004a) (ReplayFast.packedGroup 0 0x8005001e000c06240018086))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26140 : (runProg 6 (evenMask 217) (s26140,get4 s26140 0) p26140).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [15] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 60] [15] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6299 := (m.poolC false [12, 18] [63] 0 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 60] [15] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6705 := (m.poolC false [57, 60] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h52 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u11 (R u9 (R u1 Z408 1) 9) 11)
  have u13 := (R u11 (R u9 (R u1 Z417 1) 9) 11)
  have u25 := (R u11 (R u9 (R u1 Z420 1) 9) 11)
  have u41 := (R u11 (R u9 (R u1 Z421 1) 9) 11)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s26140 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z4652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1127,Z5745,Z1127,Z1127⟩,⟨Z1977,(R Z6868 u41 41),Z1977,Z1977⟩,Z3018⟩,⟨⟨Z267,Z4896,Z267,Z267⟩,⟨Z1351,Z5998,Z1351,Z1351⟩,⟨Z2189,(R Z7130 u41 41),Z2189,Z2189⟩,Z3223⟩,⟨⟨Z404,Z5107,Z404,Z404⟩,⟨(R u96 Z1601 96),(R (R Z6320 u13 13) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2405 48),(R (R (R Z7416 u13 13) u41 41) u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3521⟩,⟨⟨(R Z930 u81 81),Z5393,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1810,(R Z6604 u41 41),Z1810,Z1810⟩,⟨(R u118 Z2771 118),(R Z7660 u41 41),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4746,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,Z5784,Z1177,Z1177⟩,⟨(R u119 Z2022 119),(R (R Z6933 u13 13) u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R u52 Z3060 52)⟩,⟨⟨Z294,Z4918,Z294,Z294⟩,⟨(R u96 Z1440 96),Z6096,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2241 u75 75),(R (R (R Z7192 u10 10) u13 13) u77 77),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨(R u11 Z518 11),Z5205,(R u11 Z518 11),(R u11 Z518 11)⟩,⟨(R u96 Z1646 96),Z6362,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2464 48),(R (R Z7452 u13 13) u77 77),(R u48 Z2464 48),(R u48 Z2464 48)⟩,Z3618⟩,⟨⟨(R Z986 u81 81),Z5422,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1848,(R Z6714 u10 10),Z1848,Z1848⟩,⟨(R u119 Z2819 119),Z7767,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3869⟩⟩,⟨⟨⟨Z172,Z4769,Z172,Z172⟩,⟨(R u32 Z1215 32),Z5836,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2070 112),Z6999,(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3115⟩,⟨⟨Z329,Z4940,Z329,Z329⟩,⟨Z1501,Z6168,Z1501,Z1501⟩,⟨Z2303,(R Z7225 u10 10),Z2303,Z2303⟩,Z3373⟩,⟨⟨Z714,Z5265,Z714,Z714⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6412,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2483 112),Z7491,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3668⟩,⟨⟨Z1036,Z5541,Z1036,Z1036⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z6761 u10 10),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u119 (R u118 Z2869 118) 119),Z3988⟩⟩,⟨⟨⟨Z189,Z4805,Z189,Z189⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R Z5895 u13 13) u77 77),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨Z2166,(R (R Z7046 u10 10) u41 41),Z2166,Z2166⟩,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨Z351,Z5056,Z351,Z351⟩,⟨(R u96 Z1549 96),(R (R Z6296 u13 13) u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2359 48),(R (R Z7275 u10 10) u41 41),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3465⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5359,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1760,Z6484,Z1760,Z1760⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7568,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3767⟩,⟨⟨Z1082,Z5695,Z1082,Z1082⟩,⟨Z1951,Z6803,Z1951,Z1951⟩,(R Z2970 u50 50),Z4212⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4720,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1133,Z5749,Z1133,Z1133⟩,⟨(R Z2002 u55 55),(R Z6884 u10 10),(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3031⟩,⟨⟨Z276,Z4904,Z276,Z276⟩,⟨(R u11 Z1370 11),Z6022,(R u11 Z1370 11),(R u11 Z1370 11)⟩,⟨(R u11 Z2209 11),(R Z7138 u41 41),(R u11 Z2209 11),(R u11 Z2209 11)⟩,(R u119 Z3248 119)⟩,⟨⟨Z499,Z5147,Z499,Z499⟩,⟨(R u96 Z1605 96),(R (R (R Z6324 u13 13) u41 41) u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R (R Z7424 u13 13) u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3530⟩,⟨⟨(R Z934 u81 81),Z5404,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1815,Z6624,Z1815,Z1815⟩,⟨(R u118 Z2775 118),(R Z7672 u41 41),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4751,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1185,Z5788,Z1185,Z1185⟩,⟨(R u48 Z2035 48),(R (R (R Z6939 u13 13) u41 41) u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3101⟩,⟨⟨Z298,Z4922,Z298,Z298⟩,⟨(R u96 Z1450 96),Z6113,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R (R (R Z7199 u10 10) u13 13) u77 77),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3322⟩,⟨⟨(R u11 (R u9 Z525 9) 11),Z5225,(R u11 (R u9 Z525 9) 11),(R u11 (R u9 Z525 9) 11)⟩,⟨(R u96 Z1650 96),Z6370,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2471 48),(R (R Z7459 u13 13) u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3635⟩,⟨⟨(R u52 Z993 52),Z5478,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨(R Z1865 u116 116),Z6722,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u119 Z2823 119),Z7774,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3875⟩⟩,⟨⟨⟨Z176,Z4774,Z176,Z176⟩,⟨(R u96 Z1229 96),Z5857,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2076 112),Z7008,(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3120⟩,⟨⟨Z334,Z4957,Z334,Z334⟩,⟨(R u89 Z1510 89),(R Z6182 u10 10),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2327,(R Z7230 u10 10),Z2327,Z2327⟩,Z3390⟩,⟨⟨(R Z719 u77 77),Z5271,(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6437,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u49 Z2499 49),Z7509,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3686⟩,⟨⟨(R Z1040 u116 116),Z5565,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1912,(R (R Z6781 u13 13) u77 77),Z1912,Z1912⟩,(R u49 Z2898 49),Z4032⟩⟩,⟨⟨⟨Z193,Z4851,Z193,Z193⟩,⟨(R (R Z1330 u10 10) u25 25),Z5960,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨Z2170,(R (R Z7069 u13 13) u77 77),Z2170,Z2170⟩,(R Z3179 u54 54)⟩,⟨⟨Z377,Z5064,Z377,Z377⟩,⟨(R u96 Z1559 96),(R (R Z6300 u13 13) u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2364 48),(R (R Z7399 u13 13) u77 77),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3495⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5368,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1765,Z6540,Z1765,Z1765⟩,⟨(R u113 Z2616 113),Z7631,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩,⟨⟨(R (R Z1093 u81 81) u117 117),Z5707,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R u118 Z1956 118),Z6810,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2991,Z4232⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4735,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u118 Z1139 118),Z5758,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u119 Z2009 119),(R (R (R Z6902 u10 10) u13 13) u77 77),(R u119 Z2009 119),(R u119 Z2009 119)⟩,Z3044⟩,⟨⟨Z283,Z4908,Z283,Z283⟩,⟨(R u89 Z1390 89),Z6061,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2226,(R Z7156 u41 41),Z2226,Z2226⟩,(R u119 Z3254 119)⟩,⟨⟨(R Z506 u73 73),Z5167,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨(R u32 Z1630 32),(R (R Z6340 u13 13) u77 77),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u112 Z2432 112),(R (R Z7431 u13 13) u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3566⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5410,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u52 Z1821 52),(R Z6648 u41 41),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u118 Z2779 118),(R Z7734 u41 41),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3856⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4759,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R u119 Z1189 119),Z5810,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨(R u48 Z2045 48),Z6961,(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3106⟩,⟨⟨Z309,Z4927,Z309,Z309⟩,⟨(R u96 Z1457 96),Z6129,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R Z7203 u10 10),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3333⟩,⟨⟨(R Z591 u10 10),Z5238,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1654 96),Z6390,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2475 112),(R (R Z7466 u13 13) u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3644⟩,⟨⟨Z1010,Z5505,Z1010,Z1010⟩,⟨(R Z1869 u116 116),Z6729,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 Z2833 119),(R Z7781 u41 41),(R u119 Z2833 119),(R u119 Z2833 119)⟩,Z3880⟩⟩,⟨⟨⟨Z181,Z4780,Z181,Z181⟩,⟨(R u96 Z1238 96),Z5865,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7021 u41 41),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3131⟩,⟨⟨Z341,Z5007,Z341,Z341⟩,⟨(R u32 Z1530 32),(R (R Z6205 u10 10) u41 41),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2335,(R Z7255 u10 10),Z2335,Z2335⟩,Z3397⟩,⟨⟨(R Z748 u13 13),Z5309,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1749,Z6448,Z1749,Z1749⟩,⟨(R u113 Z2513 113),(R Z7532 u41 41),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3735⟩,⟨⟨Z1046,Z5647,Z1046,Z1046⟩,⟨(R Z1922 u117 117),(R (R (R Z6786 u13 13) u41 41) u77 77),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2950,Z4124⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4860,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u89 Z1337 89),Z5974,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2177,(R (R Z7079 u13 13) u77 77),Z2177,Z2177⟩,(R Z3184 u54 54)⟩,⟨⟨Z382,Z5070,Z382,Z382⟩,⟨(R u32 Z1574 32),(R (R Z6309 u13 13) u77 77),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z7404 u13 13) u41 41) u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3501⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5372,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6568,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2647 52),(R Z7645 u41 41),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3799⟩,⟨⟨Z1100,Z5724,Z1100,Z1100⟩,⟨(R u118 Z1960 118),(R Z6822 u41 41),(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z2996 u121 121),Z4404⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4740,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1148,Z5775,Z1148,Z1148⟩,⟨Z2016,(R (R Z6910 u10 10) u41 41),Z2016,Z2016⟩,(R Z3049 u121 121)⟩,⟨⟨Z288,Z4913,Z288,Z288⟩,⟨(R Z1411 u75 75),Z6068,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R Z2237 u75 75),Z7172,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨(R Z510 u73 73),Z5198,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u32 Z1642 32),Z6349,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2436 112),(R (R Z7445 u13 13) u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3613⟩,⟨⟨Z979,Z5415,Z979,Z979⟩,⟨(R u52 Z1832 52),Z6705,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7751 u41 41),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3861⟩⟩,⟨⟨⟨Z160,Z4763,Z160,Z160⟩,⟨Z1195,Z5830,Z1195,Z1195⟩,⟨(R u112 Z2061 112),(R Z6975 u41 41),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3111⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4933,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1481,(R Z6144 u41 41),Z1481,Z1481⟩,⟨(R u112 Z2285 112),(R Z7214 u10 10),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3351⟩,⟨⟨Z617,Z5258,Z617,Z617⟩,⟨(R u96 Z1658 96),Z6400,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2479 112),(R (R (R Z7473 u13 13) u41 41) u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3651⟩,⟨⟨Z1021,Z5537,Z1021,Z1021⟩,⟨Z1874,(R Z6751 u10 10),Z1874,Z1874⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7817,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3885⟩⟩,⟨⟨⟨Z185,Z4792,Z185,Z185⟩,⟨(R u96 Z1245 96),Z5869,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2159 u10 10) u41 41),(R (R (R Z7038 u10 10) u13 13) u77 77),(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,Z3147⟩,⟨⟨Z347,Z5018,Z347,Z347⟩,⟨(R u32 Z1535 32),(R Z6226 u10 10),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2345 u77 77),(R Z7263 u10 10),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3437⟩,⟨⟨(R Z775 u75 75),Z5335,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1755,Z6464,Z1755,Z1755⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7545,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3761⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5668,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1929,Z6793,Z1929,Z1929⟩,Z2962,Z4192⟩⟩,⟨⟨⟨Z247,Z4868,Z247,Z247⟩,⟨(R u89 Z1341 89),Z5982,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨Z2183,(R Z7100 u41 41),Z2183,Z2183⟩,(R u118 Z3201 118)⟩,⟨⟨Z391,Z5081,Z391,Z391⟩,⟨(R u32 Z1581 32),(R (R Z6314 u13 13) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2388 112),(R (R Z7411 u13 13) u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3509⟩,⟨⟨Z920,Z5378,Z920,Z920⟩,⟨Z1799,Z6596,Z1799,Z1799⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7652,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3828⟩,⟨⟨(R Z1119 u54 54),Z5731,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1968,Z6855,Z1968,Z1968⟩,Z3003,Z4568⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4688,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u118 Z1128 118),Z5746,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1988,Z6881,Z1988,Z1988⟩,(R Z3020 u51 51)⟩,⟨⟨(R (R Z269 u2 2) u5 5),Z4897,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨Z1353,Z6000,Z1353,Z1353⟩,⟨Z2197,Z7134,Z2197,Z2197⟩,Z3224⟩,⟨⟨Z405,Z5139,Z405,Z405⟩,⟨(R u96 Z1602 96),(R (R (R Z6321 u13 13) u41 41) u77 77),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2406 48),(R (R Z7420 u13 13) u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3524⟩,⟨⟨(R Z931 u81 81),Z5394,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1812,Z6617,Z1812,Z1812⟩,⟨(R u118 Z2772 118),Z7665,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3847⟩⟩,⟨⟨⟨Z87,Z4747,Z87,Z87⟩,⟨(R u119 Z1178 119),Z5785,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨(R u119 Z2023 119),(R (R Z6936 u13 13) u77 77),(R u119 Z2023 119),(R u119 Z2023 119)⟩,Z3075⟩,⟨⟨Z295,Z4919,Z295,Z295⟩,⟨(R u96 Z1444 96),Z6097,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2242,(R (R (R Z7193 u10 10) u13 13) u77 77),Z2242,Z2242⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨(R u11 Z519 11),Z5212,(R u11 Z519 11),(R u11 Z519 11)⟩,⟨(R u96 Z1647 96),Z6364,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2465 48),(R (R Z7453 u13 13) u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3619⟩,⟨⟨(R Z988 u81 81),Z5436,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1851,(R (R Z6716 u13 13) u77 77),Z1851,Z1851⟩,⟨(R u119 Z2820 119),Z7768,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3870⟩⟩,⟨⟨⟨Z173,Z4770,Z173,Z173⟩,⟨(R u32 Z1218 32),Z5837,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2071 112),Z7000,(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3117⟩,⟨⟨Z330,Z4942,Z330,Z330⟩,⟨(R u89 Z1503 89),(R (R (R Z6174 u10 10) u13 13) u77 77),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2309,(R Z7226 u10 10),Z2309,Z2309⟩,Z3375⟩,⟨⟨Z715,Z5266,Z715,Z715⟩,⟨Z1712,Z6418,Z1712,Z1712⟩,⟨(R u112 Z2484 112),Z7493,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3670⟩,⟨⟨(R Z1037 u116 116),Z5543,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1899,(R Z6763 u10 10),Z1899,Z1899⟩,(R u119 (R u118 Z2870 118) 119),Z3992⟩⟩,⟨⟨⟨Z190,Z4816,Z190,Z190⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5953,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2167,(R Z7050 u10 10),Z2167,Z2167⟩,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨Z352,Z5057,Z352,Z352⟩,⟨(R u96 Z1556 96),(R (R Z6297 u13 13) u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2360 48),(R (R Z7276 u10 10) u41 41),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3488⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5360,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1761,Z6488,Z1761,Z1761⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7576,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3769⟩,⟨⟨(R Z1089 u81 81),Z5702,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R u118 Z1953 118),Z6804,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2985,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u118 Z1134 118),Z5750,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2004,(R Z6894 u41 41),Z2004,Z2004⟩,Z3032⟩,⟨⟨Z277,Z4905,Z277,Z277⟩,⟨(R u11 Z1379 11),(R (R Z6041 u13 13) u77 77),(R u11 Z1379 11),(R u11 Z1379 11)⟩,⟨Z2217,Z7143,Z2217,Z2217⟩,Z3250⟩,⟨⟨Z501,Z5153,Z501,Z501⟩,⟨(R u96 Z1607 96),(R (R Z6337 u13 13) u77 77),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2429 112),(R (R Z7425 u13 13) u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3531⟩,⟨⟨Z936,Z5405,Z936,Z936⟩,⟨Z1817,Z6625,Z1817,Z1817⟩,⟨(R u118 Z2776 118),Z7685,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3853⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4752,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,Z5791,Z1186,Z1186⟩,⟨(R u48 Z2039 48),(R (R Z6943 u13 13) u77 77),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R Z3103 u116 116)⟩,⟨⟨Z299,Z4923,Z299,Z299⟩,⟨(R u96 Z1451 96),Z6114,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R (R (R Z7200 u10 10) u13 13) u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3326⟩,⟨⟨(R u11 (R u9 Z528 9) 11),Z5226,(R u11 (R u9 Z528 9) 11),(R u11 (R u9 Z528 9) 11)⟩,⟨(R u96 Z1651 96),Z6372,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2472 112),(R (R Z7460 u13 13) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3639⟩,⟨⟨(R u52 Z999 52),Z5483,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1866,Z6723,Z1866,Z1866⟩,⟨(R u119 Z2830 119),Z7775,(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3876⟩⟩,⟨⟨⟨Z177,Z4775,Z177,Z177⟩,⟨(R u96 Z1232 96),Z5859,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2110,(R Z7009 u41 41),Z2110,Z2110⟩,Z3121⟩,⟨⟨Z335,Z4993,Z335,Z335⟩,⟨(R Z1516 u77 77),(R Z6184 u10 10),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨Z2329,(R (R Z7231 u10 10) u41 41),Z2329,Z2329⟩,Z3393⟩,⟨⟨(R Z720 u77 77),Z5274,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6440,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7511,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3708⟩,⟨⟨(R Z1041 u116 116),Z5583,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1918 u117 117),(R (R Z6783 u13 13) u77 77),(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u49 Z2904 49),Z4052⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1333 u10 10),(R Z5962 u10 10),(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2171,(R (R Z7072 u13 13) u77 77),Z2171,Z2171⟩,(R Z3180 u54 54)⟩,⟨⟨Z378,Z5065,Z378,Z378⟩,⟨(R u96 Z1560 96),(R (R Z6301 u13 13) u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2375 112),(R (R Z7401 u13 13) u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3496⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5369,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1770,(R Z6541 u41 41),Z1770,Z1770⟩,⟨(R u113 Z2617 113),Z7632,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩,⟨⟨(R (R Z1094 u81 81) u117 117),Z5713,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨Z1957,Z6817,Z1957,Z1957⟩,(R Z2993 u121 121),Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4736,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u118 Z1140 118),Z5760,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u119 Z2013 119),(R Z6904 u10 10),(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3045⟩,⟨⟨Z284,Z4910,Z284,Z284⟩,⟨(R u89 Z1397 89),Z6062,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2227,(R Z7157 u41 41),Z2227,Z2227⟩,Z3260⟩,⟨⟨(R Z507 u73 73),Z5189,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨(R u32 Z1634 32),(R (R Z6342 u13 13) u77 77),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2433 112),(R (R Z7432 u13 13) u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3568⟩,⟨⟨Z967,Z5411,Z967,Z967⟩,⟨Z1822,(R Z6649 u41 41),Z1822,Z1822⟩,⟨(R u118 Z2780 118),Z7739,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3857⟩⟩,⟨⟨⟨Z141,Z4760,Z141,Z141⟩,⟨(R u119 Z1190 119),Z5813,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R u48 Z2048 48),Z6968,(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3107⟩,⟨⟨Z310,Z4928,Z310,Z310⟩,⟨(R u96 Z1458 96),Z6134,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R Z7205 u10 10),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3335⟩,⟨⟨Z605,Z5240,Z605,Z605⟩,⟨(R u96 Z1655 96),Z6392,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2476 112),(R (R Z7467 u13 13) u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3645⟩,⟨⟨Z1016,Z5506,Z1016,Z1016⟩,⟨(R Z1870 u116 116),Z6730,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R Z7800 u41 41),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3881⟩⟩,⟨⟨⟨Z182,Z4782,Z182,Z182⟩,⟨(R u96 Z1241 96),Z5866,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2135 u73 73) u121 121),Z7034,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3134⟩,⟨⟨Z342,Z5008,Z342,Z342⟩,⟨(R u32 Z1532 32),(R (R Z6206 u10 10) u41 41),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2338,(R Z7256 u10 10),Z2338,Z2338⟩,Z3433⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5312,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1750,Z6456,Z1750,Z1750⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R Z7539 u41 41),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3756⟩,⟨⟨(R (R Z1063 u5 5) u17 17),Z5649,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R Z1923 u117 117),(R (R Z6790 u13 13) u77 77),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2956,Z4152⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4862,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u89 Z1338 89),Z5976,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨Z2178,(R (R Z7080 u13 13) u77 77),Z2178,Z2178⟩,(R u118 Z3189 118)⟩,⟨⟨Z383,Z5072,Z383,Z383⟩,⟨(R u32 Z1575 32),(R (R Z6310 u13 13) u77 77),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2385 112),(R (R Z7408 u13 13) u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3503⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5374,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6570,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2648 52),Z7649,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3800⟩,⟨⟨Z1101,Z5727,Z1101,Z1101⟩,⟨(R u118 Z1962 118),Z6839,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z2997 u121 121),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4742,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1160,Z5776,Z1160,Z1160⟩,⟨(R u119 Z2017 119),(R Z6914 u10 10),(R u119 Z2017 119),(R u119 Z2017 119)⟩,(R Z3051 u121 121)⟩,⟨⟨Z289,Z4915,Z289,Z289⟩,⟨(R u32 Z1420 32),(R Z6073 u41 41),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R Z2238 u75 75),(R (R (R Z7188 u10 10) u13 13) u77 77),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u11 (R u9 Z513 9) 11),Z5199,(R u11 (R u9 Z513 9) 11),(R u11 (R u9 Z513 9) 11)⟩,⟨(R u96 Z1643 96),Z6350,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7446 u13 13) u41 41) u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3614⟩,⟨⟨Z980,Z5416,Z980,Z980⟩,⟨(R u52 Z1834 52),Z6708,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7752 u41 41),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3863⟩⟩,⟨⟨⟨Z161,Z4765,Z161,Z161⟩,⟨(R u32 Z1209 32),Z5831,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2064 112),Z6992,(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3112⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4934,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R (R Z1489 u13 13) u25 25),Z6160,(R (R Z1489 u13 13) u25 25),(R (R Z1489 u13 13) u25 25)⟩,⟨(R u112 Z2286 112),(R Z7215 u10 10),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3352⟩,⟨⟨Z671,Z5259,Z671,Z671⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6402,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2480 112),(R (R Z7486 u13 13) u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3661⟩,⟨⟨Z1023,Z5538,Z1023,Z1023⟩,⟨(R (R Z1893 u5 5) u33 33),(R Z6752 u10 10),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 (R Z2839 u117 117) 119),(R Z7830 u41 41),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3976⟩⟩,⟨⟨⟨Z186,Z4793,Z186,Z186⟩,⟨(R u96 Z1247 96),Z5870,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2162 u10 10),(R Z7041 u10 10),(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨Z348,Z5035,Z348,Z348⟩,⟨(R u96 Z1546 96),(R Z6228 u10 10),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2346 u77 77),(R Z7264 u10 10),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3452⟩,⟨⟨Z777,Z5342,Z777,Z777⟩,⟨Z1756,(R Z6465 u41 41),Z1756,Z1756⟩,⟨(R u113 Z2556 113),(R Z7549 u41 41),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨Z1070,Z5669,Z1070,Z1070⟩,⟨Z1931,Z6796,Z1931,Z1931⟩,Z2965,Z4196⟩⟩,⟨⟨⟨Z261,Z4873,Z261,Z261⟩,⟨(R u89 Z1342 89),Z5992,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2184,Z7108,Z2184,Z2184⟩,(R u118 Z3202 118)⟩,⟨⟨Z392,Z5082,Z392,Z392⟩,⟨(R u32 Z1582 32),(R (R Z6316 u13 13) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2389 112),(R (R Z7413 u13 13) u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3510⟩,⟨⟨Z922,Z5379,Z922,Z922⟩,⟨Z1800,Z6597,Z1800,Z1800⟩,⟨(R u49 Z2698 49),(R Z7653 u41 41),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3829⟩,⟨⟨Z1122,Z5739,Z1122,Z1122⟩,⟨(R u118 Z1969 118),(R Z6856 u41 41),(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3005,Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4692,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u118 Z1130 118),Z5747,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1990,Z6882,Z1990,Z1990⟩,(R Z3021 u51 51)⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z4900,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨Z1359,(R Z6001 u41 41),Z1359,Z1359⟩,⟨(R u11 Z2199 11),Z7135,(R u11 Z2199 11),(R u11 Z2199 11)⟩,(R Z3235 u55 55)⟩,⟨⟨Z497,Z5141,Z497,Z497⟩,⟨(R u96 Z1603 96),(R (R (R Z6322 u13 13) u41 41) u77 77),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R (R Z7421 u13 13) u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3525⟩,⟨⟨(R Z932 u81 81),Z5395,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1813,Z6618,Z1813,Z1813⟩,⟨(R u118 Z2773 118),(R Z7670 u41 41),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4748,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u119 Z1181 119),Z5786,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2025,(R (R Z6937 u13 13) u77 77),Z2025,Z2025⟩,Z3094⟩,⟨⟨Z296,Z4920,Z296,Z296⟩,⟨(R u96 Z1445 96),Z6100,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2243 48),(R (R (R Z7194 u10 10) u13 13) u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨(R u11 Z522 11),Z5213,(R u11 Z522 11),(R u11 Z522 11)⟩,⟨(R u96 Z1648 96),Z6366,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2467 48),(R (R (R Z7454 u13 13) u41 41) u77 77),(R u48 Z2467 48),(R u48 Z2467 48)⟩,Z3632⟩,⟨⟨Z989,Z5440,Z989,Z989⟩,⟨Z1857,Z6718,Z1857,Z1857⟩,⟨(R u119 Z2821 119),(R Z7769 u41 41),(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3873⟩⟩,⟨⟨⟨Z174,Z4771,Z174,Z174⟩,⟨(R u32 Z1219 32),Z5849,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2073 112),(R Z7002 u41 41),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3118⟩,⟨⟨Z332,Z4946,Z332,Z332⟩,⟨(R u89 Z1505 89),(R (R (R Z6176 u10 10) u13 13) u77 77),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R (R Z2318 u13 13) u41 41),(R Z7228 u10 10),(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,Z3384⟩,⟨⟨Z716,Z5267,Z716,Z716⟩,⟨Z1723,Z6420,Z1723,Z1723⟩,⟨(R u112 Z2485 112),Z7502,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3675⟩,⟨⟨(R Z1038 u116 116),Z5547,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨Z1901,(R (R Z6779 u13 13) u77 77),Z1901,Z1901⟩,(R u118 Z2882 118),Z4000⟩⟩,⟨⟨⟨Z191,Z4817,Z191,Z191⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5955,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2168,(R Z7052 u10 10),Z2168,Z2168⟩,Z3158⟩,⟨⟨Z354,Z5058,Z354,Z354⟩,⟨(R u96 Z1557 96),(R (R Z6298 u13 13) u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2361 48),(R (R Z7277 u10 10) u41 41),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3489⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5362,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1762,Z6492,Z1762,Z1762⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7595,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3771⟩,⟨⟨(R (R Z1090 u81 81) u117 117),Z5704,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨Z1954,Z6808,Z1954,Z1954⟩,Z2987,Z4220⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z4733,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R u118 Z1137 118),Z5751,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u119 Z2006 119),Z6899,(R u119 Z2006 119),(R u119 Z2006 119)⟩,Z3035⟩,⟨⟨Z281,Z4906,Z281,Z281⟩,⟨(R u11 Z1380 11),(R (R Z6042 u13 13) u77 77),(R u11 Z1380 11),(R u11 Z1380 11)⟩,⟨Z2218,Z7144,Z2218,Z2218⟩,(R u119 Z3251 119)⟩,⟨⟨Z504,Z5155,Z504,Z504⟩,⟨(R u96 Z1608 96),(R (R Z6338 u13 13) u77 77),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2430 112),(R (R Z7426 u13 13) u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3540⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5406,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1818,Z6628,Z1818,Z1818⟩,⟨(R u118 Z2777 118),Z7686,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4754,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u119 Z1187 119),Z5801,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R u48 Z2041 48),(R (R Z6944 u13 13) u77 77),(R u48 Z2041 48),(R u48 Z2041 48)⟩,(R Z3104 u116 116)⟩,⟨⟨Z300,Z4924,Z300,Z300⟩,⟨(R u96 Z1452 96),Z6118,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R (R (R Z7201 u10 10) u13 13) u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3328⟩,⟨⟨(R u11 Z531 11),Z5228,(R u11 Z531 11),(R u11 Z531 11)⟩,⟨(R u96 Z1652 96),(R Z6373 u41 41),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2473 112),(R (R (R Z7461 u13 13) u41 41) u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3641⟩,⟨⟨(R u52 Z1002 52),Z5491,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R Z1867 u116 116),(R Z6724 u41 41),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 Z2831 119),(R Z7779 u41 41),(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3877⟩⟩,⟨⟨⟨Z178,Z4777,Z178,Z178⟩,⟨(R u96 Z1235 96),Z5862,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2130 u121 121),(R Z7019 u41 41),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3124⟩,⟨⟨Z336,Z5001,Z336,Z336⟩,⟨(R u32 Z1522 32),(R Z6201 u10 10),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2332,(R Z7237 u10 10),Z2332,Z2332⟩,Z3394⟩,⟨⟨(R Z721 u77 77),Z5277,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6444,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2506 113),Z7523,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3710⟩,⟨⟨Z1042,Z5586,Z1042,Z1042⟩,⟨Z1919,(R (R Z6784 u13 13) u77 77),Z1919,Z1919⟩,Z2946,Z4056⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4857,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u89 Z1335 89),(R (R Z5970 u13 13) u77 77),(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2172,(R (R Z7073 u13 13) u77 77),Z2172,Z2172⟩,Z3181⟩,⟨⟨Z379,Z5067,Z379,Z379⟩,⟨(R u96 Z1561 96),(R (R Z6302 u13 13) u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2376 112),(R (R Z7402 u13 13) u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3498⟩,⟨⟨Z883,Z5370,Z883,Z883⟩,⟨(R (R Z1786 u33 33) u51 51),Z6560,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u52 Z2645 52),Z7643,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3794⟩,⟨⟨Z1095,Z5714,Z1095,Z1095⟩,⟨(R u118 Z1958 118),Z6819,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R Z2994 u121 121),Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u118 Z1141 118),Z5764,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2014,(R Z6907 u10 10),Z2014,Z2014⟩,(R Z3046 u121 121)⟩,⟨⟨Z285,Z4911,Z285,Z285⟩,⟨(R u89 Z1399 89),Z6064,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2229,Z7170,Z2229,Z2229⟩,Z3264⟩,⟨⟨(R Z508 u73 73),Z5192,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1637 32),(R (R Z6344 u13 13) u77 77),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2434 112),(R (R Z7433 u13 13) u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3569⟩,⟨⟨Z968,Z5413,Z968,Z968⟩,⟨(R u52 Z1828 52),(R Z6652 u41 41),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7740,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3859⟩⟩,⟨⟨⟨Z158,Z4761,Z158,Z158⟩,⟨(R u119 Z1192 119),Z5815,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u48 Z2050 48),Z6969,(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3108⟩,⟨⟨Z320,Z4929,Z320,Z320⟩,⟨Z1466,Z6136,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R Z7207 u10 10),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337⟩,⟨⟨(R Z614 u75 75),Z5248,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1656 96),Z6394,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2477 112),(R (R (R Z7471 u13 13) u41 41) u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3647⟩,⟨⟨Z1017,Z5508,Z1017,Z1017⟩,⟨Z1871,(R (R (R Z6749 u10 10) u13 13) u77 77),Z1871,Z1871⟩,⟨(R u119 (R Z2835 u117 117) 119),(R Z7801 u41 41),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3882⟩⟩,⟨⟨⟨Z183,Z4789,Z183,Z183⟩,⟨(R u96 Z1242 96),Z5867,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,Z7035,Z2136,Z2136⟩,Z3135⟩,⟨⟨Z345,Z5009,Z345,Z345⟩,⟨(R u32 Z1533 32),(R (R Z6208 u10 10) u41 41),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2343 u77 77),(R (R Z7258 u10 10) u41 41),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3434⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5322,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1751,Z6458,Z1751,Z1751⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7543,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3759⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5652,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1924,(R (R Z6791 u13 13) u77 77),Z1924,Z1924⟩,Z2958,Z4160⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4864,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1339 89),Z5978,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2179,(R (R Z7081 u13 13) u77 77),Z2179,Z2179⟩,Z3191⟩,⟨⟨Z385,Z5078,Z385,Z385⟩,⟨(R u32 Z1578 32),(R (R Z6312 u13 13) u77 77),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2386 112),(R (R Z7409 u13 13) u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3505⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5376,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1796,(R Z6573 u41 41),Z1796,Z1796⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z7650,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3823⟩,⟨⟨Z1116,Z5728,Z1116,Z1116⟩,⟨Z1963,(R Z6841 u41 41),Z1963,Z1963⟩,Z2999,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z4743,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1173 u55 55),Z5780,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u119 Z2019 119),(R Z6916 u10 10),(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3052⟩,⟨⟨Z292,Z4916,Z292,Z292⟩,⟨(R u32 Z1431 32),(R Z6075 u41 41),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2239 u75 75),(R (R (R Z7189 u10 10) u13 13) u77 77),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u11 (R u9 Z515 9) 11),Z5201,(R u11 (R u9 Z515 9) 11),(R u11 (R u9 Z515 9) 11)⟩,⟨(R u96 Z1644 96),Z6354,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2460 48),(R (R Z7450 u13 13) u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3615⟩,⟨⟨(R Z984 u81 81),Z5417,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1845,Z6710,Z1845,Z1845⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7753 u41 41),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3866⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4767,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1210 32),Z5832,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2065 112),(R Z6994 u41 41),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3113⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4935,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u89 Z1497 89),Z6164,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨(R u112 Z2287 112),(R Z7217 u10 10),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3357⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z5261,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6404,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2481 112),(R (R Z7487 u13 13) u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3663⟩,⟨⟨Z1027,Z5539,Z1027,Z1027⟩,⟨(R (R Z1894 u5 5) u33 33),(R Z6754 u10 10),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨Z2840,(R Z7831 u41 41),Z2840,Z2840⟩,Z3980⟩⟩,⟨⟨⟨Z187,Z4797,Z187,Z187⟩,⟨(R u89 Z1281 89),Z5871,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2164,(R Z7043 u10 10),Z2164,Z2164⟩,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨Z349,Z5049,Z349,Z349⟩,⟨(R u96 Z1547 96),(R (R Z6293 u13 13) u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2347 u77 77),(R Z7269 u10 10),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5353,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1758,(R Z6467 u41 41),Z1758,Z1758⟩,⟨(R u113 Z2557 113),(R Z7550 u41 41),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨Z1071,Z5671,Z1071,Z1071⟩,⟨Z1942,Z6797,Z1942,Z1942⟩,(R Z2967 u50 50),Z4200⟩⟩,⟨⟨⟨Z262,Z4878,Z262,Z262⟩,⟨(R u89 Z1343 89),Z5994,(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2185,Z7109,Z2185,Z2185⟩,Z3207⟩,⟨⟨Z401,Z5086,Z401,Z401⟩,⟨(R u96 Z1599 96),(R (R Z6317 u13 13) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2390 112),(R (R Z7414 u13 13) u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3517⟩,⟨⟨Z926,Z5380,Z926,Z926⟩,⟨Z1808,Z6598,Z1808,Z1808⟩,⟨(R u49 Z2699 49),Z7658,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3830⟩,⟨⟨(R u118 Z1125 118),Z5743,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u118 Z1970 118),(R Z6866 u41 41),(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3009,Z4596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u118 Z1131 118),Z5748,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z2001 u55 55),Z6883,(R Z2001 u55 55),(R Z2001 u55 55)⟩,(R Z3023 u51 51)⟩,⟨⟨Z275,Z4903,Z275,Z275⟩,⟨Z1360,Z6018,Z1360,Z1360⟩,⟨(R u11 Z2208 11),Z7136,(R u11 Z2208 11),(R u11 Z2208 11)⟩,(R Z3236 u55 55)⟩,⟨⟨Z498,Z5146,Z498,Z498⟩,⟨(R u96 Z1604 96),(R (R (R Z6323 u13 13) u41 41) u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R (R Z7422 u13 13) u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3528⟩,⟨⟨(R Z933 u81 81),Z5401,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1814,Z6620,Z1814,Z1814⟩,⟨(R u118 Z2774 118),(R Z7671 u41 41),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3850⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4749,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u119 Z1184 119),Z5787,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2032 48),(R (R Z6938 u13 13) u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3099 u116 116)⟩,⟨⟨Z297,Z4921,Z297,Z297⟩,⟨(R u96 Z1446 96),(R (R Z6110 u13 13) u77 77),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2253 48),(R (R (R (R Z7195 u10 10) u13 13) u41 41) u77 77),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3320⟩,⟨⟨(R u11 (R u9 Z524 9) 11),Z5215,(R u11 (R u9 Z524 9) 11),(R u11 (R u9 Z524 9) 11)⟩,⟨(R u96 Z1649 96),Z6368,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2469 48),(R (R Z7458 u13 13) u77 77),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3633⟩,⟨⟨Z992,Z5441,Z992,Z992⟩,⟨Z1859,Z6721,Z1859,Z1859⟩,⟨(R u119 Z2822 119),Z7773,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3874⟩⟩,⟨⟨⟨Z175,Z4773,Z175,Z175⟩,⟨(R u32 Z1221 32),Z5852,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2074 112),Z7006,(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3119⟩,⟨⟨Z333,Z4954,Z333,Z333⟩,⟨Z1507,(R Z6177 u10 10),Z1507,Z1507⟩,⟨Z2326,(R Z7229 u10 10),Z2326,Z2326⟩,Z3385⟩,⟨⟨(R Z718 u77 77),Z5269,(R Z718 u77 77),(R Z718 u77 77)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6424 u41 41),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2487 112),Z7504,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3684⟩,⟨⟨(R Z1039 u116 116),Z5548,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨Z1906,(R (R Z6780 u13 13) u77 77),Z1906,Z1906⟩,(R u49 Z2895 49),Z4012⟩⟩,⟨⟨⟨Z192,Z4848,Z192,Z192⟩,⟨Z1307,Z5958,Z1307,Z1307⟩,⟨Z2169,(R (R Z7068 u13 13) u77 77),Z2169,Z2169⟩,Z3165⟩,⟨⟨Z375,Z5063,Z375,Z375⟩,⟨(R u96 Z1558 96),(R (R Z6299 u13 13) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2362 48),(R (R Z7398 u13 13) u77 77),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3491⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5363,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1763,Z6536,Z1763,Z1763⟩,⟨(R u113 Z2615 113),Z7630,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3773⟩,⟨⟨(R (R Z1091 u81 81) u117 117),Z5706,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨Z1955,Z6809,Z1955,Z1955⟩,Z2988,Z4228⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4734,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1138,Z5752,Z1138,Z1138⟩,⟨Z2007,Z6900,Z2007,Z2007⟩,Z3042⟩,⟨⟨Z282,Z4907,Z282,Z282⟩,⟨(R u89 Z1388 89),Z6054,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2223,(R Z7155 u41 41),Z2223,Z2223⟩,(R u119 Z3252 119)⟩,⟨⟨Z505,Z5162,Z505,Z505⟩,⟨Z1624,(R (R Z6339 u13 13) u77 77),Z1624,Z1624⟩,⟨(R u112 Z2431 112),(R (R (R Z7427 u13 13) u41 41) u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3542⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5409,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1820,(R Z6641 u41 41),Z1820,Z1820⟩,⟨(R u118 Z2778 118),Z7687,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4758,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1188,Z5809,Z1188,Z1188⟩,⟨(R u48 Z2044 48),(R (R Z6945 u13 13) u77 77),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3105⟩,⟨⟨Z308,Z4926,Z308,Z308⟩,⟨(R u96 Z1456 96),Z6120,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R Z7202 u10 10),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3331⟩,⟨⟨Z565,Z5237,Z565,Z565⟩,⟨(R u96 Z1653 96),Z6389,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2474 112),(R (R Z7465 u13 13) u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3642⟩,⟨⟨(R u52 Z1005 52),Z5492,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R Z1868 u116 116),Z6728,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u119 Z2832 119),(R Z7780 u41 41),(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3878⟩⟩,⟨⟨⟨Z180,Z4779,Z180,Z180⟩,⟨(R u96 Z1236 96),Z5864,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7020 u41 41),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3125⟩,⟨⟨Z340,Z5004,Z340,Z340⟩,⟨(R u32 Z1523 32),(R Z6204 u10 10),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2333,(R Z7254 u10 10),Z2333,Z2333⟩,Z3395⟩,⟨⟨Z723,Z5305,Z723,Z723⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z6446,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2509 113),(R Z7524 u41 41),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3713⟩,⟨⟨Z1044,Z5624,Z1044,Z1044⟩,⟨(R Z1920 u117 117),(R (R Z6785 u13 13) u77 77),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2949,Z4084⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4858,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u89 Z1336 89),(R (R Z5972 u13 13) u77 77),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2176,(R (R (R Z7075 u13 13) u41 41) u77 77),Z2176,Z2176⟩,(R Z3182 u54 54)⟩,⟨⟨Z380,Z5069,Z380,Z380⟩,⟨Z1570,(R (R Z6304 u13 13) u77 77),Z1570,Z1570⟩,⟨(R u112 Z2377 112),(R (R Z7403 u13 13) u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3500⟩,⟨⟨Z894,Z5371,Z894,Z894⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6564,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2646 52),Z7644,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3797⟩,⟨⟨Z1096,Z5720,Z1096,Z1096⟩,⟨Z1959,Z6820,Z1959,Z1959⟩,(R Z2995 u121 121),Z4296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4738,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1142,Z5765,Z1142,Z1142⟩,⟨(R u119 Z2015 119),(R Z6909 u10 10),(R u119 Z2015 119),(R u119 Z2015 119)⟩,(R Z3047 u121 121)⟩,⟨⟨Z287,Z4912,Z287,Z287⟩,⟨(R u89 Z1401 89),Z6066,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2236,Z7171,Z2236,Z2236⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z509 u73 73),Z5196,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u32 Z1639 32),(R (R Z6346 u13 13) u77 77),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2435 112),(R (R Z7444 u13 13) u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3589⟩,⟨⟨Z972,Z5414,Z972,Z972⟩,⟨(R u52 Z1830 52),Z6704,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7747,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3860⟩⟩,⟨⟨⟨Z159,Z4762,Z159,Z159⟩,⟨(R u119 Z1193 119),Z5816,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2058 112),Z6972,(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3109⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4932,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1475,Z6140,Z1475,Z1475⟩,⟨(R u112 Z2281 112),(R (R Z7208 u10 10) u41 41),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339⟩,⟨⟨(R Z616 u75 75),Z5249,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1657 96),Z6396,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2478 112),(R (R (R Z7472 u13 13) u41 41) u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3649⟩,⟨⟨Z1018,Z5534,Z1018,Z1018⟩,⟨Z1873,(R Z6750 u10 10),Z1873,Z1873⟩,⟨(R u119 (R Z2836 u117 117) 119),(R Z7802 u41 41),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3884⟩⟩,⟨⟨⟨Z184,Z4791,Z184,Z184⟩,⟨(R u96 Z1244 96),Z5868,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2158 u10 10) u41 41),Z7036,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,Z3141⟩,⟨⟨Z346,Z5011,Z346,Z346⟩,⟨(R u32 Z1534 32),(R Z6224 u10 10),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2344 u77 77),(R Z7262 u10 10),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3436⟩,⟨⟨(R Z774 u77 77),Z5330,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1752,Z6460,Z1752,Z1752⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7544,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3760⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5666,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1925,(R (R Z6792 u13 13) u77 77),Z1925,Z1925⟩,Z2959,Z4168⟩⟩,⟨⟨⟨(R Z244 u77 77),Z4865,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u89 Z1340 89),Z5980,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2182,(R Z7088 u41 41),Z2182,Z2182⟩,(R u118 Z3193 118)⟩,⟨⟨Z386,Z5080,Z386,Z386⟩,⟨(R u32 Z1580 32),(R (R Z6313 u13 13) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2387 112),(R (R Z7410 u13 13) u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3506⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5377,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1798,(R Z6576 u41 41),Z1798,Z1798⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z7651,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3826⟩,⟨⟨(R Z1117 u54 54),Z5729,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R u118 Z1966 118),(R Z6849 u41 41),(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z3002,Z4560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z4744,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1175,Z5783,Z1175,Z1175⟩,⟨(R u119 Z2020 119),(R (R Z6932 u13 13) u77 77),(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R u52 Z3054 52)⟩,⟨⟨Z293,Z4917,Z293,Z293⟩,⟨(R u32 Z1432 32),Z6092,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2240 u75 75),(R (R (R Z7190 u10 10) u13 13) u77 77),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨(R u11 (R u9 Z516 9) 11),Z5202,(R u11 (R u9 Z516 9) 11),(R u11 (R u9 Z516 9) 11)⟩,⟨(R u96 Z1645 96),Z6361,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2462 48),(R (R Z7451 u13 13) u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3617⟩,⟨⟨(R Z985 u81 81),Z5420,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1846,Z6712,Z1846,Z1846⟩,⟨(R u119 Z2818 119),Z7766,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3868⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4768,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1212 32),Z5834,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2067 112),Z6998,(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3114⟩,⟨⟨Z328,Z4936,Z328,Z328⟩,⟨(R u89 Z1499 89),Z6166,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2295,(R (R Z7220 u10 10) u41 41),Z2295,Z2295⟩,Z3359⟩,⟨⟨(R Z697 u10 10),Z5263,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6409,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2482 112),(R (R Z7488 u13 13) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3665⟩,⟨⟨Z1029,Z5540,Z1029,Z1029⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6757 u10 10) u41 41),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R (R Z2864 u54 54) u55 55),(R Z7832 u41 41),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3984⟩⟩,⟨⟨⟨Z188,Z4799,Z188,Z188⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5872,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2165,(R Z7044 u10 10),Z2165,Z2165⟩,(R Z3154 u121 121)⟩,⟨⟨Z350,Z5053,Z350,Z350⟩,⟨(R u96 Z1548 96),(R (R Z6294 u13 13) u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2352 48),(R Z7271 u10 10),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3460⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5357,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1759,(R Z6468 u41 41),Z1759,Z1759⟩,⟨(R u113 Z2558 113),(R Z7551 u41 41),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩,⟨⟨Z1076,Z5694,Z1076,Z1076⟩,⟨(R Z1948 u54 54),Z6798,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2968 u50 50),Z4204⟩⟩,⟨⟨⟨Z263,Z4882,Z263,Z263⟩,⟨Z1350,Z5996,Z1350,Z1350⟩,⟨Z2188,(R Z7111 u41 41),Z2188,Z2188⟩,Z3211⟩,⟨⟨Z403,Z5106,Z403,Z403⟩,⟨(R u96 Z1600 96),(R (R Z6318 u13 13) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2404 48),(R (R Z7415 u13 13) u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3519⟩,⟨⟨Z927,Z5381,Z927,Z927⟩,⟨Z1809,Z6600,Z1809,Z1809⟩,⟨(R u49 Z2700 49),Z7659,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3831⟩,⟨⟨Z1126,Z5744,Z1126,Z1126⟩,⟨Z1972,(R Z6867 u41 41),Z1972,Z1972⟩,Z3011,Z4600⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26140 ok26140)
